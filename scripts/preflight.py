#!/usr/bin/env python3
"""Static local source/metadata checks for this Palomar preparation project.

This is not a Lean build, Comparator run, licensee audit, or Palomar full
mechanical preflight. It never submits, publishes, contacts a server, or changes
the proof/metadata. Run after `lake exe cache get` so the pinned Mathlib checkout
can be checked locally. Python 3.11+ is required.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib
from typing import Any


POLICY_SNAPSHOT = "2026-10-20"
MIN_TOOLCHAIN = "leanprover/lean4:v4.35.0-rc2"
SCHEMA_SHA256 = "25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce"
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
COMPARATOR_KEYS = {
    "challenge_module", "solution_module", "theorem_names", "definition_names",
    "permitted_axioms", "enable_nanoda",
}
MODULE_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
LICENSE_RE = re.compile(r"(?:licen[cs]e|copying|unlicense|ofl)(?:\.(?:md|markdown|txt))?", re.I)
PROOF_TOKEN_RE = re.compile(
    r"(?<![\w'.])(?:sorry|admit|sorryAx|axiom|native_decide|Lean\.ofReduceBool)(?![\w'])"
)
DRAFT_RE = re.compile(r"\b(?:DRAFT|TEMPLATE|TODO|TBD|UNRESOLVED|REPLACE_ME|PLACEHOLDER)\b")
PLACEHOLDER_VALUE_RE = re.compile(
    r"^(?:draft|template|todo|tbd|unresolved|replace[_ -]?me|placeholder|pending|unknown|unset|none)\b",
    re.I,
)
GIT_URL_RE = re.compile(r"https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:\.git)?")
COMPILED_SUFFIXES = {".olean", ".ilean", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace"}


class InvalidInput(ValueError):
    pass


def unique_mapping(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise InvalidInput(f"duplicate mapping key: {key!r}")
        result[key] = value
    return result


def load_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_mapping)


def physical_lines(data: bytes) -> int:
    # The policy counts LF/CRLF delimiters, not every Unicode line separator.
    return data.count(b"\n") + int(bool(data) and not data.endswith(b"\n"))


def mask_lean_comments_strings(source: str) -> tuple[str, list[int]]:
    """Mask comments/strings while retaining offsets and newlines.

    Handles nested Lean block comments, line comments, escaped strings and raw
    strings. Module-doc comment offsets are retained for the header check.
    This lexer is a diagnostic aid, not a substitute for Lean's parser/kernel.
    """
    out = list(source)
    docs: list[int] = []
    i, n = 0, len(source)

    def erase(start: int, end: int) -> None:
        for p in range(start, end):
            if source[p] not in "\r\n":
                out[p] = " "

    while i < n:
        if source.startswith("--", i):
            end = source.find("\n", i)
            end = n if end < 0 else end
            erase(i, end)
            i = end
        elif source.startswith("/-", i):
            start, depth = i, 1
            if source.startswith("/-!", i):
                docs.append(i)
            i += 2
            while i < n and depth:
                if source.startswith("/-", i):
                    depth += 1
                    i += 2
                elif source.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise InvalidInput("unterminated Lean block comment")
            erase(start, i)
        else:
            raw = re.match(r'r(#+)"', source[i:]) if source[i] == "r" else None
            if raw:
                start = i
                closing = '"' + raw.group(1)
                end = source.find(closing, i + len(raw.group(0)))
                if end < 0:
                    raise InvalidInput("unterminated Lean raw string")
                i = end + len(closing)
                erase(start, i)
            elif source[i] == '"':
                start = i
                i += 1
                while i < n:
                    if source[i] == "\\":
                        i += 2
                    elif source[i] == '"':
                        i += 1
                        break
                    else:
                        i += 1
                else:
                    raise InvalidInput("unterminated Lean string")
                erase(start, min(i, n))
            else:
                i += 1
    return "".join(out), docs


def lean_version(value: str) -> tuple[int, int, int, int]:
    match = re.fullmatch(r"leanprover/lean4:v(\d+)\.(\d+)\.(\d+)(?:-rc(\d+))?", value)
    if not match:
        raise InvalidInput("toolchain must be a released Lean version or release candidate")
    major, minor, patch, rc = match.groups()
    return int(major), int(minor), int(patch), int(rc) if rc is not None else 1_000_000


class Report:
    def __init__(self, project: Path, source_only: bool):
        self.project = project
        self.source_only = source_only
        self.errors: list[dict[str, str]] = []
        self.warnings: list[str] = []
        self.facts: dict[str, Any] = {}

    def fail(self, section: str, message: str) -> None:
        self.errors.append({"section": section, "message": message})

    def checked(self, section: str, task: Any) -> Any:
        try:
            return task()
        except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as exc:
            self.fail(section, str(exc))
            return None

    def regular(self, relative: str, max_bytes: int | None = None) -> Path:
        path = self.project / relative
        if path.is_symlink() or not path.is_file():
            raise InvalidInput(f"required regular file missing or symlinked: {relative}")
        if max_bytes is not None and path.stat().st_size > max_bytes:
            raise InvalidInput(f"{relative} exceeds {max_bytes} bytes")
        return path


def check_source(report: Report) -> None:
    root = report.project
    toolchain_path = report.checked("source", lambda: report.regular("lean-toolchain", 1024))
    toolchain = toolchain_path.read_text(encoding="utf-8").strip() if toolchain_path else ""
    if toolchain_path and not toolchain:
        report.fail("source", "lean-toolchain must not be empty")
    if toolchain:
        report.facts["lean_toolchain"] = toolchain
        version = report.checked("source", lambda: lean_version(toolchain))
        if version is not None and version < lean_version(MIN_TOOLCHAIN):
            report.fail("source", f"toolchain is below the {POLICY_SNAPSHOT} floor {MIN_TOOLCHAIN}")

    lakefiles = [p for p in ("lakefile.toml", "lakefile.lean") if (root / p).exists()]
    if len(lakefiles) != 1:
        report.fail("source", "exactly one root lakefile.toml or lakefile.lean is required")
    else:
        lakefile = report.checked("source", lambda: report.regular(lakefiles[0], 1024**2))
        if lakefile is not None and lakefile.suffix == ".toml":
            report.checked("source", lambda: tomllib.loads(lakefile.read_text(encoding="utf-8")))

    config_path = report.checked("source", lambda: report.regular("comparator.json", 1024**2))
    config = report.checked("source", lambda: load_json(config_path)) if config_path else None
    challenge: Path | None = None
    if isinstance(config, dict):
        extras = set(config) - COMPARATOR_KEYS
        if extras:
            report.fail("source", f"unsupported Comparator fields: {sorted(extras)}")
        modules = []
        for field in ("challenge_module", "solution_module"):
            name = config.get(field)
            if not isinstance(name, str) or not MODULE_RE.fullmatch(name):
                report.fail("source", f"Comparator {field} is not a safe dotted module name")
                continue
            modules.append(name)
            relative = name.replace(".", "/") + ".lean"
            path = report.checked("source", lambda r=relative: report.regular(r))
            if field == "challenge_module":
                challenge = path
        if len(modules) == 2 and modules[0] == modules[1]:
            report.fail("source", "Challenge and Solution must be distinct modules")
        for field, required in (("theorem_names", True), ("definition_names", False)):
            names = config.get(field, [] if not required else None)
            if not isinstance(names, list) or (required and not names) or not all(
                isinstance(name, str) and MODULE_RE.fullmatch(name) for name in names or []
            ):
                report.fail("source", f"invalid Comparator {field}")
            elif len(set(names)) != len(names):
                report.fail("source", f"duplicate Comparator {field}")
        axioms = config.get("permitted_axioms")
        if not isinstance(axioms, list) or not all(isinstance(a, str) and a in STANDARD_AXIOMS for a in axioms):
            report.fail("source", "Comparator permitted_axioms must be a subset of the three standard axioms")
        if "enable_nanoda" in config and type(config["enable_nanoda"]) is not bool:
            report.fail("source", "Comparator enable_nanoda must be a boolean")
    elif config is not None:
        report.fail("source", "comparator.json must contain one JSON object")

    manifest_path = report.checked("source", lambda: report.regular("lake-manifest.json", 1024**2))
    manifest = report.checked("source", lambda: load_json(manifest_path)) if manifest_path else None
    if isinstance(manifest, dict):
        packages = manifest.get("packages")
        if not isinstance(packages, list):
            report.fail("source", "manifest packages must be a list")
            packages = []
        for package in packages:
            if not isinstance(package, dict):
                report.fail("source", "manifest package must be an object")
                continue
            if package.get("type") == "git":
                if not re.fullmatch(r"[0-9a-f]{40}", str(package.get("rev", ""))):
                    report.fail("source", f"dependency {package.get('name')} lacks a full immutable Git SHA")
                if not GIT_URL_RE.fullmatch(str(package.get("url", ""))):
                    report.fail("source", f"dependency {package.get('name')} must use a credential-free public GitHub HTTPS URL")
        mathlib = [p for p in packages if isinstance(p, dict) and p.get("name") == "mathlib"]
        if len(mathlib) != 1:
            report.fail("source", "this project must have exactly one pinned Mathlib dependency")
        else:
            package = mathlib[0]
            if str(package.get("url", "")).removesuffix(".git") != "https://github.com/leanprover-community/mathlib4":
                report.fail("source", "Mathlib must come from its canonical repository")
            location = (root / str(manifest.get("packagesDir", ".lake/packages")) / "mathlib").resolve()
            if not location.is_relative_to(root):
                report.fail("source", "Mathlib checkout path leaves the project directory")
            elif not (location / "lean-toolchain").is_file():
                report.fail("source", "pinned Mathlib checkout missing; run lake exe cache get first")
            else:
                selected = (location / "lean-toolchain").read_text(encoding="utf-8").strip()
                if selected != toolchain:
                    report.fail("source", "project toolchain differs from the resolved Mathlib toolchain")
                def inspect_git() -> None:
                    head = subprocess.run(["git", "-C", str(location), "rev-parse", "HEAD"],
                        text=True, capture_output=True, check=True, timeout=20).stdout.strip()
                    if head != package.get("rev"):
                        raise InvalidInput("Mathlib checkout HEAD differs from lake-manifest.json")
                    changed = subprocess.run(["git", "-C", str(location), "status", "--porcelain", "--untracked-files=no"],
                        text=True, capture_output=True, check=True, timeout=20).stdout
                    if changed.strip():
                        raise InvalidInput("Mathlib has modified tracked files")
                    report.facts["mathlib_revision"] = head
                    report.facts["mathlib_toolchain"] = selected
                report.checked("source", inspect_git)
    elif manifest is not None:
        report.fail("source", "lake-manifest.json must contain one JSON object")

    sources, total_size, challenge_holes = [], 0, 0
    for directory, dirs, files in os.walk(root, followlinks=False):
        dirs[:] = [d for d in dirs if d not in {".git", ".lake"} and not (Path(directory) / d).is_symlink()]
        for name in sorted(files):
            path = Path(directory) / name
            relative = path.relative_to(root).as_posix()
            if path.is_symlink():
                if path.suffix == ".lean":
                    report.fail("source", f"Lean source symlink is prohibited: {relative}")
                continue
            if not path.is_file():
                continue
            total_size += path.stat().st_size
            if path.suffix.lower() in COMPILED_SUFFIXES:
                report.fail("source", f"compiled artifact outside .lake: {relative}")
            if path.suffix != ".lean":
                continue
            data = path.read_bytes()
            count = physical_lines(data)
            sources.append({"path": relative, "lines": count, "sha256": hashlib.sha256(data).hexdigest()})
            if count > 10_000:
                report.fail("source", f"{relative}: {count} physical lines exceeds 10,000")
            try:
                source = data.decode("utf-8")
                masked, module_docs = mask_lean_comments_strings(source)
            except (UnicodeError, InvalidInput) as exc:
                report.fail("source", f"{relative}: {exc}")
                continue
            if name != "lakefile.lean":
                header = re.match(r"\s*module\b", masked)
                if header is None:
                    report.fail("source", f"{relative}: missing module header before Lean commands")
                elif any(pos < header.end() for pos in module_docs):
                    report.fail("source", f"{relative}: module documentation must follow the module header")
            for match in PROOF_TOKEN_RE.finditer(masked):
                token = match.group()
                if path == challenge and token in {"sorry", "admit"}:
                    challenge_holes += 1
                else:
                    line = source.count("\n", 0, match.start()) + 1
                    report.fail("source", f"{relative}:{line}: forbidden proof-source token {token}")
            if path == challenge:
                if count > 1000 or len(data) > 100 * 1024:
                    report.fail("source", "Challenge exceeds 1,000 lines or 100 KiB")
                elif count > 300 or len(data) > 32 * 1024:
                    report.warnings.append("Challenge exceeds the preferred 300-line/32-KiB audit surface")
    if total_size > 500 * 1024**2:
        report.fail("source", "local source snapshot excluding .git/.lake/symlinks exceeds 500 MiB")
    if (root / ".gitmodules").exists():
        report.fail("source", "submitted project must not contain Git submodules")
    report.facts.update(source_files=sources, source_file_count=len(sources),
        source_bytes=total_size, deliberate_challenge_holes=challenge_holes)


def check_metadata(report: Report) -> None:
    try:
        import yaml
        from jsonschema import Draft7Validator
    except ImportError as exc:
        report.fail("metadata", f"missing validator dependency: {exc}; install scripts/preflight-requirements.txt")
        return

    class StrictLoader(yaml.SafeLoader):
        pass

    def strict_yaml_mapping(loader: Any, node: Any, deep: bool = False) -> dict[str, Any]:
        pairs = []
        for key, value in node.value:
            if key.tag == "tag:yaml.org,2002:merge":
                raise InvalidInput("YAML merge keys are prohibited")
            pairs.append((loader.construct_object(key, deep=deep), loader.construct_object(value, deep=deep)))
        return unique_mapping(pairs)

    StrictLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, strict_yaml_mapping)
    path = report.checked("metadata", lambda: report.regular("formalization.yaml", 256 * 1024))
    if path is None:
        return
    raw_metadata = path.read_text(encoding="utf-8")
    if re.search(r"(?m)^\s*#\s*(?:DRAFT|UNRESOLVED|TEMPLATE|TODO|TBD)\b", raw_metadata):
        report.fail("metadata", "formalization.yaml has an explicit draft/unfinished header")
    try:
        metadata = yaml.load(raw_metadata, Loader=StrictLoader)
    except (yaml.YAMLError, ValueError, TypeError) as exc:
        report.fail("metadata", f"invalid formalization.yaml: {exc}")
        return
    if not isinstance(metadata, dict):
        report.fail("metadata", "formalization.yaml must contain one mapping")
        return
    schema_path = Path(__file__).resolve().parent / "schemas/formalization-v0.4.schema.json"
    schema = report.checked("metadata", lambda: load_json(schema_path))
    if schema:
        schema_digest = hashlib.sha256(schema_path.read_bytes()).hexdigest()
        report.facts["metadata_schema_sha256"] = schema_digest
        if schema_digest != SCHEMA_SHA256:
            report.fail("metadata", "vendored v0.4 schema differs from its pinned upstream SHA-256")
        for error in sorted(Draft7Validator(schema).iter_errors(metadata), key=lambda e: str(list(e.path))):
            field = ".".join(map(str, error.path)) or "<root>"
            report.fail("metadata", f"v0.4 schema {field}: {error.message}")
    if metadata.get("version") != "v0.4":
        report.fail("metadata", "version must explicitly be v0.4")

    def visit(value: Any, field: str = "") -> None:
        if isinstance(value, dict):
            for key, child in value.items():
                visit(child, f"{field}.{key}" if field else str(key))
        elif isinstance(value, list):
            for index, child in enumerate(value):
                visit(child, f"{field}[{index}]")
        elif isinstance(value, str):
            if DRAFT_RE.search(value) or re.search(r"<[^>]*(?:name|license|maintainer|author|replace)[^>]*>", value, re.I):
                report.fail("metadata", f"unresolved draft marker in {field}")
    visit(metadata)
    for key in ("submission_status", "submission_readiness", "readiness"):
        value = metadata.get(key)
        if isinstance(value, str) and re.search(r"draft|pending|incomplete|not.ready|blocked", value, re.I):
            report.fail("metadata", f"{key} explicitly marks the package unready")
        elif isinstance(value, dict) and (value.get("ready") is False or (
            isinstance(value.get("status"), str) and value["status"] in {"draft", "blocked", "incomplete"}
        )):
            report.fail("metadata", f"{key} explicitly marks the package unready")

    project = metadata.get("project") if isinstance(metadata.get("project"), dict) else {}
    for key, limit in (("name", 300), ("description", 10_000)):
        value = project.get(key)
        if not isinstance(value, str) or not value.strip() or len(value) > limit:
            report.fail("metadata", f"project.{key} must be nonempty and at most {limit} characters")
    for key in ("authors", "responsible_maintainers"):
        people = project.get(key)
        if not isinstance(people, list) or not people:
            report.fail("metadata", f"project.{key} must name at least one responsible human")
            continue
        for person in people:
            if not isinstance(person, str) or not person.strip() or PLACEHOLDER_VALUE_RE.match(person.strip()):
                report.fail("metadata", f"project.{key} contains a missing or placeholder human name")
            elif person.casefold().strip() in {"chatgpt", "openai", "codex", "claude", "gemini", "copilot", "ai", "agent"} or re.match(r"^gpt[- ]?\d", person, re.I):
                report.fail("metadata", f"project.{key} names an automated system; use automation.methods for AI credit")

    license_id = project.get("license")
    if not isinstance(license_id, str) or not re.fullmatch(r"[A-Za-z0-9.+-]+", license_id) or PLACEHOLDER_VALUE_RE.match(license_id) or license_id in {"NONE", "NOASSERTION"}:
        report.fail("metadata", "project.license must be a chosen standard SPDX identifier")
    license_files = sorted(p for p in report.project.iterdir() if LICENSE_RE.fullmatch(p.name))
    if len(license_files) != 1:
        report.fail("metadata", "exactly one conventional root license file is required")
    else:
        license_path = report.checked("metadata", lambda: report.regular(license_files[0].name, 1024**2))
        if license_path:
            try:
                contents = license_path.read_text(encoding="utf-8")
                if not contents.strip() or DRAFT_RE.search(contents):
                    report.fail("metadata", "root license is empty or contains an unresolved draft marker")
                declared = re.findall(r"SPDX-License-Identifier:\s*([^\s]+)", contents)
                if declared and set(declared) != {license_id}:
                    report.fail("metadata", "root SPDX notice differs from project.license")
                report.facts["license"] = {"file": license_path.name, "declared_spdx": license_id,
                    "text_sha256": hashlib.sha256(contents.encode()).hexdigest(), "official_spdx_detection": "not_run"}
            except UnicodeError:
                report.fail("metadata", "root license must be UTF-8")

    classification = metadata.get("classification")
    if not isinstance(classification, dict):
        report.fail("metadata", "classification mapping is required")
    else:
        arxiv, msc = classification.get("arxiv"), classification.get("msc2020", [])
        if not isinstance(arxiv, list) or not 1 <= len(arxiv) <= 8 or not all(isinstance(x, str) and x.strip() for x in arxiv) or len(set(arxiv)) != len(arxiv):
            report.fail("metadata", "classification.arxiv must contain 1-8 distinct category codes")
        if not isinstance(msc, list) or len(msc) > 8 or not all(isinstance(x, str) and re.fullmatch(r"\d{2}[A-Z]\d{2}", x) for x in msc) or len(set(msc)) != len(msc):
            report.fail("metadata", "classification.msc2020 must contain at most eight distinct five-character codes")

    sources = metadata.get("sources")
    if isinstance(sources, list) and sources:
        relationships = []
        original = False
        for index, source in enumerate(sources):
            if not isinstance(source, dict):
                continue
            relation = source.get("relationship")
            if isinstance(relation, str):
                relationships.append(relation)
            if not isinstance(relation, str) or relation not in {"formalizes", "adapts", "independently-proves", "background", "other"}:
                report.fail("metadata", f"sources[{index}].relationship is missing or invalid")
            if source.get("type") == "original-proof":
                original = True
                if relation != "other":
                    report.fail("metadata", "an original-proof source must have relationship other")
        if original and any(r not in {"background", "other"} for r in relationships):
            report.fail("metadata", "original-result provenance cannot also declare substantive source-based relationships")
        if not original and not any(r in {"formalizes", "adapts", "independently-proves"} for r in relationships):
            report.fail("metadata", "source-based provenance needs a formalizes/adapts/independently-proves source")
    status = metadata.get("status", {})
    if isinstance(status, dict):
        for field in ("sorry_count", "sorry_in_definitions"):
            if field in status and (type(status[field]) is not int or status[field] != 0):
                report.fail("metadata", f"status.{field} must report zero for this completed proof package")
        if "axioms" in status and (not isinstance(status["axioms"], list) or not all(
            isinstance(a, str) and a in STANDARD_AXIOMS for a in status["axioms"]
        )):
            report.fail("metadata", "status.axioms contains a nonstandard axiom")
    report.facts["metadata_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--source-only", action="store_true", help="check local sources only; do not claim metadata/submission readiness")
    parser.add_argument("--json", type=Path, help="also write a machine-readable report")
    args = parser.parse_args()
    report = Report(args.project.resolve(), args.source_only)
    check_source(report)
    if not args.source_only:
        check_metadata(report)
    source_failed = any(e["section"] == "source" for e in report.errors)
    metadata_failed = any(e["section"] == "metadata" for e in report.errors)
    payload = {
        "scope": "static-local-source-preflight" if args.source_only else "static-local-source-and-metadata-preflight",
        "policy_snapshot": POLICY_SNAPSHOT,
        "checked_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "status": "fail" if report.errors else "pass",
        "source_status": "fail" if source_failed else "pass",
        "metadata_status": "not_checked" if args.source_only else ("fail" if metadata_failed else "pass"),
        "palomar_full_mechanical_verification": "not_run",
        "lean_kernel_verification": "not_run_by_this_script",
        "comparator_verification": "not_run_by_this_script",
        "official_license_detection": "not_run",
        "errors": report.errors,
        "warnings": report.warnings,
        "facts": report.facts,
    }
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Local preflight: {payload['status'].upper()}")
    print(f"Sources: {payload['source_status']}; metadata: {payload['metadata_status']}")
    print(f"Lean source files: {report.facts.get('source_file_count', 0)}; deliberate Challenge holes: {report.facts.get('deliberate_challenge_holes', 0)}")
    for issue in report.errors:
        print(f"ERROR [{issue['section']}]: {issue['message']}")
    for warning in report.warnings:
        print(f"WARNING: {warning}")
    print("This static check does not run Lean, Comparator, licensee, or Palomar's full workflow.")
    if args.source_only:
        print("Source-only mode does not establish metadata or submission readiness.")
    return 1 if report.errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
