#!/usr/bin/env python3
"""Export the three Solution theorems and replay them with bundled kernels.

Usage: python3 scripts/replay-kernels.py [--output DIRECTORY]
Requires the pinned Lean toolchain, Lake dependencies, Python 3, and the
leanexport, leanchecker, nanoda_bin, and con-ron binaries from that toolchain.
Checks run sequentially; con-ron uses its verified mode with four workers.
This records separate local checks. Palomar's sandboxed Comparator is a
separate required verification step: scripts/verify-comparator.sh.
"""
from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

THEOREMS = [
    'ErdosSzemeredi.vector_bound',
    'ErdosSzemeredi.set_bound',
    'ErdosSzemeredi.sunflower_conjecture',
]
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
PROJECT = Path(__file__).resolve().parents[1]


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()


def source_hashes() -> dict[str, str]:
    paths = [PROJECT / name for name in
             ['Solution.lean', 'Challenge.lean', 'lean-toolchain', 'lake-manifest.json']]
    paths += sorted((PROJECT / 'Sunflower').glob('*.lean'))
    return {str(p.relative_to(PROJECT)): digest(p) for p in paths}


def export_summary(path: Path) -> dict:
    names = {0: ''}
    records = Counter()
    axioms, declarations, unsafe = [], set(), []
    metadata = None
    lines = 0
    with path.open() as f:
        for line in f:
            lines += 1
            obj = json.loads(line)
            records[','.join(sorted(obj))] += 1
            if 'meta' in obj:
                metadata = obj['meta']
            if 'in' in obj:
                item = obj['str'] if 'str' in obj else obj['num']
                prefix = names[item['pre']]
                suffix = item.get('str', str(item.get('i', '')))
                names[obj['in']] = (prefix + '.' if prefix else '') + suffix
            for kind in ['axiom', 'def', 'thm', 'opaque', 'quot']:
                if kind not in obj:
                    continue
                item = obj[kind]
                name = names[item['name']]
                declarations.add(name)
                if kind == 'axiom':
                    axioms.append(name)
                if item.get('isUnsafe') or item.get('safety') == 'unsafe':
                    unsafe.append(name)
    return {
        'metadata': metadata,
        'ndjson_lines': lines,
        'record_types': dict(records),
        'axioms': axioms,
        'unsafe_top_level_declarations': unsafe,
        'requested_theorems_present': {name: name in declarations for name in THEOREMS},
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path,
                        default=PROJECT / '.lake' / 'direct-kernel-audit')
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    lake = shutil.which('lake')
    if lake is None:
        raise SystemExit('Lake is required; install/select the pinned lean-toolchain first.')
    subprocess.run([lake, 'build', 'Solution'], cwd=PROJECT, check=True)
    prefix = Path(subprocess.check_output(
        [lake, 'env', 'lean', '--print-prefix'], cwd=PROJECT, text=True).strip())
    binary_dir = prefix / 'bin'
    tool_names = ['lean', 'leanexport', 'leanchecker', 'nanoda_bin', 'con-ron']
    for name in tool_names:
        if not (binary_dir / name).is_file():
            raise SystemExit(f'Required pinned-toolchain binary is missing: {binary_dir / name}')
    env = dict(os.environ)
    env['PATH'] = str(binary_dir) + os.pathsep + env.get('PATH', '')
    result = {
        'started_utc': datetime.now(timezone.utc).isoformat(),
        'scope': 'Fresh Solution dependency-closure export and separate direct kernel replay; '
                 'Palomar sandboxed Comparator must be run separately.',
        'project': str(PROJECT),
        'theorems': THEOREMS,
        'permitted_axioms': AXIOMS,
        'toolchain': (PROJECT / 'lean-toolchain').read_text().strip(),
        'binaries': {name: {'path': str(binary_dir / name),
                           'sha256': digest(binary_dir / name)} for name in tool_names},
        'source_sha256_before': source_hashes(),
        'checks': {},
    }
    report = out / 'audit.json'

    def save() -> None:
        report.write_text(json.dumps(result, indent=2) + '\n')

    export = out / 'solution.ndjson'
    command = [lake, 'env', str(binary_dir / 'leanexport'), 'Solution', '--', *THEOREMS]
    started = time.monotonic()
    with export.open('wb') as stdout, (out / 'export.stderr.log').open('wb') as stderr:
        p = subprocess.run(command, cwd=PROJECT, env=env, stdout=stdout, stderr=stderr)
    result['export'] = {'command': command, 'exit_code': p.returncode,
                        'seconds': time.monotonic() - started, 'path': str(export),
                        'bytes': export.stat().st_size, 'sha256': digest(export)}
    result['source_sha256_after'] = source_hashes()
    result['sources_unchanged'] = result['source_sha256_before'] == result['source_sha256_after']
    save()
    if p.returncode or not result['sources_unchanged']:
        print('Export failed or source files changed during export. See audit.json.', file=sys.stderr)
        return 1
    summary = export_summary(export)
    result['export_summary'] = summary
    save()
    if (set(summary['axioms']) - set(AXIOMS) or summary['unsafe_top_level_declarations']
            or not all(summary['requested_theorems_present'].values())):
        print('Export axiom, safety, or target-presence audit failed.', file=sys.stderr)
        return 1
    config = {
        'export_file_path': str(export), 'use_stdin': False,
        'permitted_axioms': AXIOMS,
        'unpermitted_axiom_hard_error': True,
        'unsafe_permit_all_axioms': False,
        'nat_extension': True, 'string_extension': True,
        'num_threads': 4, 'print_success_message': True,
    }
    config_path = out / 'nanoda.json'
    config_path.write_text(json.dumps(config, indent=2) + '\n')
    commands = [
        ('leanchecker', [str(binary_dir / 'leanchecker'), '--from-export', str(export)]),
        ('nanoda', [str(binary_dir / 'nanoda_bin'), str(config_path)]),
        ('con-ron', [str(binary_dir / 'con-ron'), '--verified', '--jobs=4',
                     '--progress=1000', str(export)]),
    ]
    for name, command in commands:
        started = time.monotonic()
        log = out / f'{name}.log'
        with log.open('wb') as f:
            p = subprocess.run(command, cwd=PROJECT, env=env, stdout=f, stderr=subprocess.STDOUT)
        outcome = {'command': command, 'exit_code': p.returncode,
                   'seconds': time.monotonic() - started,
                   'log': str(log), 'log_sha256': digest(log)}
        if name == 'nanoda':
            outcome['configuration'] = config
        result['checks'][name] = outcome
        save()
        print(json.dumps({'checker': name, 'exit_code': p.returncode,
                          'seconds': outcome['seconds']}), flush=True)
    result['finished_utc'] = datetime.now(timezone.utc).isoformat()
    result['export_hash_unchanged'] = result['export']['sha256'] == digest(export)
    result['all_checkers_exit_zero'] = all(
        item['exit_code'] == 0 for item in result['checks'].values())
    save()
    return 0 if result['all_checkers_exit_zero'] and result['export_hash_unchanged'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
