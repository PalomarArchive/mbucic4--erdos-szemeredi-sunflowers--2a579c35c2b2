# Verification helpers

From the project root, install Lean using `lean-toolchain`, then run:

```sh
lake exe cache get
lake build
lake env lean scripts/AxiomAudit.lean
python3 -m pip install -r scripts/preflight-requirements.txt
python3 scripts/preflight.py --json verification/local-preflight.json
```

`preflight.py` performs static local checks of module headers, physical source
line limits, the Challenge size, prohibited proof-source tokens, Comparator
configuration, the committed dependency manifest, and the exact local Mathlib
revision and toolchain. It validates `formalization.yaml` against the vendored
v0.4 JSON schema and adds Palomar's required human, provenance, license-file,
classification, and draft-marker checks. It accepts deliberate `sorry` holes
only in the configured Challenge module.

The normal invocation fails if required human attribution is absent, metadata
contains explicit draft placeholders, or a conventional root license has not
been selected. It does not invent names or change metadata. A source-only run
is available while these human decisions are pending:

```sh
python3 scripts/preflight.py --source-only --json verification/source-preflight.json
```

Source-only success says nothing about metadata or submission readiness. The
default check validates fields and catches obvious automated-system names; it
cannot authenticate a person's identity or their agreement to authorship.

This script does not execute Lean, Comparator, the official SPDX license
detector, or Palomar's full workflow. Its token scan is a diagnostic lexer,
not a proof verifier. Exact license detection, authenticated upstream source
resolution, taxonomy membership, and complete Challenge-import validation
remain part of Palomar's full mechanical checks. A green local report is not
registration or endorsement.

`verify-comparator.sh` runs the toolchain's Comparator and independent kernels.
`.github/workflows/lean.yml` provides separate Lean/source and metadata jobs.
The submission snapshot records the three formalization authors, Matija Bucić
as responsible maintainer, the AGPL-3.0 license, and arXiv source credit. The
metadata job checks these completed fields. Original reports under
`verification/` retain their earlier snapshot; later records are named separately.

`.github/workflows/palomar-preflight.yml` provides the official reusable
mechanical preflight at a pinned PalomarSubmission revision. Run it only after
the intended exact snapshot has been pushed to a public repository. This is
not an intake or registration request. The workflow reference and
`pipeline_commit` must remain pinned to the same revision.

The policy snapshot used by these local helpers was checked on 2026-10-20.
`policy-provenance.json` records the authoritative URLs, immutable tool and
schema revisions, and downloaded content hashes. The local metadata validator
also checks the vendored schema's exact SHA-256 digest.
Before actual submission, re-read the current official requirements and
`https://submit.palomar-registry.org/llms.txt` and require a successful full
mechanical preflight for the exact repository, commit, and Comparator config.

## Third-party schema

`schemas/formalization-v0.4.schema.json` is copied without changes from
`mathlib-initiative/formalization.yaml`, revision
`99c678e569c7c4c0772db297c5ddd5e4c9b6322e`, path
`schema/v0.4.schema.json`. The upstream Apache-2.0 license is preserved in
`schemas/UPSTREAM_LICENSE.txt`; it continues to apply to that schema regardless
of the license chosen for this project's original files.

Source:
https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json
