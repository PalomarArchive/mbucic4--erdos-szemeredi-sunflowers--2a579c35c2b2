# The Erdős–Szemerédi sunflower conjecture in Lean

**Formalization authors:** Matija Bucić, Fankang He, and Hyunwoo Lee.

Authorship was updated on **21 October 2026** at the user's explicit direction.
The Lean sources and original verification records, including the six-page
PDF report, are unchanged. The report and the original readiness records
reflect the 20 October snapshot, when authors had not yet been assigned.
The earlier authorship amendment is recorded in
`docs/package-update-2026-10-21.txt` and
`verification/authorship-update-integrity.json`. Its unselected-license status
was superseded by the user's AGPL-3.0 choice later on 21 October 2026.
The current license/source amendment is documented in
`docs/license-and-source-update-2026-10-21.txt` and
`verification/license-source-update-integrity.json`.

## License and paper credit

The original project files are released under the **GNU Affero General Public
License, version 3 only**. The metadata identifier is `AGPL-3.0`, matching the
pinned Palomar license detector. The full, unmodified license text is in
`LICENSE`. No additional licensing or citation conditions are imposed.
The vendored metadata schema retains its separate upstream Apache-2.0 terms
in `scripts/schemas/UPSTREAM_LICENSE.txt`; dependencies keep their own terms.

This formalization develops the main proof from:

> Matija Bucić, Fankang He, and Hyunwoo Lee, *Proof of the Erdős-Szemerédi
> sunflower conjecture*, [arXiv:2610.26686](https://arxiv.org/abs/2610.26686),
> 2026. DOI: [10.48550/arXiv.2610.26686](https://doi.org/10.48550/arXiv.2610.26686).

The paper is the preferred scholarly citation in `CITATION.cff`; its v1 record
is pinned in `formalization.yaml`. The project license does not change the
paper's rights. `docs/public-metadata.txt` lists the metadata and other files
that would be readable if this repository were made public.

**The main proof is complete.** This project formalizes the main vector bound,
the quantitative set-family bound, and the usual conjecture consequence from
the supplied manuscript by Matija Bucić, Fankang He, and Hyunwoo Lee. All three
final Solution declarations compile in Lean **4.35.0-rc2**. Their exported
proof dependencies were also accepted by Lean's `leanchecker`, strict NanoDa,
and con-ron in verified mode. The proof development has no unresolved `sorry`
and uses only `propext`, `Classical.choice`, and `Quot.sound`.

**This is a verified proof and a submission preparation package.** The
`formalization.yaml` now records the three formalization authors. It still
records Matija Bucić as responsible maintainer. The project license is AGPL-3.0.
Palomar's full sandboxed Comparator and
mechanical preflight remain to be run on a suitable host and exact public
repository commit. No submission or registration has been made.

Verification and policy review date: **20 October 2026**. This date describes
the work on the supplied file, not the manuscript's publication date.

## Mathematical results

A set sunflower consists of distinct sets whose pairwise intersections are
one common core. A vector sunflower consists of distinct vectors such that
each coordinate is either constant across all members or pairwise distinct.
The formal definitions require injectivity of the entire indexed tuple, so
repeated members cannot satisfy the forbidden configuration. They add no
uniformity, ordering, core-size, or balancedness restriction.

### Theorem 2: the vector bound

For integers $k\ge 3$, $D\ge 1$, and $n\ge 0$, every vector-sunflower-free
family $V\subseteq [D]^n$ satisfies

$$
|V|\le\left((2k)^{2/(k-1)}D^{1-1/(k-1)}\right)^n.
$$

The compared declaration is `ErdosSzemeredi.vector_bound`. The implementation
uses

$$
\operatorname{vectorBase}(k,D)
=(4k^2)^{1/(k-1)}D^{1-1/(k-1)}.
$$

`Sunflower.vectorBase_eq_manuscript` proves the equality with the manuscript's
expression. The source assumes $n\ge 1$; including $n=0$ is a harmless
extension, useful in the reduction.

### Theorem 1: the set bound

For integers $k\ge 3$ and $N\ge 1$, every $k$-sunflower-free family
$\mathcal F\subseteq 2^{[N]}$ satisfies

$$
|\mathcal F|\le 3\left(2-\frac{1}{16k^3}\right)^N.
$$

The compared declaration is `ErdosSzemeredi.set_bound`. The factor $3$ is
outside the power. Both its constant and its hypotheses agree with Theorem 1.

### The conjecture without a prefactor

The compared declaration `ErdosSzemeredi.sunflower_conjecture` proves

$$
\forall k\ge 3\quad \exists c_k\in(0,2)\quad
\forall N\ge k-1\quad
\forall\,k\text{-sunflower-free }\mathcal F\subseteq 2^{[N]},
\qquad |\mathcal F|\le c_k^N.
$$

The existential quantifier precedes the quantifiers over $N$ and the family.
Thus one constant works for every admissible ground-set size. The proof
combines the quantitative bound with $|\mathcal F|<2^N$: the full power set
contains the empty set and $k-1$ distinct singletons, which form a sunflower.
A geometric tail estimate handles large $N$; a finite maximum of strictly
sub-2 roots handles the remaining sizes.

## Source correspondence and proof architecture

| Manuscript step | Lean files and principal declarations | What is established |
|---|---|---|
| Definitions and Lemma 4 | `Basic.lean` | Ordinary sunflower definitions; on a sunflower-free family, the tester can be nonzero only on the diagonal. |
| Common-space bound, Lemma 3 | `CommonSpace.lean`; `common_space_card_le_terms` | A diagonal tensor with factors in a common finite function space forces the family cardinality to be at most the number of spanning functions. The annihilator and contraction argument is proved. |
| Local interpolation, Lemma 6 | `Interpolation.lean`; `local_interpolation` | The residual support, repeated-value vanishing, telescoping identity, low degrees, and independence of the singled-out coordinate are proved. |
| Finite-grid expansion | `ExpansionDefs.lean`, `GridExpansion.lean`; `exists_lowExpansion` | Lagrange interpolation converts the coefficient functions into a finite monomial expansion while preserving the required low-degree factor. |
| Tensorization and dimension step, Lemma 7 | `Tensor.lean` | Coordinatewise products produce the global tester; a row has sufficiently many low exponents and belongs to the common exponent family. The common-space argument bounds the family by the size of that exponent family. |
| Final estimate after Lemma 7 | `Counting.lean`, `Estimates.lean` | A finite weighted enumerator and proved real-power conversions give the required bound, including the small-alphabet case. |
| Theorem 2 | `VectorBound.lean`; `vector_bound` | The interpolation, tensor, dimension, and counting results combine into the full vector estimate. |
| Vector-to-set transfer, Proposition 8 | `Reduction.lean`, `ReductionEstimates.lean`; `vector_to_set_bound` | Finite permutation double counting implements random-block averaging. Block encoding is injective, preserves sunflowers, and yields the layer and total-family bounds. |
| Choice of constants and Theorem 1 | `Numerical.lean`, `Main.lean` | The alphabet $D=16k^2$, the ratio $C/D=4^{-1/(k-1)}$, and every estimate producing $1/(16k^3)$ are proved. |
| Conjecture consequence | `Conjecture.lean`, `Main.lean`; `absorb_prefactor` | The constant prefactor is removed uniformly for all $N\ge k-1$. |
| Printed notation | `ManuscriptNotation.lean` | The two displayed forms of the vector constant are equal. |

All files in this table are under `Sunflower/`. `Solution.lean` exposes the
three results under the `ErdosSzemeredi` namespace.

The mathematical audit found no substantive gap in the main proof. The
formal development makes several choices explicit:

- **Zero blocks.** Proposition 8 invokes a vector family with dimension zero,
  although the manuscript initially defines its extremal function for positive
  dimensions. The formal reduction handles this case directly: there is at
  most one zero-coordinate vector and the required bound is $1=C^0$.
- **Counting.** The final estimate following Lemma 7 uses a finite weighted generating sum
  instead of the manuscript's Chernoff presentation. It proves the same
  required inequality, first with the stronger intermediate factor
  $4(k-1)^2$ and then with $4k^2$.
- **Averaging.** Random-block averaging is implemented through a finite
  transitive permutation action and double counting, avoiding probabilistic
  notation without changing the estimate.
- **Repeated interpolation prefixes.** The conditional branch in the printed
  construction is redundant after multiplication by the previous remainder,
  which is already zero on that branch. The implementation uses the resulting
  unconditional expression and proves the needed support and independence
  properties.

The introduction's literature assertions, Section 5 applications and
connections, lower-bound comparisons, and the unpublished induced
Erdős–Sauer reduction are outside this formalization. Neither the code nor
this report establishes a literature-priority or novelty claim.

## What was actually checked

| Check | Recorded outcome | Evidence |
|---|---|---|
| Lean elaboration/build | Pass for the complete project | `verification/build.log` |
| Axiom dependencies | Exactly the three standard axioms for all compared theorems and audited central lemmas | `verification/axioms.log` |
| Challenge/Solution source audit | Three theorem headers and six definition bodies match after whitespace normalization | `verification/statement-surface-comparison.json` |
| Mathematical statement review | No weakened definition, extra theorem hypothesis, or proof hole identified | `verification/formal-statement-review.txt` |
| Lean kernel replay | Accepted, exit 0; 15.892 seconds | `verification/leanchecker.log` |
| NanoDa, strict axiom allowlist | Accepted, exit 0; 25,897 declarations; 3.692 seconds | `verification/nanoda.log` |
| con-ron, verified mode | Accepted, exit 0; 24,461 declarations; 11.575 seconds | `verification/con-ron.log` |
| Static source preflight | Pass; 19 Lean source files; three intentional Challenge holes | `verification/source-preflight.json` |
| Original metadata/readiness preflight (20 October) | Expected failure before attribution, maintainers, and license were selected; author attribution was subsequently filled on 21 October | `verification/local-preflight.json` |
| Palomar sandboxed Comparator | Could not start its required sandbox in this host | `verification/comparator-vector.log` |
| Palomar full mechanical preflight | Not run | Prepared workflow in `.github/workflows/palomar-preflight.yml` |

The three direct kernel runs replayed the same fresh export containing the
dependency closure of **all three final Solution declarations**. The export
contains only `propext`, `Classical.choice`, and `Quot.sound` as axioms, and no
unsafe top-level declarations. Its source hashes were unchanged during the
export. Exact commands, executable hashes, timestamps, and result hashes are
recorded in `verification/direct-kernels.json` and
`verification/export-summary.json`.

NanoDa also emitted the pretty-printer diagnostic `Unable to print axioms`.
It reported zero typechecker errors and returned success with strict axiom
enforcement enabled. The export's actual axiom declarations were separately
enumerated. This diagnostic is retained in the original log. The tools count
inductive blocks, constructors, recursors, and quotient primitives differently,
which explains the differing declaration totals.

The full Comparator attempt stopped with:

```text
bwrap: Can't mount proc on /newroot/proc: Operation not permitted
error: Child exited with 1
```

That attempt targeted the completed vector declaration before the other
results were assembled and failed before mathematical comparison. It is
preserved as evidence of the host limitation, not as a test of the final
three-declaration configuration. No sandbox protection was disabled. The
later successful direct kernel runs are additional verification; they do not
replace Palomar's sandboxed Challenge-to-Solution comparison or full workflow.

### Deliberate statement holes

`Challenge.lean` imports only Mathlib, defines the six mathematical notions
directly, and states the three targets with deliberate `sorry` placeholders.
This is the intended Palomar statement surface. `Solution.lean` imports the
completed proof and **does not import Challenge**. There are no proof holes
in Solution or in its project proof dependencies. The compiled/exported
Solution dependencies do not contain `sorryAx`, `Lean.ofReduceBool`, or any
custom axiom.

## Reproducing the verification

Install Lean through the standard Lean/Elan setup, then enter this directory.
The `lean-toolchain` selects the exact release candidate. The committed
`lake-manifest.json` pins Mathlib and its transitive Git dependencies. Do not
run `lake update` when reproducing this snapshot.

```sh
lake exe cache get
lake build
lake env lean scripts/AxiomAudit.lean
python3 scripts/replay-kernels.py
```

`replay-kernels.py` rebuilds Solution, creates a fresh dependency export, audits
its target declarations and axiom list, and sequentially runs `leanchecker`,
NanoDa, and verified con-ron. It records new evidence under
`.lake/direct-kernel-audit/`, leaving the supplied historical logs intact.
The export is about 125 MB and is regenerated rather than shipped. Its exact
byte hash can depend on the toolchain and export environment; kernel success
and the audited declarations are the substantive checks.

Static repository and metadata checks require Python 3.11 or newer:

```sh
python3 -m pip install -r scripts/preflight-requirements.txt
python3 scripts/preflight.py --source-only
python3 scripts/preflight.py
```

The last command is a local readiness gate. The submission snapshot now has
complete author, maintainer, and license fields. Run it after restoring the
pinned dependencies. A source-only pass is not a metadata, Comparator, or
Palomar pass.

On a Linux host supporting the required bubblewrap namespace/proc mounts,
run the supplied current Palomar template helper:

```sh
bash scripts/verify-comparator.sh
```

It uses the selected toolchain's `lake comparator` and bundled independent
kernels. It creates its own temporary kernel configuration. Do not add an
`external_kernels` field to the submitted `comparator.json`.

## Completing the Palomar preparation

The repository follows Palomar's ordinary root layout. It is the substantive
proof development, not a wrapper pointing to a different development. The
remaining steps are concrete:

1. **Human metadata recorded.** `project.authors` names exactly Matija Bucić,
   Fankang He, and Hyunwoo Lee, in manuscript order. The submission snapshot
   names Matija Bucić as responsible maintainer. Bibliographic source authors
   are unchanged. Automated assistance remains disclosed under `automation`.
2. **License recorded.** `project.license` is `AGPL-3.0`, with the standard
   AGPL version 3 text in the single operative root `LICENSE` file and a
   version-3-only grant above. The earlier Apache proposal is archived as
   `docs/history/Apache-2.0-unapplied-proposal.txt`. The paper and dependencies
   retain their own terms.
3. **Pass the local gate.** The metadata draft header has been removed. Keep
   scope, automation, and review limitations accurate. Update verification
   status only after the corresponding check actually succeeds.
4. **Create the intended public GitHub snapshot.** Commit the source,
   metadata, manifest, workflows, documentation, and chosen license, then push
   the exact commit and record its full 40-character SHA. Generated `.lake`
   files and the large export should not be committed.
5. **Run the prepared full Palomar workflow.** Dispatch
   `.github/workflows/palomar-preflight.yml` at that exact commit. It pins both
   the reusable workflow and `pipeline_commit` to the same PalomarSubmission
   revision, uses `mode: full` and `execution_profile: palomar-standard-v1`, and
   selects `comparator.json`. A mechanical report with `status: pass` is
   required before agent intake. This workflow does not itself request
   registration.
6. **Proceed to intake only with the responsible person's authorization.**
   Re-read the current requirements and the submission host's `llms.txt`
   before actual intake. Registration is a later explicit decision after
   reviewing the resulting record and review. This preparation work did not
   perform either step.

The separate `lean.yml` workflow builds Lean, audits axioms, and checks the
sources; its metadata job checks the completed metadata after dependencies
have been restored.
See `scripts/README.md` for the exact scope of each helper.

### Verification report

`docs/erdos_szemeredi_lean_verification.pdf` is the preserved six-page report
from 20 October 2026. Its statements about unassigned authors describe that
historical snapshot. Later attribution, licensing, and source-credit updates
are documented in `docs/package-update-2026-10-21.txt` and
`docs/license-and-source-update-2026-10-21.txt`. The original generator also describes
that snapshot; regenerating it reproduces the historical attribution text.
It reads the retained evidence and checks the recorded proof-source hashes.
To reproduce that report without rebuilding Lean:

```sh
python3 -m pip install -r docs/report-requirements.txt
python3 docs/make-verification-report.py
```

### Suggested manuscript verification wording

The supplied PDF already says that the proof was verified in Lean 4.35 and
will be available through Palomar. An accurate description of this package
at the present stage is:

> The proofs of Theorems 1 and 2, together with the stated consequence for the
> Erdős–Szemerédi sunflower conjecture, have been formalized in Lean 4.35.0-rc2
> using Mathlib. The exported proof dependencies have also been checked with
> NanoDa and con-ron. Preparation for submission to the Palomar Registry is
> in progress.

Add an actual immutable repository link or Palomar entry only after it exists.
The original PDF has not been edited.

## Provenance and exact pins

| Component | Exact identity |
|---|---|
| Mathematical source | Bucić, He, Lee, *Proof of the Erdős-Szemerédi sunflower conjecture*, [arXiv:2610.26686v1](https://arxiv.org/abs/2610.26686v1), submitted 19 October 2026 |
| Source SHA-256 | `c127b9a031b600d7fef000fc09ed21ea724ff82aa70d7d3c70f72a7d9c141ea7` |
| Lean toolchain | `leanprover/lean4:v4.35.0-rc2` |
| Lean source revision | `11acb17ec6b07a8f9e9173e6845197929540936b` |
| Mathlib revision | `065356127b1dc0016f66b7283ce0ce2c4055aa55` |
| PalomarSubmission workflow revision | `d4e41c1d5b0d114c4859e6e5831dc6d3ad1d0d44` |
| Metadata schema version | `v0.4` |
| Schema source revision | `99c678e569c7c4c0772db297c5ddd5e4c9b6322e` |
| Checked export SHA-256 | `1fb7422bea6a529098625c5d7e68ba67793c19af2a7670de06d870308cca4a66` |

The user supplied the public arXiv source link on 21 October 2026. The
original attachment's content hash is retained separately so the exact input
to the recorded verification remains identifiable; the public PDF has not
been compared byte for byte. The date in the unchanged Challenge source note
means the date the attachment was received. Bibliographic source attribution,
AGPL licensing, and automation details are recorded in `formalization.yaml`
and `CITATION.cff`.

### Primary references for submission requirements

Requirements were checked on 20 October 2026. The current template script and
toolchain policy govern the bundled `lake comparator` workflow; some web prose
still describes an earlier separately installed Comparator arrangement.

- [Palomar: How to submit](https://palomar-registry.org/how-to-submit)
- [Palomar submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
- [Pinned toolchain policy](https://github.com/PalomarRegistry/PalomarSubmission/blob/d4e41c1d5b0d114c4859e6e5831dc6d3ad1d0d44/toolchains.json)
- [Pinned full reusable workflow](https://github.com/PalomarRegistry/PalomarSubmission/blob/d4e41c1d5b0d114c4859e6e5831dc6d3ad1d0d44/.github/workflows/submission.yml)
- [Palomar template verification helper](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh)
- [Palomar agent intake protocol](https://submit.palomar-registry.org/llms.txt)
- [Pinned formalization metadata schema](https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json)

The vendored schema and its upstream license are in `scripts/schemas/`.
No third-party manuscript or Mathlib source is bundled in the distributable;
the pinned dependencies are restored by Lake.
