# Palomar preparation (Theorem C.1)

This nested Lake project contains the statement and proof of Theorem C.1
for Palomar. Each submission refers to a fixed commit on the GitHub mirror.

## Resubmitting C.1

Use the [submission form](https://submit.palomar-registry.org/) with the
following repository-relative paths. A failed verification needs a new
submission at the corrected commit.

| Field | Value |
|---|---|
| Repository | `https://github.com/SimonCoste/planarcoulombgas` |
| Commit | Full 40-character SHA of the tested snapshot on GitHub |
| Project path | `lean` |
| Comparator configuration | `lean/comparator.json` |
| Metadata | `lean/formalization.yaml` (the default for this project) |
| Theorem selected by Comparator | `theorem_C1` |

[GitLab](https://gitlab.com/SimonCoste/coulombgas) is the canonical repository
for development and issues. Push to GitLab and check that its GitHub mirror
has the same commit before using the form. Keep the private status link out
of version control.

## Layout

| Path | Role |
|---|---|
| `Challenge.lean` | Audited statement (Mathlib imports only, deliberate `sorry`) |
| `Solution.lean` | Same names and types, proved from `Hyperu.Minorant.theorem_C1` |
| `comparator.json` | Comparator configuration |
| `formalization.yaml` | Palomar metadata (schema v0.4) |
| `lakefile.toml` | Hyperu library, Challenge and Solution |
| `Hyperu/` | Substantive formalization of Appendix C |

## Checks before submission

The repository has an Apache-2.0 `LICENSE` at its root. Keep the Lean module
headers on all project sources and each source within 10,000 lines. The
Challenge has tighter limits of 1,000 lines and 100 KiB.

For a full mechanical preflight use the
[Palomar reusable workflow](https://github.com/PalomarRegistry/PalomarSubmission#readme)
with the source commit and paths above, `mode: full` and
`execution_profile: palomar-standard-v1`. Pin the workflow and
`pipeline_commit` to the same revision of PalomarSubmission. A passing run
checks mechanical verification only. Palomar handles rendering, editorial
review and registration separately.

See the [submission guide](https://palomar-registry.org/how-to-submit),
[policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
and [agent protocol](https://submit.palomar-registry.org/llms.txt).

## Local Comparator

`theorem_C1` is the only proof left open in `Challenge.lean`. Keep
`definition_names` empty. [Palomar](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md#23-comparator-configuration)
reserves that list for definitions whose bodies the solution must supply.
`MinorantAt` is a structure and the lattice and Gaussian are already defined.
Comparator checks them as dependencies of the theorem.

Both modules use `@[expose] public section` so that Lean gives the auxiliary
proofs in these definitions the same names. With `public section` alone,
private names include the module name and the comparison fails at `A2dual`.

From `lean/`, run the comparator bundled with Lean 4.35 on a Linux host
with working Bubblewrap.

```bash
lake build Hyperu Challenge Solution
lake comparator
```

The local command compares the statements, checks the axioms and replays
the proof in Lean. [Palomar's verification policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/docs/specification.md)
also requires independent replay with con-ron or, if con-ron cannot decide,
con-leche. Palomar runs NanoDa separately and ignores the optional local
`enable_nanoda` switch. A NanoDa stack overflow is a warning.

## Verification status

- `lake build Hyperu Challenge Solution` passes.
- After `import Solution`, `#print axioms theorem_C1` reports only
  `[propext, Classical.choice, Quot.sound]`.
- All 129 project Lean files use the Lean `module` header. The longest
  has 2,107 lines.
- `Challenge.lean` has 78 lines and 3,139 bytes. It imports only Mathlib
  and contains one deliberate `sorry`.

## Certificates and kernel reduction

The proof of the matrix bounds transports the four norms and residuals
together along `resolventPack_eq` before taking projections. This lets the
kernel use the checked Gauss–Jordan tables for both inequalities. The
column checks run in two groups. Each jet estimate and each Taylor
remainder has its own kernel proof.

For each of the 14 sign cells, `CertSign.lean` builds two tables of Taylor
coefficients. The proof records their integer endpoints after every four
waves. Mathlib's `eval%` proposes these values. Lean checks all entries of
each block with `decide +kernel` before using them in the next block.
This bounds the memory needed to replay a single proof. The final tables
are then used to check the Bernstein inequalities.

All interval-arithmetic certificates (`CertR`, `CertRSoundness`,
`RowWidthBounds`, `CertJet`, `CertCurv`, `CertSign`, `CertSignSoundness`)
are checked purely in the Lean kernel (`decide +kernel`) without
`native_decide`, using literal-equality caching (`CertLit.lean`,
`CertRDefs.lean`, `CertRCacheBase.lean`, `CertRGJMinus.lean`,
`CertRGJPlus.lean`, and per-section caches in `CertJet.lean` and
`CertSign.lean`) plus structural nonnegativity proofs in
`CellPolynomialDischarge.lean` and `ComparatorProximity.lean`.

## Statement fidelity

The paper’s minorant is real-valued. Lean uses `SchwartzMap Plane ℂ` with
`(f x).im = 0`. Fourier convention, Gaussian `k_α`, lattice `A₂` and dual,
contact, and vanishing are those of Theorem C.1.
