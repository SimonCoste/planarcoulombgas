# Palomar preparation (Theorem C.1)

This nested Lake project is a **local preparation** for a Palomar entry. It is
not a submission. Nothing here was pushed, tagged, or sent to Palomar.

## Canonical repository

The source of truth is GitLab:

**https://gitlab.com/SimonCoste/coulombgas**

The public GitHub repository

**https://github.com/SimonCoste/planarcoulombgas**

is only a **mirror** so that Palomar (which expects GitHub) can fetch a fixed
commit. Please browse, open issues, and contribute on GitLab. Do not treat the
GitHub copy as the development home.

GitLab can keep the GitHub mirror up to date automatically via **push
mirroring** (Settings → Repository → Mirroring repositories → direction
**Push**, URL `https://github.com/SimonCoste/planarcoulombgas.git`, username
+ fine-grained PAT with Contents write access, and Workflows write access if
`.github/workflows` is present). After each push to GitLab, the mirror usually
updates within a few minutes. Push only to GitLab; never push divergent
commits to the GitHub mirror.

Palomar allows a nested Lake project: on the submission form, set the project
path to `lean`. An Apache-2.0 `LICENSE` is at the repository root (required
even for a nested `lean/` project).

## Layout

| Path | Role |
|---|---|
| `Challenge.lean` | Audited statement (Mathlib imports only, deliberate `sorry`) |
| `Solution.lean` | Same names and types, proved from `Hyperu.Minorant.theorem_C1` |
| `comparator.json` | Comparator configuration |
| `formalization.yaml` | Palomar metadata (schema v0.4) |
| `lakefile.toml` | Hyperu library, Challenge, Solution; `dumpCerts` is not a default target |
| `Hyperu/` | Substantive formalization of Appendix C |

Project path relative to the repository root: `lean`.

## Official Palomar workflow (not executed)

Palomar currently expects:

1. A **public GitHub** repository — use the mirror
   `https://github.com/SimonCoste/planarcoulombgas` and submit with project
   path `lean`.
2. An **Apache-2.0 `LICENSE` at the repository root** (present as `LICENSE`).
3. A fixed 40-character commit SHA of a public snapshot, then the
   [submission form](https://palomar-registry.org/how-to-submit).
4. Every `.lean` file in the submitted tree using the Lean `module` header,
   Challenge ≤ 1000 lines / 100 KiB, and Solution axioms among
   `propext`, `Classical.choice`, `Quot.sound` only (`native_decide` /
   `Lean.ofReduceBool` forbidden).

Rules: [how to submit](https://palomar-registry.org/how-to-submit),
[policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
[template](https://github.com/PalomarRegistry/PalomarTemplate),
[agent protocol](https://submit.palomar-registry.org/llms.txt).

## Local Comparator

If `bwrap` and the Palomar Comparator executable are available:

```
lake comparator
```

That local run is not Palomar verification. The GitHub Actions workflow from
the template is the official check, and it was not added.

## Verification status

- **Full build**: `lake build Hyperu Challenge Solution` passes (3,940 jobs).
- **Axiom audit**: `#print axioms theorem_C1` (in `Solution`) reports only
  `[propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero
  `Lean.ofReduceBool`, and zero `native_decide` anywhere in the codebase.
- **Module headers**: all 129 `.lean` files in `lean/` use the Lean `module`
  header (`@[expose] public section` in `Hyperu/`).
- **Challenge limits**: `Challenge.lean` is 78 lines / 3.1 KiB (limit: 1000
  lines / 100 KiB), Mathlib imports only, deliberate `sorry`.
- **Comparator**: `bwrap` is installed locally, while the `comparator`
  executable is not installed on this machine; `comparator.json` is configured
  for `Challenge` vs `Solution`.

## Certificates and kernel reduction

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
