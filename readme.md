# The planar Coulomb gas

Self-contained theory of the two-dimensional one-component plasma (2DOCP) at every positive temperature, by Simon Coste (Université Paris Cité).

**Project site:** [coulombgas-794b31.gitlab.io](https://coulombgas-794b31.gitlab.io/) (survey PDF, crystallization notes, simulation, Lean page, slides).  
**Canonical repository:** [gitlab.com/SimonCoste/coulombgas](https://gitlab.com/SimonCoste/coulombgas).  
**GitHub mirror** (Palomar only): [SimonCoste/planarcoulombgas](https://github.com/SimonCoste/planarcoulombgas) — please open issues and contribute on GitLab.

## Scope

The survey [paper/main.pdf](paper/main.pdf) ([online](https://coulombgas-794b31.gitlab.io/main.pdf); source [paper/main.tex](paper/main.tex)) develops a unified, mostly elementary account of:

- microscopic local laws and short-range repulsion
- hyperuniformity, stationary bulk limits, and number rigidity
- Gaussian free field (GFF) fluctuations in the bulk
- free-energy expansion and the Leblé–Serfaty variational principle
- zero-temperature crystallization on rotated triangular lattices ($\beta=\infty$), via the Cohn–Kumar / OpenAI sharp Gaussian minorant (Appendix C)

Still open or only sketched in the survey: DLR equations and uniqueness of bulk limits, a fully self-contained finite-volume perimeter-order variance theorem at the optimal scale, and the crystallization phase transition at finite $\beta$. Progress toward finite-temperature crystallization is in [paper/crystallization.pdf](https://coulombgas-794b31.gitlab.io/crystallization.pdf) ([source](paper/crystallization.tex)).

A companion local-law note [paper/ll.pdf](paper/ll.pdf) ([source](paper/ll.tex)) supplies the microscopic input used by the survey.

## Build the survey

```bash
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

Then `latexmk -c main.tex` to remove auxiliaries while keeping the PDF. No other project files are required for that build.

## Lean formalization

The [lean/](lean/) project formalizes Appendix C, Theorem C.1 (sharp planar Gaussian minorants for every $\alpha>0$), with Challenge / Solution surfaces for Palomar. Notes: [lean/PALOMAR.md](lean/PALOMAR.md), site: [lean.html](https://coulombgas-794b31.gitlab.io/lean.html).

```bash
cd lean && lake exe cache get && lake build
```

References downloaded into [docs/](docs/) are for research; they are not needed to build the paper or the Lean library.

## Palomar

The [submission notes](lean/PALOMAR.md) give the checks for Theorem C.1.
Use the full commit SHA on the [GitHub mirror](https://github.com/SimonCoste/planarcoulombgas),
project path `lean` and Comparator path `lean/comparator.json`.
Palomar reads `lean/formalization.yaml` by default.

The private submission status URL is kept only locally (gitignored), not in this repository.

## Research notes

Internal derivation notes ([simplification plan](paper/simplification-plans.pdf), [progress note](paper/simplification-progress.pdf)) record shortcuts behind the survey; the papers themselves are self-contained. Optional algebra checks: `python3 research/check_simplification.py` (SymPy) and `python3 research/check_annealed_screening.py`.
