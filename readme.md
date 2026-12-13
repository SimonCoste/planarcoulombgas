# Hyperuniformity and number rigidity

Project site (PDFs, simulation, Lean notes): **[coulombgas-794b31.gitlab.io](https://coulombgas-794b31.gitlab.io/)**.

**Canonical repository:** [gitlab.com/SimonCoste/coulombgas](https://gitlab.com/SimonCoste/coulombgas).  
This GitHub repository ([SimonCoste/planarcoulombgas](https://github.com/SimonCoste/planarcoulombgas)) is a public mirror for Palomar; please open issues and contribute on GitLab.

The consolidated paper is [paper/main.pdf](paper/main.pdf) (also on the site as [main.pdf](https://coulombgas-794b31.gitlab.io/main.pdf)). Its only source file is [paper/main.tex](paper/main.tex), which contains the bibliography and appendix and requires no other project files.

The introduction presents the quartic spectral bound as the common step behind perimeter-order disk variance and number rigidity. The main text proves localized translation estimates by differentiating the Gibbs density, and obtains the finite-volume bound $CR^2/(\log R)^{2/3}$ without clipping. Appendix A proves the spectral theorem. The external inputs remain the Armstrong–Serfaty microscopic local law and the covariance spectral representation; the eighth moments used in the proof follow from the same local law.

The independent companion [local-law paper](paper/ll.pdf) ([source](paper/ll.tex)) proves the microscopic input. A single random-cell energy and entropy calculation gives its area-order global starting bound and also handles bounded positive backgrounds.

Build with a standard TeX Live installation and `latexmk`:

```bash
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

Run `latexmk -c main.tex` afterward to remove build files while keeping the PDF.

The separate [lean/](lean/) project formalizes Appendix C, Theorem C.1 (sharp planar Gaussian minorants). See [lean/PALOMAR.md](lean/PALOMAR.md) and the site page [lean.html](https://coulombgas-794b31.gitlab.io/lean.html). Downloaded references in [docs/](docs/) are for research use; neither Lean nor `docs/` is needed to build the paper. Build Lean from `lean/` with `lake exe cache get` followed by `lake build`.

The [simplification plan](paper/simplification-plans.pdf) and [research progress note](paper/simplification-progress.pdf) ([source](paper/simplification-progress.tex), updated November 24, 2026) record the derivation and remaining research directions. The translation argument is integrated into `main.tex`; the mean-energy replacement and fixed-parameter iteration are in `ll.tex`. Partitioning the continuum density into mass-one cells after constructing its field removes integer rounding and internal interface fluxes. Two further shortcuts replace the four shifted grids in the close-pair proof and the polar acceleration calculation by elementary product identities. The note also records an exact conditional score cancellation and the self-energy obstruction to naive field transport. Both papers remain self-contained source files and do not depend on these research notes. Checks run with `python3 research/check_simplification.py` (requires SymPy) and `python3 research/check_annealed_screening.py` (standard library only); they verify algebra and finite examples, not the analytic estimates.

## Palomar

Theorem C.1 is prepared as a [Palomar](https://palomar-registry.org/) entry from the nested Lake project in [lean/](lean/) (Challenge / Solution / `comparator.json` / `formalization.yaml`). The GitHub mirror exists only so Palomar can fetch a public commit; development stays on GitLab. Submission uses repository `SimonCoste/planarcoulombgas`, project path `lean`, and a fixed 40-character commit SHA.

Current submission status page:

https://submit.palomar-registry.org/s#90d9d6767b4c3cd0402c28469701ee87e053bfc058550d9cab782d3ce24ffe46

Preparation notes: [lean/PALOMAR.md](lean/PALOMAR.md). How to submit: [palomar-registry.org/how-to-submit](https://palomar-registry.org/how-to-submit).
