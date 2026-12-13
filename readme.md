# Hyperuniformity and number rigidity

**Canonical repository:** [gitlab.com/SimonCoste/coulombgas](https://gitlab.com/SimonCoste/coulombgas).  
This GitHub repository ([SimonCoste/planarcoulombgas](https://github.com/SimonCoste/planarcoulombgas)) is a public mirror for Palomar; please open issues and contribute on GitLab.

The consolidated paper is [paper/main.pdf](paper/main.pdf). Its only source file is [paper/main.tex](paper/main.tex), which contains the bibliography and appendix and requires no other project files.

The introduction presents the quartic spectral bound as the common step behind perimeter-order disk variance and number rigidity. The main text proves localized translation estimates by differentiating the Gibbs density, and obtains the finite-volume bound $CR^2/(\log R)^{2/3}$ without clipping. Appendix A proves the spectral theorem. The external inputs remain the Armstrong–Serfaty microscopic local law and the covariance spectral representation; the eighth moments used in the proof follow from the same local law.

The independent companion [local-law paper](paper/ll.pdf) ([source](paper/ll.tex)) proves the microscopic input. A single random-cell energy and entropy calculation gives its area-order global starting bound and also handles bounded positive backgrounds.

Build with a standard TeX Live installation and `latexmk`:

```bash
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

Run `latexmk -c main.tex` afterward to remove build files while keeping the PDF.

The separate [lean/](lean/) project and downloaded references in [docs/](docs/) are retained for research use; neither is needed to build the paper. The Lean project is an earlier partial formalization with axioms and unfinished proofs, not a verification of the consolidated paper. It uses the versions pinned in its toolchain and Lake files; build it from `lean/` with `lake exe cache get` followed by `lake build`.

The [simplification plan](paper/simplification-plans.pdf) and [research progress note](paper/simplification-progress.pdf) ([source](paper/simplification-progress.tex), updated November 24, 2026) record the derivation and remaining research directions. The translation argument is integrated into `main.tex`; the mean-energy replacement and fixed-parameter iteration are in `ll.tex`. Partitioning the continuum density into mass-one cells after constructing its field removes integer rounding and internal interface fluxes. Two further shortcuts replace the four shifted grids in the close-pair proof and the polar acceleration calculation by elementary product identities. The note also records an exact conditional score cancellation and the self-energy obstruction to naive field transport. Both papers remain self-contained source files and do not depend on these research notes. Checks run with `python3 research/check_simplification.py` (requires SymPy) and `python3 research/check_annealed_screening.py` (standard library only); they verify algebra and finite examples, not the analytic estimates.
