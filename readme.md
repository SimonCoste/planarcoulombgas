# Hyperuniformity and number rigidity

The consolidated paper is [paper/main.pdf](paper/main.pdf). Its only source file is [paper/main.tex](paper/main.tex), which contains the bibliography and appendix and requires no other project files.

The introduction presents the quartic spectral bound as the common step behind perimeter-order disk variance and number rigidity. The full localized-translation argument is in the main text; Appendix A proves the spectral theorem. The quantitative finite-volume argument is retained. The external inputs are the Armstrong–Serfaty microscopic local law and the covariance spectral representation.

Build with a standard TeX Live installation and `latexmk`:

```bash
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

Run `latexmk -c main.tex` afterward to remove build files while keeping the PDF.

The separate [lean/](lean/) project and downloaded references in [docs/](docs/) are retained for research use; neither is needed to build the paper. The Lean project is an earlier partial formalization with axioms and unfinished proofs, not a verification of the consolidated paper. It uses the versions pinned in its toolchain and Lake files; build it from `lean/` with `lake exe cache get` followed by `lake build`.
