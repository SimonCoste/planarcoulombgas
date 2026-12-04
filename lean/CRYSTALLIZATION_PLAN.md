# Formalizing sixfold order

The target in `paper/crystallization.tex` is Conjecture 1.1. Proposition 1.2 is a conditional theorem. The full pre-review argument, with its original equation labels, is in `legacy/crystallization_archive/crystallization_before_proof_review.tex`.

1. **Finite sign sums.** Start with equation `eq:even`. Index signs by functions on a finite vertex type. Expand the edge product over subsets and pair assignments differing at a vertex of odd degree. Specialize to a triangle and a forest. These proofs need only finite sums and real exponential identities.
2. **The observable.** For locally finite counting measures on the plane, express both ordered-pair sums as integrals of compactly supported continuous kernels against the product measure. Extend the angular kernel by zero near the diagonal. Prove boundedness, continuity, translation covariance and the rotation law before introducing a probability measure.
3. **The finite-volume criterion.** State `prop:criterion` with the good-event deficit, exceptional probability and minimizing subsequential limit as explicit hypotheses. Prove the mean bound by integration over the hexagon, stationarity by its symmetric-difference bound, and the second-moment inequality by Jensen at each finite scale. Keep existence of the order-parameter limit as a separate mean ergodic lemma.
4. **Independent analytic lemmas.** Formalize the three-direction quadratic identity, then the triangle bound assuming a quantified spring constant. For the disk estimate, state geometric rigidity on a disk with the scale-independent constant, then apply scalar harmonic Caccioppoli. The torus comparison takes the Gaussian minorant, its contact conditions and the Fourier convention as inputs.

The open interfaces are a summable cluster expansion including even cycles, an estimate retaining the longitudinal energy at a boundary, a contour occurrence bound uniform in remote contours, the good-event deficit for the unrestricted law, and a minimizing bulk limit for the same exterior condition. Each needs a mathematical proof before instantiating the finite-volume criterion.

Use the existing `Hyperu` Lake target for imported modules. Run `lake build Hyperu` from `lean/` and inspect `#print axioms` on each exported theorem. Keep unresolved hypotheses in theorem signatures so that the conditional conclusions can be used independently.

## Separated dipoles

For lemma `lem:insert`, first derive the insertion ratio by summing a single sign. Use the uniform tilted covariance estimate as the analytic hypothesis for the field bound. Its proof uses Gaussian integration and Brascamp–Lieb. For equation `eq:sign-cut`, encode a cut as a rectangular matrix, apply the field bound twice, and diagonalize the Gaussian quadratic form. The disk compression is a separate continuum lemma. The perimeter estimate only uses counting translates of a nearest-neighbor path and summing a squared kernel. These results apply to the separated dipole model under the stated spectral bound.

## Strong coupling and occupations

For proposition `prop:quadratic-defects`, first prove the pointwise independence-polynomial deletion inequality by induction on a finite vertex set. The occupied numerator becomes nonnegative after Gaussian integration. Preserve the exact identity “total equals occupied plus deleted” when passing to probabilities. The analytic input is the characteristic function of a centered, possibly degenerate Gaussian. A common positive semidefinite completion, the removable diagonal and the local activity condition are separate hypotheses. The two-sector Korn estimate supplies a removable diagonal only under the stated annular compatibility and coercivity hypotheses. The microscopic Gibbs comparison remains open.

## Microscopic repairs and annuli

- For `lem:two-moments`, use midpoint and half-difference coordinates. The real Jacobian of the collar map is the squared modulus of its complex determinant. In `prop:far-exterior`, match the traceless quadratic Taylor term and carry the radial trace term explicitly.
- In `lem:finite-gap`, take the subsequential limit of the atomic configurations before choosing a frequency ball at each Gaussian scale. Fatou acts on the measurable Gaussian excess. In `prop:bounded-repair`, choose the core contraction, number of collar pairs, separation, observation radius, tolerance and torus size in dependency order.
- In `lem:torus-crowding`, first prove the circular mean formula for the lifted torus Green function. Iterate the occupancy recursion on the integer threshold until it exceeds the particle count.
- For `prop:annular-cost`, state a single-valued compatible matrix field and its period as data. Prove the two-sector rotation estimate on a unit annulus, rescale it, then charge disjoint annuli to the global edge sum. Separately derive the entropy estimate with a uniformly permuted lattice trial. The result controls expected total Burgers cost; an exponential insertion estimate still needs a local partition-function comparison.
