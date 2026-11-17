/-
Copyright (c) 2026 Simon Coste. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Coste
-/
import Hyperu.Inputs
import Hyperu.SecondMoment
import Hyperu.Centering
import Hyperu.FourthMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Annulus geometry and discrepancy bound

Sector decomposition of `B(x,R) \ B(x,r)` into boundary boxes, dependence graph
from overlapping exterior disks, and the annulus `L²` bound `eq:ann`.
-/

noncomputable section

open MeasureTheory Real Set

namespace Hyperu

variable {P : Params} {S : System P} (C : ConfigSpace P S)

/-- Geometric data for a single annular sector box. -/
structure AnnulusSector (x : Plane) (R r L : ℝ) where
  box : BoundaryBox L
  ωi : Plane
  in_annulus : box.carrier ⊆ Metric.ball x R \ Metric.ball x r

/--
Partition of the annulus into `n ≍ R/L` sectors. Geometric construction is
axiomatized (chord bounds, angular spacing).
-/
axiom annulusPartition (x : Plane) (R r L : ℝ)
    (_hR : 10 * L ≤ R) (_hr : R - 2 * L ≤ r) (_hr' : r ≤ R - L) (_hL : 1 < L) :
    ∃ (n : ℕ) (sectors : Fin n → AnnulusSector x R r L),
      n = Nat.ceil (R / L) ∧
        ∀ ω, C.D (Metric.ball x R \ Metric.ball x r) ω =
          ∑ i : Fin n, C.D (sectors i).box.carrier ω

/-- Dependence graph: `|Jᵢ| ≤ C T/L`. -/
axiom annulusDependence (x : Plane) (R L : ℝ)
    (_hR : 10 * L ≤ R) (_hL : 1 < L) :
    ∃ (n K : ℕ) (_G : DependenceGraph n K),
      n = Nat.ceil (R / L) ∧ K ≤ Nat.ceil (modelConst P * TScale L / L)

/--
Annulus discrepancy bound `eq:ann`, uniform in `r ∈ [R−2L, R−L]`:
```
‖D(B(x,R)\B(x,r))‖₂ ≤ C { √(R T) + R L^{-1/3} (log L)^{2/3} + R p_T^{1/4} }.
```
-/
theorem annulusDiscrepancy (x : Plane) (R r L : ℝ)
    (_hR : 10 * L ≤ R) (_hr : R - 2 * L ≤ r) (_hr' : r ≤ R - L) (_hL : 2 < L)
    (_hbulk : True) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      l2Norm C (C.D (Metric.ball x R \ Metric.ball x r)) ≤
        C₀ * (Real.sqrt (R * TScale L) +
          R * L ^ (-(1 : ℝ) / 3) * (Real.log L) ^ ((2 : ℝ) / 3) +
          R * (pT P (TScale L)) ^ ((1 : ℝ) / 4)) := by
  refine ⟨modelConst P * 2, by have := modelConst_pos P; positivity, ?_⟩
  sorry

end Hyperu
