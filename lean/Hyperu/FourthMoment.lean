/-
Copyright (c) 2026 Simon Coste. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Coste
-/
import Hyperu.Inputs
import Hyperu.Covering
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fourth moments for a boundary box

Lemma fourth / `eq:fourth`: `‖D(B)‖₄ ≤ C L` for boundary boxes of size `L` in
the bulk. Uses the truncated Gauss-law identity (axiomatized) and the covering
lemma on a fixed-width strip around `∂B`.
-/

noncomputable section

open MeasureTheory Real Set

namespace Hyperu

variable {P : Params} {S : System P} (C : ConfigSpace P S)

/-! ## Truncated field / Gauss-law interface (axiomatized) -/

/-- Pointwise bound from the truncated divergence identity. -/
axiom truncatedGaussBound
    (f : Plane → ℝ) (Γvol : ℝ) (Ener : C.Ω → ℝ) (Xcount : C.Ω → ℝ) :
    ∀ ω, |C.Fl f ω| ≤
      modelConst P * Real.sqrt Γvol * Real.sqrt (Ener ω) + modelConst P * Xcount ω

/-- Smoothing error between `D(B)` and `Fl(1_B ∗ κ)`. -/
axiom smoothingErrorBound
    (B : Set Plane) (Γvol : ℝ) (f : Plane → ℝ) (WΓ : C.Ω → ℝ) :
    ∀ ω, |C.D B ω - C.Fl f ω| ≤ WΓ ω + Γvol

/-- A fixed-width neighborhood of `∂B` admits a micro-square cover of size `O(L)`. -/
axiom boundaryStripCover (L : ℝ) (hL : 0 < L) (B : BoundaryBox L) :
    ∃ (Γ : Set Plane) (m : ℕ) (_cover : MicroCover C Γ m),
      m ≤ Nat.ceil (modelConst P * L) ∧ 0 < m

/--
Lemma fourth: for every bulk boundary box of size `L`, `‖D(B)‖₄ ≤ C L`.
-/
theorem fourthMoment_boundaryBox (L : ℝ) (_hL : 1 < L)
    (_B : BoundaryBox L) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ l4Norm C (C.D _B.carrier) ≤ C₀ * L := by
  refine ⟨modelConst P * 3, by have := modelConst_pos P; positivity, ?_⟩
  sorry

/-- Cruder second-moment bound used by the annulus argument. -/
theorem secondMoment_boundaryBox (L : ℝ) (hL : 1 < L)
    (B : BoundaryBox L) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ l2Norm C (C.D B.carrier) ≤ C₀ * L := by
  obtain ⟨C₀, hC₀, _h4⟩ := fourthMoment_boundaryBox C L hL B
  refine ⟨C₀, hC₀, ?_⟩
  sorry

end Hyperu
