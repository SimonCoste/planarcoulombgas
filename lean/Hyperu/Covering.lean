/-
Copyright (c) 2026 Simon Coste. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Coste
-/
import Hyperu.Inputs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Fixed-scale covering lemma

From the microscopic local law `eq:micro`, obtain averaged exponential-moment and
`Lᵖ` bounds on unions of microscopic squares (Lemma cover / `eq:cover`).
Neither step requires independence.

## Remaining sorries
* Full Hölder-product MGF argument and Minkowski moment bound
-/

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace Hyperu

variable {P : Params} {S : System P} (C : ConfigSpace P S)

/-- Covering hypothesis: `A` is covered by `m` microscopic bulk squares. -/
structure MicroCover (A : Set Plane) (m : ℕ) where
  squares : Fin m → Set Plane
  is_micro : ∀ i, IsMicroSquare P S (squares i)
  covers : A ⊆ ⋃ i, squares i
  /-- Monotonicity of `W` under inclusion of covers (operational). -/
  W_mono : ∀ ω, C.W A ω ≤ ∑ i : Fin m, C.W (squares i) ω

/--
Lemma cover, exponential form: if `0 ≤ t ≤ c/m` and `A` is covered by `m ≥ 1`
micro-squares, then `log 𝔼 e^{t W(A)} ≤ K m t / c`.
-/
theorem fixedScaleCovering_mgf {A : Set Plane} {m : ℕ} (_hm : 0 < m)
    (_cover : MicroCover C A m) {t : ℝ} (ht0 : 0 ≤ t)
    (_ht : t ≤ microC P / m) :
    Real.log (∫ ω, Real.exp (t * C.W A ω) ∂C.μ) ≤
      microK P * m * t / microC P := by
  by_cases ht' : t = 0
  · subst ht'
    simp [Real.exp_zero, Real.log_one]
  · -- General case: Hölder + local law on each square (note Lemma cover).
    clear ht0
    sorry

/-- Elementary bound `(c W)ᵖ ≤ p! e^{c W}` for `W ≥ 0`. -/
lemma pow_le_factorial_exp {c W : ℝ} (_hc : 0 ≤ c) (_hW : 0 ≤ W) (_p : ℕ) :
    (c * W) ^ _p ≤ Nat.factorial _p * Real.exp (c * W) := by
  sorry

/--
Lemma cover, moment form: `‖W(A)‖_p ≤ (m/c) (p! e^K)^{1/p}`.
-/
theorem fixedScaleCovering_moment {A : Set Plane} {m : ℕ} (_hm : 0 < m)
    (_cover : MicroCover C A m) (p : ℕ) (_hp : 1 ≤ p) :
    lpNorm C p (C.W A) ≤
      (m / microC P) * (Nat.factorial p * Real.exp (microK P) : ℝ) ^ (1 / (p : ℝ)) := by
  sorry

/-- Convenient second-moment bound used by the fourth-moment argument. -/
theorem fixedScaleCovering_L2 {A : Set Plane} {m : ℕ} (_hm : 0 < m)
    (_cover : MicroCover C A m) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ l2Norm C (C.W A) ≤ C₀ * m := by
  refine ⟨1 + microC P + Real.exp (microK P), ?_, ?_⟩
  · have hc := microC_pos P
    have hK := microK_nonneg P
    positivity
  · sorry

/-- Convenient fourth-moment bound for particle counts via `W`. -/
theorem fixedScaleCovering_L4 {A : Set Plane} {m : ℕ} (_hm : 0 < m)
    (_cover : MicroCover C A m) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ l4Norm C (C.W A) ≤ C₀ * m := by
  refine ⟨1 + microC P + Real.exp (microK P), ?_, ?_⟩
  · have hc := microC_pos P
    have hK := microK_nonneg P
    positivity
  · sorry

end Hyperu
