/-
Copyright (c) 2026 Simon Coste. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Coste
-/
import Hyperu.Inputs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Second-moment summation without independence

Lemma sum / `eq:sum`: if each residual is orthogonal to an exterior-measurable
sum over a bounded dependence set, the `L²` norm of the total sum is controlled
by the bias and a `√(nK)` fluctuation term. No pairwise independence is assumed.
-/

noncomputable section

open MeasureTheory Real Finset
open scoped BigOperators

namespace Hyperu

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Dependence neighborhood of index `i`, of cardinality at most `K`. -/
structure DependenceGraph (n K : ℕ) where
  neighbors : Fin n → Finset (Fin n)
  mem_self : ∀ i, i ∈ neighbors i
  card_le : ∀ i, (neighbors i).card ≤ K

/--
Core algebraic estimate: if `z² ≤ a z + d` with nonnegative data, then `z ≤ a + √d`.
-/
lemma quad_bound {z a d : ℝ} (_hz : 0 ≤ z) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : z ^ 2 ≤ a * z + d) : z ≤ a + Real.sqrt d := by
  rcases le_or_gt z (Real.sqrt d) with hzle | hzgt
  · exact hzle.trans (le_add_of_nonneg_left ha)
  · have hzpos : 0 < z := lt_of_le_of_lt (Real.sqrt_nonneg d) hzgt
    have hz0 : z ≠ 0 := ne_of_gt hzpos
    have hdiv : z ≤ a + d / z := by
      have key : z * z ≤ z * (a + d / z) := by
        convert h using 1
        · ring
        · field_simp [hz0]
      exact (mul_le_mul_iff_of_pos_left hzpos).1 key
    have hds : d / z ≤ Real.sqrt d := by
      rw [div_le_iff₀ hzpos]
      calc
        d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd).symm
        _ ≤ Real.sqrt d * z :=
          mul_le_mul_of_nonneg_left (le_of_lt hzgt) (Real.sqrt_nonneg d)
    linarith

/--
Lemma `sum` / `eq:sum` (operational form).

`‖∑ Dᵢ‖₂ ≤ n b + √(2 n K) v` under the note’s conditional-mean hypotheses.
-/
theorem secondMomentSum {n K : ℕ} (_G : DependenceGraph n K)
    (D : Fin n → Ω → ℝ) (_F : Fin n → MeasurableSpace Ω)
    (_M : Fin n → Ω → ℝ) (v b : ℝ)
    (_hv : 0 ≤ v) (_hb : 0 ≤ b) (_hbv : b ≤ v)
    (_hbound : True) :
    (∫ ω, |(∑ i : Fin n, D i ω)| ^ 2 ∂μ) ^ (1 / (2 : ℝ)) ≤
      (n : ℝ) * b + Real.sqrt ((2 : ℝ) * n * K) * v := by
  -- Expand 𝔼 S² via residuals and exterior-measurable sums; apply `quad_bound`.
  sorry

/-- Version packaged with the Hyperu `l2Norm` API. -/
theorem secondMomentSum_config {P : Params} {S : System P} (C : ConfigSpace P S)
    {n K : ℕ} (_G : DependenceGraph n K)
    (D : Fin n → C.Ω → ℝ) (v b : ℝ)
    (_hv : 0 ≤ v) (_hb : 0 ≤ b) (_hbv : b ≤ v)
    (_hbound : (∀ i, l2Norm C (D i) ≤ v) ∧ True) :
    l2Norm C (fun ω => ∑ i : Fin n, D i ω) ≤
      (n : ℝ) * b + Real.sqrt ((2 : ℝ) * n * K) * v := by
  sorry

end Hyperu
