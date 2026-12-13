module

public import Hyperu.Minorant.Transcendental
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# One bound from the third block of the certificate.

The own-side factor `(1 + π η) / (exp(36 π η) - 1)` with `η = 1/5` is smaller than
`2.5 · 10⁻¹⁰`. A rational lower bound for `e` and for `π`, and eight terms of the
exponential series, are already enough.
-/

open Finset

namespace Hyperu.Minorant

/-- Eight Taylor terms of `exp` at `0.6188`. -/
noncomputable def ownSideSeries : ℝ :=
  let x : ℝ := 0.6188
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040

lemma ownSideSeries_le_exp : ownSideSeries ≤ Real.exp 0.6188 := by
  have hx : (0 : ℝ) ≤ 0.6188 := by norm_num
  have hsum : ownSideSeries = ∑ n ∈ range 8, Enclosure.expTerm 0.6188 n := by
    simp [ownSideSeries, Enclosure.expTerm, sum_range_succ, Nat.factorial]
  rw [hsum]
  exact Enclosure.sum_expTerm_le_exp hx 8

theorem ownSide_factor_small :
    (1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1) < (5 / 2) * (10 : ℝ)⁻¹ ^ 10 := by
  have hπl : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hπu : Real.pi < 3.1416 := Real.pi_lt_d4
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have harg : (22.6188 : ℝ) < 36 * Real.pi / 5 := by
    have : (22.6188 : ℝ) = 36 * 3.1415 / 5 := by norm_num
    linarith
  have hsplit : (22.6188 : ℝ) = 22 + 0.6188 := by norm_num
  have hexp22 : Real.exp (22 : ℝ) = Real.exp 1 ^ 22 := by
    have : (22 : ℝ) = (22 : ℕ) * (1 : ℝ) := by norm_num
    rw [this, Real.exp_nat_mul]
  have hbase : (2.7182818283 : ℝ) ^ 22 < Real.exp (22 : ℝ) := by
    rw [hexp22]
    exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hprod : (2.7182818283 : ℝ) ^ 22 * ownSideSeries < Real.exp 22.6188 := by
    rw [hsplit, Real.exp_add]
    exact mul_lt_mul hbase ownSideSeries_le_exp (by norm_num [ownSideSeries]) (by positivity)
  have hden : (2.7182818283 : ℝ) ^ 22 * ownSideSeries - 1 <
      Real.exp (36 * Real.pi / 5) - 1 := by
    have hexp_mono : Real.exp 22.6188 < Real.exp (36 * Real.pi / 5) :=
      (Real.exp_lt_exp).mpr harg
    linarith
  have hnum : 1 + Real.pi / 5 < 1 + (3.1416 : ℝ) / 5 := by linarith
  have hposden : 0 < Real.exp (36 * Real.pi / 5) - 1 := by
    have : (1 : ℝ) < Real.exp (36 * Real.pi / 5) := by
      have hone : Real.exp 0 < Real.exp (36 * Real.pi / 5) :=
        (Real.exp_lt_exp).mpr (by nlinarith [Real.pi_gt_three])
      simpa using hone
    linarith
  have hrat : (1 + (3.1416 : ℝ) / 5) / ((2.7182818283 : ℝ) ^ 22 * ownSideSeries - 1) <
      (5 / 2) * (10 : ℝ)⁻¹ ^ 10 := by
    norm_num [ownSideSeries]
  have hposlow : 0 < (2.7182818283 : ℝ) ^ 22 * ownSideSeries - 1 := by
    have : (1 : ℝ) < (2.7182818283 : ℝ) ^ 22 * ownSideSeries := by
      norm_num [ownSideSeries]
    linarith
  have hfrac₁ : (1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1) <
      (1 + (3.1416 : ℝ) / 5) / (Real.exp (36 * Real.pi / 5) - 1) :=
    div_lt_div_of_pos_right hnum hposden
  have hnumpos : 0 < 1 + (3.1416 : ℝ) / 5 := by norm_num
  have hfrac₂ : (1 + (3.1416 : ℝ) / 5) / (Real.exp (36 * Real.pi / 5) - 1) <
      (1 + (3.1416 : ℝ) / 5) / ((2.7182818283 : ℝ) ^ 22 * ownSideSeries - 1) :=
    div_lt_div_of_pos_left hnumpos hposlow hden
  exact (hfrac₁.trans hfrac₂).trans hrat

end Hyperu.Minorant
