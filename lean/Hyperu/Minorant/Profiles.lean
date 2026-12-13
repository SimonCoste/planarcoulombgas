module

public import Hyperu.Minorant.Ansatz
public import Hyperu.Minorant.QIdentity
public import Hyperu.Minorant.CertQNodes
public import Hyperu.Minorant.Signs
public import Hyperu.Minorant.SchwartzGauss
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Radial profiles `z`, `G_z`, and the Gaussian comparison.

Paper Appendix C, equations `appB-Gz` and the identity
`e^{-π h s} G_z(s) / (Q_1 z e^{1/z}) = k_α(x)` for `s = b ‖x‖²` and
`z = 1 / (π (α/b - h))`.
-/

open Complex

namespace Hyperu.Minorant

/-- `z = 1 / (π (α/b - h))` for `α ≥ 1`. -/
noncomputable def minorantZ (α : ℝ) (hα : 1 ≤ α) : ℝ :=
  1 / (Real.pi * (α / triB - (minorantH : ℝ)))

/-- `G_z(s) = Q_1 z exp((1 - s) / z)`. -/
noncomputable def minorantGz (z s : ℝ) : ℝ :=
  minorantQN 1 * z * Real.exp ((1 - s) / z)

/-- `J_i(s) = e^{π h s} F_i(s)`; this is the exponential weight on radial jets. -/
noncomputable def minorantJWeight (s : ℝ) : ℝ :=
  Real.exp (Real.pi * (minorantH : ℝ) * s)

lemma minorantH_pos : 0 < (minorantH : ℝ) := by
  unfold minorantH
  norm_num

lemma minorantQN_one_pos : 0 < minorantQN 1 :=
  lt_trans (by norm_num : (0 : ℝ) < 157 / 1000) minorantQN_one_range.1

lemma minorantH_lt_one : (minorantH : ℝ) < 1 := by
  unfold minorantH
  norm_num

lemma triB_lt_one : triB < 1 := by
  unfold triB
  have h3 : (0 : ℝ) < 3 := by norm_num
  nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (le_of_lt h3), Real.sqrt_pos.mpr h3]

lemma triB_inv_gt_one : (1 : ℝ) < triB⁻¹ := by
  simpa [and_iff_left triB_pos.ne'] using (one_lt_inv_iff₀ (a := triB)).2 ⟨triB_pos, triB_lt_one⟩

lemma minorantH_lt_inv_triB : (minorantH : ℝ) < triB⁻¹ :=
  minorantH_lt_one.trans triB_inv_gt_one

lemma alpha_over_triB_gt_h {α : ℝ} (hα : 1 ≤ α) : (minorantH : ℝ) < α / triB := by
  refine lt_of_lt_of_le minorantH_lt_inv_triB ?_
  calc
    triB⁻¹ = (1 : ℝ) / triB := by field_simp
    _ ≤ α / triB := (div_le_div_iff₀ triB_pos triB_pos).2 (mul_le_mul_of_nonneg_right hα triB_pos.le)

lemma minorantZ_pos {α : ℝ} (hα : 1 ≤ α) : 0 < minorantZ α hα := by
  unfold minorantZ
  refine div_pos one_pos ?_
  exact mul_pos Real.pi_pos (sub_pos.mpr (alpha_over_triB_gt_h hα))

lemma minorantGz_pos {z s : ℝ} (hz : 0 < z) : 0 < minorantGz z s := by
  unfold minorantGz
  positivity [minorantQN_one_pos, hz]

lemma minorantGz_mono {z s₁ s₂ : ℝ} (hz : 0 < z) (hs : s₁ ≤ s₂) :
    minorantGz z s₂ ≤ minorantGz z s₁ := by
  unfold minorantGz
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg minorantQN_one_pos.le hz.le)
  exact (Real.exp_le_exp).mpr ((div_le_div_iff_of_pos_right hz).mpr (by linarith))

lemma minorant_invZ_eq {α : ℝ} (hα : 1 ≤ α) :
    (minorantZ α hα)⁻¹ = Real.pi * (α / triB - (minorantH : ℝ)) := by
  unfold minorantZ
  field_simp [minorantZ_pos hα]

/-- Gaussian comparison: `e^{-π h s} G_z(s) / (Q_1 z e^{1/z}) = exp(-π α ‖x‖²)` at `s = b ‖x‖²`. -/
theorem minorantGz_is_gauss {α : ℝ} (hα : 1 ≤ α) (x : Plane) :
    Real.exp (-(Real.pi * (minorantH : ℝ)) * minorantS x) * minorantGz (minorantZ α hα) (minorantS x) /
      (minorantQN 1 * minorantZ α hα * Real.exp (1 / minorantZ α hα)) =
      gauss α x := by
  set z := minorantZ α hα
  set s := minorantS x
  have hzpos : 0 < z := minorantZ_pos hα
  have hQne : minorantQN 1 ≠ 0 := minorantQN_one_pos.ne'
  have hzne : z ≠ 0 := hzpos.ne'
  have hzinv : z⁻¹ = Real.pi * (α / triB - (minorantH : ℝ)) := by
    simpa [z] using minorant_invZ_eq hα
  have hfrac : (1 - s) / z - 1 / z = -s / z := by
    field_simp [hzne]
    ring
  have hsum : Real.pi * (minorantH : ℝ) + z⁻¹ = Real.pi * α / triB := by
    rw [hzinv]
    field_simp [triB_ne_zero]
    ring
  have hexp :
      -(Real.pi * (minorantH : ℝ)) * s + ((1 - s) / z - 1 / z) = -(Real.pi * α) * ‖x‖ ^ 2 := by
    rw [hfrac, show s = triB * ‖x‖ ^ 2 from rfl, div_eq_mul_inv]
    have hLHS : -(Real.pi * (minorantH : ℝ)) * (triB * ‖x‖ ^ 2) + -(triB * ‖x‖ ^ 2) * z⁻¹ =
        -(triB * ‖x‖ ^ 2) * (Real.pi * (minorantH : ℝ) + z⁻¹) := by ring
    rw [hLHS, hsum]
    field_simp [triB_ne_zero]
  have hfac :
      Real.exp (-(Real.pi * (minorantH : ℝ)) * s) *
          (minorantQN 1 * z * Real.exp ((1 - s) / z)) /
            (minorantQN 1 * z * Real.exp (1 / z)) =
        Real.exp (-(Real.pi * (minorantH : ℝ)) * s + ((1 - s) / z - 1 / z)) := by
    have hzQ : minorantQN 1 * z ≠ 0 := mul_ne_zero hQne hzne
    have hquot :
        Real.exp ((1 - s) / z) / Real.exp (1 / z) = Real.exp ((1 - s) / z - 1 / z) := by
      rw [← Real.exp_sub]
    calc
      Real.exp (-(Real.pi * (minorantH : ℝ)) * s) *
          (minorantQN 1 * z * Real.exp ((1 - s) / z)) /
            (minorantQN 1 * z * Real.exp (1 / z)) =
        Real.exp (-(Real.pi * (minorantH : ℝ)) * s) *
            (Real.exp ((1 - s) / z) / Real.exp (1 / z)) := by
          field_simp [hzQ, Real.exp_ne_zero]
      _ = Real.exp (-(Real.pi * (minorantH : ℝ)) * s) * Real.exp ((1 - s) / z - 1 / z) := by
          rw [hquot]
      _ = Real.exp (-(Real.pi * (minorantH : ℝ)) * s + ((1 - s) / z - 1 / z)) := by
          rw [← Real.exp_add]
  calc
    Real.exp (-(Real.pi * (minorantH : ℝ)) * minorantS x) * minorantGz (minorantZ α hα) (minorantS x) /
        (minorantQN 1 * minorantZ α hα * Real.exp (1 / minorantZ α hα))
        = Real.exp (-(Real.pi * (minorantH : ℝ)) * s) * (minorantQN 1 * z * Real.exp ((1 - s) / z)) /
            (minorantQN 1 * z * Real.exp (1 / z)) := by
          simp [s, z, minorantGz, minorantZ, minorantS]
    _ = Real.exp (-(Real.pi * (minorantH : ℝ)) * s + ((1 - s) / z - 1 / z)) := hfac
    _ = Real.exp (-(Real.pi * α) * ‖x‖ ^ 2) := congrArg Real.exp hexp
    _ = gauss α x := by simp [gauss, minorantS]

end Hyperu.Minorant