module

public import Hyperu.Minorant.Waves
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Jet envelope.

The logarithmic derivatives that make `ψ_{k,v,n}` increase on `[0, 5/6]`.
-/

namespace Hyperu.Minorant

lemma envelope_ratio_h :
    ((minorantH : ℝ) ^ 2 + 25 / 36) / (minorantB * minorantH) < Real.pi := by
  refine lt_trans ?_ Real.pi_gt_d2
  unfold minorantH minorantB
  norm_num

lemma envelope_ratio_H :
    ((minorantHH : ℝ) ^ 2 + 25 / 36) / (minorantB * minorantHH) < Real.pi := by
  refine lt_trans ?_ Real.pi_gt_d2
  unfold minorantHH minorantB
  norm_num

lemma envelope_logDeriv_h :
    ((minorantH : ℝ) ^ 2 + 25 / 36) / minorantB - Real.pi * minorantH < 0 := by
  have hratio := envelope_ratio_h
  have hB : 0 < (minorantB : ℝ) := by
    unfold minorantB
    norm_num
  have hpos : 0 < (minorantB : ℝ) * minorantH := by
    unfold minorantB minorantH
    norm_num
  rw [div_lt_iff₀ hpos] at hratio
  rw [sub_lt_zero, div_lt_iff₀ hB]
  linarith

lemma envelope_logDeriv_H :
    ((minorantHH : ℝ) ^ 2 + 25 / 36) / minorantB - Real.pi * minorantHH < 0 := by
  have hratio := envelope_ratio_H
  have hB : 0 < (minorantB : ℝ) := by
    unfold minorantB
    norm_num
  have hpos : 0 < (minorantB : ℝ) * minorantHH := by
    unfold minorantB minorantHH
    norm_num
  rw [div_lt_iff₀ hpos] at hratio
  rw [sub_lt_zero, div_lt_iff₀ hB]
  linarith

/-- Curvature bound `3 / (2 X) - π h < 0` at the smallest `X` on `[0, 5/6]`. -/
lemma curvature_logDeriv_h :
    3 * ((minorantH : ℝ) ^ 2 + 25 / 36) / (2 * minorantB) - Real.pi * minorantH < 0 := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hnum : 3 * ((minorantH : ℝ) ^ 2 + 25 / 36) / (2 * minorantB * minorantH) < 3.14 := by
    unfold minorantH minorantB
    norm_num
  have hpos : 0 < (minorantH : ℝ) := by
    unfold minorantH
    norm_num
  have hden : 0 < 2 * (minorantB : ℝ) := by
    unfold minorantB
    norm_num
  rw [div_lt_iff₀ (mul_pos hden hpos)] at hnum
  have hscale := mul_lt_mul_of_pos_right hpi (mul_pos hden hpos)
  rw [sub_lt_zero, div_lt_iff₀ hden]
  have hchain := hnum.trans hscale
  convert hchain using 1
  ring

end Hyperu.Minorant
