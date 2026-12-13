module

public import Hyperu.Minorant.Ansatz
public import Hyperu.Minorant.SchwartzGauss
public import Hyperu.Minorant.SchwartzPair
public import Mathlib.Analysis.Distribution.TemperateGrowth

@[expose] public section

/-!
# Radial profiles on `Plane` via `s = minorantS x`.

Pullback along `minorantS`, Gaussian damping, and pointwise multiplication.
-/

open scoped FourierTransform
open Complex

namespace Hyperu.Minorant

lemma minorantS_temperate : minorantS.HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const triB).mul (Function.hasTemperateGrowth_norm_sq (H := Plane))

/-- Pull back a line Schwartz profile to the plane. -/
noncomputable def radialSchwartz : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap Plane ℂ :=
  SchwartzMap.compCLM ℂ minorantS_temperate ⟨1, 1 + triB⁻¹, fun x => by
    rw [pow_one, Real.norm_eq_abs, abs_of_nonneg (minorantS_nonneg x)]
    have h : triB⁻¹ * minorantS x = ‖x‖ ^ 2 := by
      unfold minorantS
      field_simp [triB_ne_zero]
    nlinarith [sq_nonneg (‖x‖ - 1), minorantS_nonneg x, inv_pos.mpr triB_pos]⟩

@[simp] lemma radialSchwartz_apply (p : SchwartzMap ℝ ℂ) (x : Plane) :
    radialSchwartz p x = p (minorantS x) := rfl

theorem radialSchwartz_radial (p : SchwartzMap ℝ ℂ) {x y : Plane} (h : ‖x‖ = ‖y‖) :
    radialSchwartz p x = radialSchwartz p y := by simp [minorantS, h]

theorem radialSchwartz_even (p : SchwartzMap ℝ ℂ) (x : Plane) :
    radialSchwartz p (-x) = radialSchwartz p x := radialSchwartz_radial p (norm_neg x)

lemma minorantS_eq_triB_sq (x : Plane) : minorantS x = triB * ‖x‖ ^ 2 := rfl

lemma minorantH_pos_rat : (0 : ℝ) < (minorantH : ℝ) := by
  change (0 : ℝ) < (17 / 50 : ℚ)
  norm_num

lemma minorantHH_pos_rat : (0 : ℝ) < (minorantHH : ℝ) := by
  change (0 : ℝ) < (27 / 50 : ℚ)
  norm_num

lemma radialDamp_c (h : ℝ) (hh : 0 < h) : 0 < Real.pi * h * triB :=
  mul_pos (mul_pos Real.pi_pos hh) triB_pos

/-- Radial damp `e^{-π h s}` as an even Schwartz function on the plane. -/
noncomputable def radialGaussDamp (h : ℝ) (hh : 0 < h) : SchwartzMap Plane ℂ :=
  gaussCSchwartz (h * triB) (mul_pos hh triB_pos)

lemma radialGaussDamp_apply (h : ℝ) (hh : 0 < h) (x : Plane) :
    radialGaussDamp h hh x =
      (Real.exp (-Real.pi * h * minorantS x) : ℂ) := by
  rw [radialGaussDamp, gaussCSchwartz_apply, gaussC_ofReal, gauss, minorantS_eq_triB_sq]
  ring

lemma radialGaussDamp_even (h : ℝ) (hh : 0 < h) (x : Plane) :
    radialGaussDamp h hh (-x) = radialGaussDamp h hh x := by
  rw [radialGaussDamp_apply, radialGaussDamp_apply]
  simp only [minorantS_eq_triB_sq, norm_neg]

lemma minorantSDamp_phase_temperate (h : ℝ) (hh : 0 < h) :
    (fun x : Plane => (Real.exp (-Real.pi * h * minorantS x) : ℂ)).HasTemperateGrowth := by
  have hfun : (fun x : Plane => (Real.exp (-Real.pi * h * minorantS x) : ℂ)) = ⇑(radialGaussDamp h hh) :=
    funext fun x => (radialGaussDamp_apply h hh x).symm
  rw [hfun]
  exact (radialGaussDamp h hh).hasTemperateGrowth

/-- Pointwise multiply by `e^{-π h s}` on the plane. -/
noncomputable def radialDampSMul (h : ℝ) (_hh : 0 < h) (f : SchwartzMap Plane ℂ) :
    SchwartzMap Plane ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x => (Real.exp (-Real.pi * h * minorantS x) : ℂ)) f

lemma radialDampSMul_apply (h : ℝ) (hh : 0 < h) (f : SchwartzMap Plane ℂ) (x : Plane) :
    radialDampSMul h hh f x =
      (Real.exp (-Real.pi * h * minorantS x) : ℂ) * f x := by
  rw [radialDampSMul, SchwartzMap.smulLeftCLM_apply_apply (minorantSDamp_phase_temperate h hh),
    smul_eq_mul]

noncomputable def radialHdampSchwartz : SchwartzMap Plane ℂ :=
  radialGaussDamp (minorantHH : ℝ) minorantHH_pos_rat

noncomputable def radialTailDampSchwartz : SchwartzMap Plane ℂ :=
  radialGaussDamp (minorantH : ℝ) minorantH_pos_rat

noncomputable def radiusPoint (s : ℝ) : Plane := ofCoords (Real.sqrt (s / triB)) 0

lemma minorantS_radiusPoint {s : ℝ} (hs : 0 ≤ s) : minorantS (radiusPoint s) = s := by
  unfold minorantS radiusPoint
  simp only [ofCoords_zero, ofCoords_one, norm_sq_ofCoords]
  by_cases h0 : s = 0
  · subst h0; simp
  · rw [Real.sq_sqrt (div_nonneg hs triB_pos.le)]
    field_simp [triB_ne_zero]
    ring

end Hyperu.Minorant