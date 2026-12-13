module

public import Hyperu.Minorant.Lattice
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section

/-!
# Fourier transform of the planar Gaussian

Mathlib's `fourier_gaussian_innerProductSpace` is rescaled to the normalization
`k_α(x) = exp(-π α ‖x‖²)` used in Appendix C. The Fourier transform is mathlib's
`𝓕`, i.e. `∫ exp(-2π i ⟨x, ξ⟩) f(x) dx`.
-/

open Complex FourierTransform RealInnerProductSpace
open scoped FourierTransform

namespace Hyperu.Minorant

/-- Complex Gaussian `x ↦ exp(-π α ‖x‖²)`, for `Re α > 0`. -/
noncomputable def gaussC (α : ℂ) (x : Plane) : ℂ :=
  cexp (-(Real.pi : ℂ) * α * ‖x‖ ^ 2)

/-- Real Gaussian `k_α`. -/
noncomputable def gauss (α : ℝ) (x : Plane) : ℝ :=
  Real.exp (-Real.pi * α * ‖x‖ ^ 2)

lemma gaussC_ofReal (α : ℝ) (x : Plane) : gaussC (α : ℂ) x = (gauss α x : ℂ) := by
  simp [gaussC, gauss, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow]

lemma gauss_even (α : ℝ) (x : Plane) : gauss α (-x) = gauss α x := by
  simp [gauss, norm_neg]

lemma gaussC_even (α : ℂ) (x : Plane) : gaussC α (-x) = gaussC α x := by
  simp [gaussC, norm_neg]

lemma gauss_radial (α : ℝ) {x y : Plane} (h : ‖x‖ = ‖y‖) : gauss α x = gauss α y := by
  simp [gauss, h]

lemma gaussC_ne_zero (α : ℂ) (x : Plane) : gaussC α x ≠ 0 := Complex.exp_ne_zero _

/-- `ˆk_α = α⁻¹ k_{α⁻¹}` for `Re α > 0`. -/
theorem fourier_gaussC {α : ℂ} (hα : 0 < α.re) (w : Plane) :
    𝓕 (gaussC α) w = α⁻¹ * gaussC α⁻¹ w := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    simp at hα
  have hb : 0 < ((Real.pi : ℂ) * α).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [Real.pi_pos, hα]
  have hft := fourier_gaussian_innerProductSpace (V := Plane) (b := (Real.pi : ℂ) * α) hb w
  have hfun : (fun v : Plane => cexp (-((Real.pi : ℂ) * α) * ‖v‖ ^ 2)) = gaussC α := by
    ext v
    simp [gaussC, mul_assoc]
  rw [hfun] at hft
  rw [hft]
  have hrank : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace
  rw [hrank]
  have hhalf : ((2 : ℕ) / 2 : ℂ) = 1 := by norm_num
  rw [hhalf, cpow_one]
  have hdiv : (Real.pi : ℂ) / ((Real.pi : ℂ) * α) = α⁻¹ := by
    field_simp [Real.pi_ne_zero, hα0]
  rw [hdiv]
  congr 1
  apply congrArg cexp
  field_simp [Real.pi_ne_zero, hα0]

/-- Real form: `𝓕 (k_α) = α⁻¹ k_{α⁻¹}` as complex-valued functions. -/
theorem fourier_gauss {α : ℝ} (hα : 0 < α) (w : Plane) :
    𝓕 (fun x : Plane => (gauss α x : ℂ)) w = (α⁻¹ : ℂ) * (gauss α⁻¹ w : ℂ) := by
  have hαc : 0 < (α : ℂ).re := by exact_mod_cast hα
  have hfun : (fun x : Plane => (gauss α x : ℂ)) = gaussC (α : ℂ) := by
    ext x
    exact (gaussC_ofReal α x).symm
  rw [hfun, fourier_gaussC hαc, ← Complex.ofReal_inv, gaussC_ofReal]

/-- The Gaussian is radial, even, and positive. -/
lemma gauss_pos {α : ℝ} (x : Plane) : 0 < gauss α x := by
  unfold gauss
  positivity

end Hyperu.Minorant
