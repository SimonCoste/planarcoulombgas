module

public import Hyperu.Minorant.SchwartzGauss
public import Hyperu.Minorant.Waves
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TemperateGrowth

@[expose] public section

/-!
# Schwartz waves and the pairing `𝓕 F₁ = F₂`.

`Φ_{k,t}` is the complex Gaussian of parameter `b(k - i t)`. It lies in the
Schwartz class. For even Schwartz inputs the folded pair
`F₁ = U₁ + 𝓕 U₂`, `F₂ = U₂ + 𝓕 U₁` satisfies `𝓕 F₁ = F₂`.
-/

open Complex FourierTransform RealInnerProductSpace
open scoped FourierTransform

namespace Hyperu.Minorant

lemma phase_temperate (c : ℝ) :
    ((fun r : ℝ => cexp (r * I)) ∘ fun x : Plane => c * ‖x‖ ^ 2).HasTemperateGrowth := by
  refine Complex.hasTemperateGrowth_exp_mul_I.comp ?_
  have hconst : (fun _ : Plane => c).HasTemperateGrowth :=
    Function.HasTemperateGrowth.const c
  convert hconst.smul (Function.hasTemperateGrowth_norm_sq (H := Plane)) using 2

/-- `Φ_{k,t}(x) = exp(-π b (k - i t) ‖x‖²)`, as a Schwartz function. -/
noncomputable def waveSchwartz (k t : ℝ) (hk : 0 < k) : SchwartzMap Plane ℂ :=
  SchwartzMap.smulLeftCLM ℂ
    ((fun r : ℝ => cexp (r * I)) ∘ fun x : Plane => (Real.pi * triB * t) * ‖x‖ ^ 2)
    (gaussCSchwartz (triB * k) (mul_pos triB_pos hk))

lemma waveSchwartz_apply (k t : ℝ) (hk : 0 < k) (x : Plane) :
    waveSchwartz k t hk x = gaussC (waveParam k t) x := by
  rw [waveSchwartz, SchwartzMap.smulLeftCLM_apply_apply (phase_temperate (Real.pi * triB * t)),
    gaussCSchwartz_apply, smul_eq_mul, Function.comp_apply]
  rw [gaussC, gaussC, waveParam, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma waveSchwartz_even (k t : ℝ) (hk : 0 < k) (x : Plane) :
    waveSchwartz k t hk (-x) = waveSchwartz k t hk x := by
  rw [waveSchwartz_apply, waveSchwartz_apply, gaussC_even]

/-- The Fourier transform of an even Schwartz function is even. -/
lemma fourier_even (f : SchwartzMap Plane ℂ) (hf : ∀ x, f (-x) = f x) (x : Plane) :
    (𝓕 f) (-x) = (𝓕 f) x := by
  rw [SchwartzMap.fourier_coe]
  have hcomp := Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) (⇑f) x
  have hcircle : (⇑f ∘ LinearIsometryEquiv.neg ℝ) = ⇑f := by
    ext y
    simpa using hf y
  rw [hcircle] at hcomp
  exact hcomp.symm

/-- Fourier inversion on even Schwartz functions: `𝓕 (𝓕 f) = f`. -/
lemma fourier_involution (f : SchwartzMap Plane ℂ) (hf : ∀ x, f (-x) = f x) :
    𝓕 (𝓕 f) = f := by
  ext x
  conv_rhs => rw [← FourierPair.fourierInv_fourier_eq (F := SchwartzMap Plane ℂ) (f := f)]
  conv_rhs => rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe]
  exact (fourier_even (𝓕 f) (fun y => fourier_even f hf y) x).symm

/-- `F₁ = U₁ + 𝓕 U₂` and `F₂ = U₂ + 𝓕 U₁` satisfy `𝓕 F₁ = F₂` and `𝓕 F₂ = F₁`. -/
theorem minorant_fourier_pair (U V : SchwartzMap Plane ℂ)
    (hU : ∀ x, U (-x) = U x) (hV : ∀ x, V (-x) = V x) :
    𝓕 (U + 𝓕 V) = V + 𝓕 U ∧ 𝓕 (V + 𝓕 U) = U + 𝓕 V := by
  constructor
  · rw [FourierAdd.fourier_add (f := U) (g := 𝓕 V), fourier_involution V hV]
    abel
  · rw [FourierAdd.fourier_add (f := V) (g := 𝓕 U), fourier_involution U hU]
    abel

end Hyperu.Minorant
