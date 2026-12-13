module

public import Hyperu.Minorant.Spectral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Tail densities.

The elementary integral identities behind the absolutely continuous columns.
-/

open Complex intervalIntegral MeasureTheory

namespace Hyperu.Minorant

lemma hasDerivAt_expLine (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => cexp (c * s)) (cexp (c * t) * c) t := by
  simpa [mul_one] using ((ofRealCLM.hasDerivAt (x := t)).const_mul c).cexp

/-- `(exp(i π a u) - 1) / u = i π ∫_0^a exp(i π t u) dt` for `u ≠ 0`. -/
lemma exp_integral (a u : ℝ) (hu : u ≠ 0) :
    (cexp (I * Real.pi * a * u) - 1) / u =
      I * Real.pi * ∫ t in (0 : ℝ)..a, cexp (I * Real.pi * t * u) := by
  set c : ℂ := I * Real.pi * u
  have hc : c ≠ 0 := by
    intro h
    apply hu
    have : (u : ℂ) = 0 := by
      have hI : (I : ℂ) ≠ 0 := I_ne_zero
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      apply mul_left_cancel₀ hI
      apply mul_left_cancel₀ hπ
      simpa [c, mul_assoc] using h
    exact_mod_cast this
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun s : ℝ => cexp (c * s) * c⁻¹) (cexp (c * t)) t := by
    intro t _
    have h := (hasDerivAt_expLine c t).mul_const c⁻¹
    simpa [mul_assoc, mul_inv_cancel₀ hc] using h
  have hint : IntervalIntegrable (fun t : ℝ => cexp (c * t)) volume 0 a :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable
      0 a
  have hfun : (fun t : ℝ => cexp (I * Real.pi * t * u)) = fun t : ℝ => cexp (c * t) := by
    funext t
    congr 1
    simp [c, mul_assoc, mul_left_comm, mul_comm]
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hfun, hft]
  have hzero : c * (0 : ℝ) = 0 := by simp
  rw [hzero, Complex.exp_zero]
  have hcdef : c = I * Real.pi * u := rfl
  rw [hcdef]
  have hexp : cexp ((I * Real.pi * u) * a) = cexp (I * Real.pi * a * u) := by
    congr 1
    ring
  rw [hexp]
  field_simp

/-- `(exp(i π a u) - 1 - i π a u) / u² = -π² ∫_0^a (a - t) exp(i π t u) dt`. -/
lemma exp_integral_sq (a u : ℝ) (hu : u ≠ 0) :
    (cexp (I * Real.pi * a * u) - 1 - I * Real.pi * a * u) / u ^ 2 =
      -Real.pi ^ 2 * ∫ t in (0 : ℝ)..a, (a - t) * cexp (I * Real.pi * t * u) := by
  set c : ℂ := I * Real.pi * u
  have hc : c ≠ 0 := by
    intro h
    apply hu
    have : (u : ℂ) = 0 := by
      have hI : (I : ℂ) ≠ 0 := I_ne_zero
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      apply mul_left_cancel₀ hI
      apply mul_left_cancel₀ hπ
      simpa [c, mul_assoc] using h
    exact_mod_cast this
  let lin : ℝ → ℂ := fun s => (a : ℂ) / c + c⁻¹ ^ 2 - (s : ℂ) / c
  let F : ℝ → ℂ := fun t => cexp (c * t) * lin t
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt F ((a - t) * cexp (c * t)) t := by
    intro t _
    have hexp := hasDerivAt_expLine c t
    have hlin : HasDerivAt lin (-c⁻¹) t := by
      have h := (ofRealCLM.hasDerivAt (x := t)).const_mul (-c⁻¹)
      convert h.const_add ((a : ℂ) / c + c⁻¹ ^ 2) using 1
      · funext s
        simp [lin, sub_eq_add_neg, div_eq_mul_inv, mul_comm]
      · simp [ofRealCLM_apply, ofReal_one, mul_one]
    have hder : (cexp (c * t) * c) * lin t + cexp (c * t) * (-c⁻¹) =
        (a - t) * cexp (c * t) := by
      simp [lin, div_eq_mul_inv, sub_eq_add_neg]
      field_simp
      ring
    exact (hexp.mul hlin).congr_deriv hder
  have hint : IntervalIntegrable (fun t : ℝ => (a - t) * cexp (c * t)) volume 0 a := by
    apply Continuous.intervalIntegrable
    exact (continuous_const.sub Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hfun : (fun t : ℝ => (a - t) * cexp (I * Real.pi * t * u)) =
      fun t : ℝ => (a - t) * cexp (c * t) := by
    funext t
    congr 1
    simp [c, mul_left_comm, mul_comm]
  rw [hfun, hft]
  simp [F, lin, show c = I * Real.pi * u from rfl, sub_eq_add_neg, div_eq_mul_inv]
  field_simp
  ring_nf
  rw [I_sq]
  ring

end Hyperu.Minorant
