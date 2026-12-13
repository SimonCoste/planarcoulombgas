module

public import Hyperu.Minorant.SpectralInput
public import Hyperu.Minorant.RadialSchwartz
public import Hyperu.Minorant.Profiles

@[expose] public section

/-! # The real radial Fourier pair and its weighted profiles -/

open scoped FourierTransform

namespace Hyperu.Minorant

abbrev CoefficientPair := NodeList × NodeList

noncomputable def U1 (p : CoefficientPair) := nodeInput p.1 minorantC1
noncomputable def U2 (p : CoefficientPair) := nodeInput p.2 minorantC2
noncomputable def F1 (p : CoefficientPair) := U1 p + 𝓕 (U2 p)
noncomputable def F2 (p : CoefficientPair) := U2 p + 𝓕 (U1 p)

theorem fourier_F1_F2 (p : CoefficientPair) : 𝓕 (F1 p) = F2 p ∧ 𝓕 (F2 p) = F1 p :=
  ⟨foldedInput_fourier _ _ _ _, foldedInput_fourier _ _ _ _⟩

theorem F1_radial (p : CoefficientPair) (x y : Plane) (h : ‖x‖ = ‖y‖) : F1 p x = F1 p y :=
  foldedInput_radial _ _ _ _ x y h

theorem F2_radial (p : CoefficientPair) (x y : Plane) (h : ‖x‖ = ‖y‖) : F2 p x = F2 p y :=
  foldedInput_radial _ _ _ _ x y h

theorem F1_real (p : CoefficientPair) (x : Plane) : (F1 p x).im = 0 := foldedInput_real _ _ _ _ x
theorem F2_real (p : CoefficientPair) (x : Plane) : (F2 p x).im = 0 := foldedInput_real _ _ _ _ x

noncomputable def J1 (p : CoefficientPair) (s : ℝ) : ℝ :=
  minorantJWeight s * (F1 p (radiusPoint s)).re

noncomputable def J2 (p : CoefficientPair) (s : ℝ) : ℝ :=
  minorantJWeight s * (F2 p (radiusPoint s)).re

private lemma radius_norm (x : Plane) : ‖radiusPoint (minorantS x)‖ = ‖x‖ := by
  have h := minorantS_radiusPoint (minorantS_nonneg x)
  change triB * ‖radiusPoint (minorantS x)‖ ^ 2 = triB * ‖x‖ ^ 2 at h
  have h' := mul_left_cancel₀ triB_ne_zero h
  nlinarith [norm_nonneg x, norm_nonneg (radiusPoint (minorantS x))]

lemma J1_at (p : CoefficientPair) (x : Plane) :
    J1 p (minorantS x) = minorantJWeight (minorantS x) * (F1 p x).re := by
  rw [J1, F1_radial p _ x (radius_norm x)]

lemma J2_at (p : CoefficientPair) (x : Plane) :
    J2 p (minorantS x) = minorantJWeight (minorantS x) * (F2 p x).re := by
  rw [J2, F2_radial p _ x (radius_norm x)]

/-- All four interpolation equations, at every positive node. -/
structure MatchesJets (p : CoefficientPair) (z : ℝ) : Prop where
  value₁ : ∀ n ∈ shellN, J1 p n = minorantGz z n
  slope₁ : ∀ n ∈ shellN, deriv (J1 p) n = deriv (minorantGz z) n
  value₂ : ∀ n ∈ shellN, J2 p n = 0
  slope₂ : ∀ n ∈ shellN, deriv (J2 p) n = 0

end Hyperu.Minorant
