module

public import Hyperu.Minorant.ExactPair

@[expose] public section

/-! # Normalization, lattice contact, and reciprocal temperature

The only input used here is the scalar comparison and the node values of the
*same* Fourier pair. In particular there is no clipping of either function. -/

open scoped FourierTransform

namespace Hyperu.Minorant.Assembly

lemma primal_shell_index {x : Plane} (hx : x ∈ A2) (hx0 : x ≠ 0) :
    ∃ n ∈ shellN, minorantS x = n := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hx
  refine ⟨_, nonzero_shell_mem_N hx0, ?_⟩
  rw [minorantS, shell_radius, ← Int.cast_natCast, Int.toNat_of_nonneg (quadForm_nonneg a b)]

lemma dual_shell_index {x : Plane} (hx : x ∈ A2dual) (hx0 : x ≠ 0) :
    ∃ n ∈ shellN, minorantS x = n := by
  obtain ⟨a, ha, hnorm⟩ := exists_primal_same_norm hx
  have ha0 : a ≠ 0 := by
    intro he
    exact hx0 (norm_eq_zero.mp (by simpa [he] using hnorm.symm))
  simpa only [minorantS, hnorm] using primal_shell_index ha ha0

noncomputable def normalizer (z : ℝ) : ℝ := minorantQN 1 * z * Real.exp (1 / z)

lemma normalizer_pos {z : ℝ} (hz : 0 < z) : 0 < normalizer z :=
  mul_pos (mul_pos minorantQN_one_pos hz) (Real.exp_pos _)

theorem undo_weight (s t D : ℝ) :
    D⁻¹ * t = Real.exp (-(Real.pi * (minorantH : ℝ)) * s) * (minorantJWeight s * t) / D := by
  rw [minorantJWeight, neg_mul, Real.exp_neg]
  field_simp [Real.exp_ne_zero]

/-- Normalize one interpolating pair with global sign comparisons. -/
noncomputable def minorantOfLarge {α : ℝ} (hα : 1 ≤ α) (p : CoefficientPair)
    (hj : MatchesJets p (minorantZ α hα))
    (hs₁ : ∀ s ∈ Set.Ici 0, J1 p s ≤ minorantGz (minorantZ α hα) s)
    (hs₂ : ∀ s ∈ Set.Ici 0, 0 ≤ J2 p s) : MinorantAt α := by
  let z := minorantZ α hα
  let D := normalizer z
  let d : ℂ := ((D⁻¹ : ℝ) : ℂ)
  let f := d • F1 p
  have hD : 0 < D := normalizer_pos (minorantZ_pos hα)
  have hpair : 𝓕 f = d • F2 p := by
    rw [show f = d • F1 p from rfl, FourierSMul.fourier_smul, (fourier_F1_F2 p).1]
  have fre (x : Plane) : (f x).re =
      Real.exp (-(Real.pi * minorantH) * minorantS x) * J1 p (minorantS x) / D := by
    rw [J1_at, ← undo_weight]
    simp [f, d, Complex.mul_re]
  have fim (x : Plane) : (f x).im = 0 := by
    simp [f, d, Complex.mul_im, F1_real]
  have gre (x : Plane) : (𝓕 f x).re =
      Real.exp (-(Real.pi * minorantH) * minorantS x) * J2 p (minorantS x) / D := by
    rw [hpair, J2_at, ← undo_weight]
    simp [d, Complex.mul_re]
  have gim (x : Plane) : (𝓕 f x).im = 0 := by
    rw [hpair]
    simp [d, Complex.mul_im, F2_real]
  refine ⟨f, fim, ?_, ?_, gim, ?_, ?_, ?_⟩
  · intro x y h
    simp only [f, IsSMulApply.smul_apply, F1_radial p x y h]
  · intro x
    rw [fre, ← minorantGz_is_gauss hα x]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hs₁ _ (minorantS_nonneg x)) (Real.exp_pos _).le) hD.le
  · intro x
    rw [gre]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hs₂ _ (minorantS_nonneg x))) hD.le
  · intro x hx hx0
    obtain ⟨n, hn, he⟩ := primal_shell_index hx hx0
    apply Complex.ext
    · rw [Complex.ofReal_re, fre, ← minorantGz_is_gauss hα x, he, hj.value₁ n hn]
      rfl
    · rw [fim, Complex.ofReal_im]
  · intro x hx hx0
    obtain ⟨n, hn, he⟩ := dual_shell_index hx hx0
    apply Complex.ext
    · rw [gre, he, hj.value₂ n hn, mul_zero, zero_div, Complex.zero_re]
    · rw [gim, Complex.zero_im]

/-- The reciprocal-temperature reduction applied to actual coefficients and their
scalar jet/sign estimates. The existence of such coefficients is a separate theorem. -/
theorem gaussian_minorant_of_profiles
    (H : ∀ (α : ℝ) (hα : 1 ≤ α), ∃ p : CoefficientPair,
      MatchesJets p (minorantZ α hα) ∧
      (∀ s ∈ Set.Ici 0, J1 p s ≤ minorantGz (minorantZ α hα) s) ∧
      (∀ s ∈ Set.Ici 0, 0 ≤ J2 p s))
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) := by
  apply minorant_reduction _ hα
  intro β hβ
  obtain ⟨p, hj, h₁, h₂⟩ := H β hβ
  exact ⟨minorantOfLarge hβ p hj h₁ h₂⟩

end Hyperu.Minorant.Assembly
