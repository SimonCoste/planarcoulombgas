module

public import Hyperu.Minorant.SchwartzGauss
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic

@[expose] public section

/-!
# Reduction of the minorant from `α < 1` to `α ≥ 1`.
-/

open scoped RealInnerProductSpace FourierTransform
open Complex

namespace Hyperu.Minorant

/-- A sharp planar Gaussian minorant at inverse temperature `α`. -/
structure MinorantAt (α : ℝ) where
  f : SchwartzMap Plane ℂ
  realValued : ∀ x, (f x).im = 0
  radial : ∀ x y, ‖x‖ = ‖y‖ → f x = f y
  le_gauss : ∀ x, (f x).re ≤ gauss α x
  fourierReal : ∀ ξ, (𝓕 f ξ).im = 0
  fourierNonneg : ∀ ξ, 0 ≤ (𝓕 f ξ).re
  contact : ∀ a, a ∈ A2 → a ≠ 0 → f a = (gauss α a : ℂ)
  vanish : ∀ w, w ∈ A2dual → w ≠ 0 → 𝓕 f w = 0

lemma MinorantAt.even {α : ℝ} (m : MinorantAt α) (x : Plane) : m.f (-x) = m.f x :=
  m.radial _ _ (norm_neg x)

/-- Rotation `![![c, -s], ![s, c]]` of the plane. -/
noncomputable def rotLM (c s : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun x := ofCoords (c * x 0 - s * x 1) (s * x 0 + c * x 1)
  map_add' x y := by
    ext i
    fin_cases i <;> simp [ofCoords] <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [ofCoords, smul_eq_mul] <;> ring

lemma rotLM_apply (c s : ℝ) (x : Plane) :
    rotLM c s x = ofCoords (c * x 0 - s * x 1) (s * x 0 + c * x 1) := rfl

lemma rotLM_comp_rotLM (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (rotLM c s).comp (rotLM c (-s)) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  rw [← ofCoords_coord x, LinearMap.comp_apply, rotLM_apply, rotLM_apply]
  simp only [ofCoords_zero, ofCoords_one]
  have h0 : c * (c * x 0 - -s * x 1) - s * (-s * x 0 + c * x 1) = x 0 := by
    have hcoord : c * (c * x 0 - -s * x 1) - s * (-s * x 0 + c * x 1) =
        (c ^ 2 + s ^ 2) * x 0 := by ring
    rw [hcoord, h]
    ring
  have h1 : s * (c * x 0 - -s * x 1) + c * (-s * x 0 + c * x 1) = x 1 := by
    have hcoord : s * (c * x 0 - -s * x 1) + c * (-s * x 0 + c * x 1) =
        (c ^ 2 + s ^ 2) * x 1 := by ring
    rw [hcoord, h]
    ring
  rw [h0, h1, ofCoords_coord, LinearMap.id_apply]

/-- The rotation through the angle with cosine `c` and sine `s`, when `c² + s² = 1`. -/
noncomputable def rotEquiv (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (rotLM c s) (rotLM c (-s))
      (rotLM_comp_rotLM c s h)
      (by
        have h' : c ^ 2 + (-s) ^ 2 = 1 := by simpa using h
        simpa [neg_neg] using rotLM_comp_rotLM c (-s) h'))
    (by
      intro x y
      rw [← ofCoords_coord x, ← ofCoords_coord y, LinearEquiv.coe_ofLinearMap, rotLM_apply,
        rotLM_apply]
      simp only [ofCoords_zero, ofCoords_one, inner_ofCoords]
      have hdiff : (c * x 0 - s * x 1) * (c * y 0 - s * y 1) +
          (s * x 0 + c * x 1) * (s * y 0 + c * y 1) =
          (c ^ 2 + s ^ 2) * (x 0 * y 0 + x 1 * y 1) := by ring
      rw [hdiff, h]
      ring)

lemma cauchy_plane (x y : Plane) :
    ⟪x, y⟫ ^ 2 + (x 0 * y 1 - x 1 * y 0) ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [← ofCoords_coord x, ← ofCoords_coord y]
  simp only [inner_ofCoords, norm_sq_ofCoords, ofCoords_zero, ofCoords_one]
  ring

/-- A rotation of the plane sending `y` to `x`, when the two vectors have the same positive norm. -/
noncomputable def rotSending (x y : Plane) (hxy : ‖x‖ = ‖y‖) (hy : y ≠ 0) :
    Plane ≃ₗᵢ[ℝ] Plane :=
  let r2 := ‖y‖ ^ 2
  let c := ⟪y, x⟫ / r2
  let s := (y 0 * x 1 - y 1 * x 0) / r2
  rotEquiv c s (by
    have hr : 0 < r2 := by
      dsimp [r2]
      exact pow_pos (norm_pos_iff.mpr hy) 2
    have hsum : ⟪y, x⟫ ^ 2 + (y 0 * x 1 - y 1 * x 0) ^ 2 = r2 ^ 2 := by
      dsimp [r2]
      rw [cauchy_plane y x, hxy]
      ring
    dsimp [c, s]
    have hr0 : r2 ≠ 0 := hr.ne'
    field_simp [hr0]
    nlinarith [hsum])

lemma rotSending_apply (x y : Plane) (hxy : ‖x‖ = ‖y‖) (hy : y ≠ 0) :
    rotSending x y hxy hy y = x := by
  rw [rotSending, rotEquiv, LinearEquiv.coe_isometryOfInner, LinearEquiv.coe_ofLinearMap,
    rotLM_apply, ← ofCoords_coord x]
  simp only [ofCoords_zero, ofCoords_one]
  have hr : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  have hnorm : ‖ofCoords (y 0) (y 1)‖ ^ 2 = ‖y‖ ^ 2 := by rw [ofCoords_coord]
  congr 1
  · rw [← ofCoords_coord y, inner_ofCoords, ofCoords_zero, ofCoords_one, hnorm]
    field_simp [hr]
    rw [← ofCoords_coord y, norm_sq_ofCoords, ofCoords_zero, ofCoords_one]
    ring
  · rw [← ofCoords_coord y, inner_ofCoords, ofCoords_zero, ofCoords_one, hnorm]
    field_simp [hr]
    rw [← ofCoords_coord y, norm_sq_ofCoords, ofCoords_zero, ofCoords_one]
    ring

lemma fourier_radial {f : Plane → ℂ} (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y)
    {x y : Plane} (hxy : ‖x‖ = ‖y‖) : 𝓕 f x = 𝓕 f y := by
  by_cases hy : y = 0
  · have hx : x = 0 := by
      apply norm_eq_zero.mp
      rw [hxy, hy]
      simp
    simp [hx, hy]
  · let A := rotSending x y hxy hy
    have hfun : f ∘ A = f := by
      ext z
      exact hf _ _ (by simp)
    have hcomp := Real.fourier_comp_linearIsometry A f y
    rw [hfun] at hcomp
    have hAy : A y = x := rotSending_apply x y hxy hy
    rw [hAy] at hcomp
    exact hcomp.symm

lemma exists_dual_same_norm {a : Plane} (ha : a ∈ A2) : ∃ w, w ∈ A2dual ∧ ‖w‖ = ‖a‖ :=
  ⟨rotate a, by rw [A2dual_eq_rotate_A2]; exact ⟨a, ha, rfl⟩, norm_rotate a⟩

lemma exists_primal_same_norm {w : Plane} (hw : w ∈ A2dual) : ∃ a, a ∈ A2 ∧ ‖a‖ = ‖w‖ := by
  rw [A2dual_eq_rotate_A2] at hw
  obtain ⟨a, ha, rfl⟩ := hw
  exact ⟨a, ha, (norm_rotate a).symm⟩

lemma fourier_double {f : SchwartzMap Plane ℂ} (heven : ∀ x, f (-x) = f x) (ξ : Plane) :
    𝓕 (𝓕 f) ξ = f ξ := by
  have h := FourierPair.fourierInv_fourier_eq (F := SchwartzMap Plane ℂ) (f := f)
  have hinv : (𝓕⁻ (𝓕 f)) (-ξ) = f (-ξ) := by
    simpa using congrArg (fun g : SchwartzMap Plane ℂ => g (-ξ)) h
  rw [heven] at hinv
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
    ← SchwartzMap.fourier_coe] at hinv
  exact hinv

lemma fourier_gaussSchwartz {α : ℝ} (hα : 0 < α) (w : Plane) :
    𝓕 (gaussCSchwartz α hα) w = (α⁻¹ : ℂ) * (gauss α⁻¹ w : ℂ) := by
  have hfun : (gaussCSchwartz α hα : Plane → ℂ) = gaussC (α : ℂ) := by
    ext x
    rw [gaussCSchwartz_apply]
  rw [SchwartzMap.fourier_coe, hfun, fourier_gaussC (by exact_mod_cast hα), ← Complex.ofReal_inv,
    gaussC_ofReal]

/-- Transport a minorant at `α⁻¹` to a minorant at `α ∈ (0, 1)`. -/
noncomputable def minorantOfReciprocal {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (m : MinorantAt α⁻¹) :
    MinorantAt α where
  f := gaussCSchwartz α hα - (α⁻¹ : ℂ) • 𝓕 m.f
  realValued := by
    intro x
    have hgauss : (gaussCSchwartz α hα x).im = 0 := by
      rw [gaussCSchwartz_apply, gaussC_ofReal]
      simp
    rw [sub_apply, IsSMulApply.smul_apply, smul_eq_mul, ← Complex.ofReal_inv, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hgauss, m.fourierReal x]
    simp
  radial := by
    intro x y hxy
    have hG : gaussCSchwartz α hα x = gaussCSchwartz α hα y := by
      rw [gaussCSchwartz_apply, gaussCSchwartz_apply, gaussC_ofReal, gaussC_ofReal,
        gauss_radial α hxy]
    have hF : 𝓕 m.f x = 𝓕 m.f y := by
      simpa [SchwartzMap.fourier_coe] using
        fourier_radial (f := (m.f : Plane → ℂ)) m.radial hxy
    rw [sub_apply, sub_apply, IsSMulApply.smul_apply, IsSMulApply.smul_apply, hG, hF]
  le_gauss := by
    intro x
    rw [sub_apply, IsSMulApply.smul_apply, smul_eq_mul, ← Complex.ofReal_inv,
      gaussCSchwartz_apply, gaussC_ofReal, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, m.fourierReal x]
    simp
    nlinarith [m.fourierNonneg x, inv_pos.mpr hα]
  fourierReal := by
    intro ξ
    have hlin : 𝓕 (gaussCSchwartz α hα - (α⁻¹ : ℂ) • 𝓕 m.f) =
        𝓕 (gaussCSchwartz α hα) - (α⁻¹ : ℂ) • 𝓕 (𝓕 m.f) := by
      simp [sub_eq_add_neg, fourier_add, fourier_neg, FourierSMul.fourier_smul]
    rw [hlin, sub_apply, IsSMulApply.smul_apply, smul_eq_mul, ← Complex.ofReal_inv,
      fourier_gaussSchwartz hα, fourier_double (m.even) ξ]
    simp [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, m.realValued ξ]
  fourierNonneg := by
    intro ξ
    have hlin : 𝓕 (gaussCSchwartz α hα - (α⁻¹ : ℂ) • 𝓕 m.f) =
        𝓕 (gaussCSchwartz α hα) - (α⁻¹ : ℂ) • 𝓕 (𝓕 m.f) := by
      simp [sub_eq_add_neg, fourier_add, fourier_neg, FourierSMul.fourier_smul]
    rw [hlin, sub_apply, IsSMulApply.smul_apply, smul_eq_mul, ← Complex.ofReal_inv,
      fourier_gaussSchwartz hα, fourier_double (m.even) ξ]
    simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, m.realValued ξ]
    nlinarith [m.le_gauss ξ, inv_pos.mpr hα]
  contact := by
    intro a ha ha0
    obtain ⟨w, hw, hnorm⟩ := exists_dual_same_norm ha
    have hw0 : w ≠ 0 := by
      intro hw0
      apply ha0
      apply norm_eq_zero.mp
      simpa [hw0] using hnorm.symm
    have hF : 𝓕 m.f a = 0 := by
      have hrad : 𝓕 (m.f : Plane → ℂ) a = 𝓕 (m.f : Plane → ℂ) w :=
        fourier_radial (x := a) (y := w) m.radial hnorm.symm
      have hrad' : 𝓕 m.f a = 𝓕 m.f w := by
        simpa [← SchwartzMap.fourier_coe] using hrad
      rw [hrad', m.vanish w hw hw0]
    rw [sub_apply, IsSMulApply.smul_apply, hF, smul_zero, sub_zero, gaussCSchwartz_apply,
      gaussC_ofReal]
  vanish := by
    intro w hw hw0
    obtain ⟨a, ha, hnorm⟩ := exists_primal_same_norm hw
    have ha0 : a ≠ 0 := by
      intro ha0
      apply hw0
      apply norm_eq_zero.mp
      simpa [ha0] using hnorm.symm
    have hval : m.f w = (gauss α⁻¹ w : ℂ) := by
      rw [m.radial w a hnorm.symm, m.contact a ha ha0, gauss_radial α⁻¹ hnorm]
    have hlin : 𝓕 (gaussCSchwartz α hα - (α⁻¹ : ℂ) • 𝓕 m.f) =
        𝓕 (gaussCSchwartz α hα) - (α⁻¹ : ℂ) • 𝓕 (𝓕 m.f) := by
      simp [sub_eq_add_neg, fourier_add, fourier_neg, FourierSMul.fourier_smul]
    rw [hlin, sub_apply, IsSMulApply.smul_apply, smul_eq_mul, fourier_gaussSchwartz hα,
      fourier_double (m.even) w, hval, sub_self]

/-- A minorant for every `α ≥ 1` yields a minorant for every `α > 0`. -/
theorem minorant_reduction (hge : ∀ α : ℝ, 1 ≤ α → Nonempty (MinorantAt α))
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) := by
  by_cases h1 : 1 ≤ α
  · exact hge α h1
  · have hα1 : α < 1 := lt_of_not_ge h1
    have hβ : 1 ≤ α⁻¹ := (one_le_inv₀ hα).mpr hα1.le
    obtain ⟨m⟩ := hge α⁻¹ hβ
    exact ⟨minorantOfReciprocal hα hα1 m⟩

end Hyperu.Minorant
