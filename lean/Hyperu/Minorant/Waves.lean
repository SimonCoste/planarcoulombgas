module

public import Hyperu.Minorant.Gaussian
public import Hyperu.Minorant.Ansatz
public import Mathlib.Tactic

@[expose] public section

/-!
# Fourier waves.

`Φ_{k,t}(x) = exp(-π b (k - i t) ‖x‖²)` and the sign of the damping
`k X_k(t) - v` on `[0, 5/6]`.
-/

open Complex FourierTransform RealInnerProductSpace
open scoped FourierTransform

namespace Hyperu.Minorant

/-- `B = 1/b² = 4/3`. -/
def minorantB : ℚ := 4 / 3

lemma minorantB_eq : (minorantB : ℝ) = triB⁻¹ ^ 2 := by
  rw [minorantB, inv_pow, triB_sq]
  norm_num

/-- `X_k(t) = B / (k² + t²)`. -/
noncomputable def waveX (k t : ℝ) : ℝ := (minorantB : ℝ) / (k ^ 2 + t ^ 2)

/-- `ζ_{k,v}(t) = -t X_k(t) + i (k X_k(t) - v)`. -/
noncomputable def waveZeta (k v t : ℝ) : ℂ :=
  -t * waveX k t + I * (k * waveX k t - v)

/-- `λ_k(t) = (k + i t) / (b (k² + t²))`. -/
noncomputable def waveLambda (k t : ℝ) : ℂ :=
  (k + I * t) / (triB * (k ^ 2 + t ^ 2))

/-- `a = b (k - i t)`. -/
noncomputable def waveParam (k t : ℝ) : ℂ := triB * ((k : ℂ) - I * t)

lemma waveParam_re {k t : ℝ} (hk : 0 < k) : 0 < (waveParam k t).re := by
  unfold waveParam
  rw [mul_re, sub_re, ofReal_re, ofReal_im, mul_re, I_re, I_im]
  simp
  nlinarith [triB_pos, hk]

lemma waveParam_ne_zero {k t : ℝ} (hk : 0 < k) : waveParam k t ≠ 0 := by
  intro h
  have := waveParam_re (t := t) hk
  rw [h] at this
  simp at this

/-- `ˆΦ_{k,t}(ξ) = 1/(b(k - i t)) exp(-π ‖ξ‖² / (b(k - i t)))`. -/
theorem fourier_wave {k t : ℝ} (hk : 0 < k) (ξ : Plane) :
    𝓕 (gaussC (waveParam k t)) ξ =
      (waveParam k t)⁻¹ * gaussC (waveParam k t)⁻¹ ξ :=
  fourier_gaussC (waveParam_re hk) ξ

/-- `X_k` decreases as `|t|` increases. -/
lemma waveX_antitone {k t₁ t₂ : ℝ} (hk : k ≠ 0) (h : |t₁| ≤ |t₂|) :
    waveX k t₂ ≤ waveX k t₁ := by
  unfold waveX
  have hden1 : 0 < k ^ 2 + t₁ ^ 2 := by nlinarith [sq_pos_of_ne_zero hk, sq_nonneg t₁]
  have hden2 : 0 < k ^ 2 + t₂ ^ 2 := by nlinarith [sq_pos_of_ne_zero hk, sq_nonneg t₂]
  have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := (sq_le_sq).mpr h
  have hB : 0 ≤ (minorantB : ℝ) := by unfold minorantB; norm_num
  gcongr

/-- The four endpoint values `k X_k(5/6) - v` are positive, and the smallest is
`h X_h(5/6) - H = 8949/455650`. -/
lemma wave_endpoint_hH :
    (minorantH : ℝ) * waveX (minorantH) (5 / 6) - minorantHH = (8949 / 455650 : ℚ) := by
  unfold waveX minorantH minorantHH minorantB
  norm_num

lemma wave_endpoint_hh :
    0 < (minorantH : ℝ) * waveX (minorantH) (5 / 6) - minorantH := by
  unfold waveX minorantH minorantB
  norm_num

lemma wave_endpoint_Hh :
    0 < (minorantHH : ℝ) * waveX (minorantHH) (5 / 6) - minorantH := by
  unfold waveX minorantHH minorantH minorantB
  norm_num

lemma wave_endpoint_HH :
    0 < (minorantHH : ℝ) * waveX (minorantHH) (5 / 6) - minorantHH := by
  unfold waveX minorantHH minorantB
  norm_num

lemma wave_endpoint_hH_pos :
    0 < (minorantH : ℝ) * waveX (minorantH) (5 / 6) - minorantHH := by
  rw [wave_endpoint_hH]
  norm_num

/-- On `[0, 5/6]`, `k X_k(t) - v` is at least its value at `5/6`. -/
lemma wave_damping_lower {k v t : ℝ} (hk : 0 < k) (ht0 : 0 ≤ t) (ht1 : t ≤ 5 / 6) :
    k * waveX k (5 / 6) - v ≤ k * waveX k t - v := by
  have hX : waveX k (5 / 6) ≤ waveX k t := by
    refine waveX_antitone hk.ne' ?_
    rw [abs_of_nonneg ht0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 6)]
    exact ht1
  have hmul : k * waveX k (5 / 6) ≤ k * waveX k t :=
    mul_le_mul_of_nonneg_left hX hk.le
  linarith

/-- `λ_k(t) = 1/(b(k - i t))`. -/
lemma waveLambda_eq {k t : ℝ} (hk : 0 < k) :
    waveLambda k t = (waveParam k t)⁻¹ := by
  have hden : (k : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
    intro h
    have : (k : ℝ) ^ 2 + t ^ 2 = 0 := by exact_mod_cast h
    nlinarith [sq_pos_of_ne_zero hk.ne', sq_nonneg t]
  have hfactor : ((k : ℂ) - I * t) * ((k : ℂ) + I * t) =
      (k : ℂ) ^ 2 + (t : ℂ) ^ 2 := by
    have : ((k : ℂ) - I * t) * ((k : ℂ) + I * t) = (k : ℂ) ^ 2 - (I * t) ^ 2 := by ring
    rw [this, mul_pow, I_sq]
    ring
  have hsub : (k : ℂ) - I * t ≠ 0 := by
    intro h
    apply hden
    rw [← hfactor, h, zero_mul]
  have hquot : ((k : ℂ) + I * t) * ((k : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹ =
      ((k : ℂ) - I * t)⁻¹ := by
    apply mul_right_cancel₀ hden
    rw [mul_assoc, inv_mul_cancel₀ hden, mul_one]
    apply mul_left_cancel₀ hsub
    rw [← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
    exact hfactor
  unfold waveLambda waveParam
  rw [div_eq_mul_inv, mul_inv, mul_left_comm ((k : ℂ) + I * t) (triB : ℂ)⁻¹, hquot, mul_comm,
    ← mul_inv, mul_comm]

/-- The Gaussian `exp(-π ‖ξ‖² / (b(k - i t)))` is the damped wave
`exp(-π v s) exp(i π ζ_{k,v}(t) s)` at `s = b ‖ξ‖²`. -/
lemma damping_exponent {k t : ℝ} (hk : 0 < k) (v : ℝ) (ξ : Plane) :
    -(Real.pi : ℂ) * (waveParam k t)⁻¹ * ‖ξ‖ ^ 2 =
      -(Real.pi : ℂ) * v * ((triB : ℂ) * ‖ξ‖ ^ 2) +
        I * (Real.pi : ℂ) * waveZeta k v t * ((triB : ℂ) * ‖ξ‖ ^ 2) := by
  have hb : (triB : ℂ) ≠ 0 := by exact_mod_cast triB_ne_zero
  have hden : (k : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
    intro h
    have : (k : ℝ) ^ 2 + t ^ 2 = 0 := by exact_mod_cast h
    nlinarith [sq_pos_of_ne_zero hk.ne', sq_nonneg t]
  have hfactor : ((k : ℂ) - I * t) * ((k : ℂ) + I * t) = (k : ℂ) ^ 2 + (t : ℂ) ^ 2 := by
    have : ((k : ℂ) - I * t) * ((k : ℂ) + I * t) = (k : ℂ) ^ 2 - (I * t) ^ 2 := by ring
    rw [this, mul_pow, I_sq]
    ring
  have hsub : (k : ℂ) - I * t ≠ 0 := by
    intro h
    apply hden
    rw [← hfactor, h, zero_mul]
  have hinv : ((k : ℂ) - I * t)⁻¹ = ((k : ℂ) + I * t) * ((k : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹ := by
    apply mul_left_cancel₀ hsub
    rw [mul_inv_cancel₀ hsub, ← mul_assoc, hfactor, mul_inv_cancel₀ hden]
  have hX : (waveX k t : ℂ) =
      (triB : ℂ)⁻¹ ^ 2 * ((k : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹ := by
    unfold waveX
    rw [div_eq_mul_inv, minorantB_eq]
    push_cast
    ring
  unfold waveParam waveZeta
  rw [mul_inv, hinv, hX]
  set b : ℂ := (triB : ℂ)
  set den : ℂ := (k : ℂ) ^ 2 + (t : ℂ) ^ 2
  set X : ℂ := b⁻¹ ^ 2 * den⁻¹
  have hII : I * I = (-1 : ℂ) := by rw [← pow_two, I_sq]
  have hIm : I * (-t * X + I * (k * X - v)) = -(X * ((k : ℂ) + I * t)) + v := by
    calc
      I * (-t * X + I * (k * X - v))
          = I * (-t * X) + I * (I * (k * X - v)) := by ring
      _ = -(I * t * X) + (I * I) * (k * X - v) := by ring
      _ = -(I * t * X) + (-1) * (k * X - v) := by rw [hII]
      _ = -(X * ((k : ℂ) + I * t)) + v := by ring
  have hbX : b * X = b⁻¹ * den⁻¹ := by
    unfold X
    field_simp
  calc
    -(Real.pi : ℂ) * (b⁻¹ * (((k : ℂ) + I * t) * den⁻¹)) * ‖ξ‖ ^ 2
        = -(Real.pi : ℂ) * ((b * X) * ((k : ℂ) + I * t)) * ‖ξ‖ ^ 2 := by
          rw [hbX]
          ring
    _ = -(Real.pi : ℂ) * (v * (b * ‖ξ‖ ^ 2)) +
          (Real.pi : ℂ) * (I * (-(t : ℂ) * X + I * ((k : ℂ) * X - v))) * (b * ‖ξ‖ ^ 2) := by
        rw [hIm]
        ring
    _ = -(Real.pi : ℂ) * v * (b * ‖ξ‖ ^ 2) +
          I * (Real.pi : ℂ) * (-(t : ℂ) * X + I * ((k : ℂ) * X - v)) * (b * ‖ξ‖ ^ 2) := by
        ring

/-- `ˆΦ_{k,t}(ξ) = λ_k(t) exp(-π v s) exp(i π ζ_{k,v}(t) s)`, with `s = b ‖ξ‖²`. -/
theorem fourier_wave_damped {k v t : ℝ} (hk : 0 < k) (ξ : Plane) :
    𝓕 (gaussC (waveParam k t)) ξ =
      waveLambda k t *
        cexp (-(Real.pi : ℂ) * v * (triB * ‖ξ‖ ^ 2)) *
        cexp (I * Real.pi * waveZeta k v t * (triB * ‖ξ‖ ^ 2)) := by
  rw [fourier_wave hk, waveLambda_eq hk]
  unfold gaussC
  rw [damping_exponent hk v ξ, Complex.exp_add]
  ring

/-- Damping `E_{b,k,v}(t) = π (k X_k(t) - v)`. -/
noncomputable def waveE (k v t : ℝ) : ℝ := Real.pi * (k * waveX k t - v)

/-- Curvature factor `d_{b,k,v}(t) = π √(v² + (B - 2 k v) X_k(t))`. -/
noncomputable def waveDamp (k v t : ℝ) : ℝ :=
  Real.pi * Real.sqrt (v ^ 2 + ((minorantB : ℝ) - 2 * k * v) * waveX k t)

/-- `|i π ζ_{k,v}(t)| = d_{b,k,v}(t)`. -/
theorem wave_phase_curvature {k : ℝ} (hk : k ≠ 0) (v t : ℝ) :
    ‖Complex.I * Real.pi * waveZeta k v t‖ = waveDamp k v t := by
  set X : ℝ := waveX k t
  have hζre : (waveZeta k v t).re = -t * X := by
    simp [waveZeta, X]
  have hζim : (waveZeta k v t).im = k * X - v := by
    simp [waveZeta, X]
  have hmul : Complex.I * Real.pi * waveZeta k v t =
      (-(Real.pi * (waveZeta k v t).im) : ℂ) + Complex.I * (Real.pi * (waveZeta k v t).re) := by
    apply Complex.ext <;> simp [mul_re, mul_im, Complex.I_re, Complex.I_im] <;> ring
  rw [hmul, Complex.norm_def]
  have hsq :
      Complex.normSq
          ((-(Real.pi * (waveZeta k v t).im) : ℂ) + Complex.I * (Real.pi * (waveZeta k v t).re)) =
        Real.pi ^ 2 * ((waveZeta k v t).im ^ 2 + (waveZeta k v t).re ^ 2) := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [hsq, hζre, hζim]
  have hden : k ^ 2 + t ^ 2 ≠ 0 := by
    exact ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hk) (by linarith [sq_nonneg t]))
  have hXB : (k ^ 2 + t ^ 2) * X = (minorantB : ℝ) := by
    unfold X waveX
    field_simp [hden]
  have hiden : (k * X - v) ^ 2 + (-t * X) ^ 2 =
      v ^ 2 + ((minorantB : ℝ) - 2 * k * v) * X := by
    calc
      (k * X - v) ^ 2 + (-t * X) ^ 2
          = v ^ 2 + (k ^ 2 + t ^ 2) * X ^ 2 - 2 * k * v * X := by ring
      _ = v ^ 2 + ((k ^ 2 + t ^ 2) * X) * X - 2 * k * v * X := by ring
      _ = v ^ 2 + (minorantB : ℝ) * X - 2 * k * v * X := by rw [hXB]
      _ = v ^ 2 + ((minorantB : ℝ) - 2 * k * v) * X := by ring
  have hπ : 0 ≤ Real.pi := Real.pi_pos.le
  rw [hiden, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hπ]
  rfl

/-- Jet envelope `ψ_{k,v,n}(t)`. -/
noncomputable def jetEnvelope (k v n t : ℝ) (Q D : ℂ) : ℝ :=
  ‖Q‖⁻¹ * (1 + ‖D‖ + waveDamp k v t) * Real.sqrt (waveX k t) *
    Real.exp (-waveE k v t * n)

lemma waveX_nonneg (k t : ℝ) : 0 ≤ waveX k t := by
  unfold waveX
  exact div_nonneg (by unfold minorantB; norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The radicand of `d_{b,k,v}` is nonnegative when `B ≥ 2 k v`. -/
lemma waveDamp_radicand_nonneg {k v : ℝ}
    (hB : 2 * k * v ≤ (minorantB : ℝ)) (t : ℝ) :
    0 ≤ v ^ 2 + ((minorantB : ℝ) - 2 * k * v) * waveX k t :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hB) (waveX_nonneg _ _))

lemma waveDamp_nonneg {k v : ℝ} (hB : 2 * k * v ≤ (minorantB : ℝ)) (t : ℝ) :
    0 ≤ waveDamp k v t :=
  mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)

/-- `d_{b,k,v}` decreases as `|t|` increases, once `B ≥ 2 k v`. -/
theorem waveDamp_antitone {k v t₁ t₂ : ℝ} (hk : k ≠ 0)
    (hB : 2 * k * v ≤ (minorantB : ℝ)) (h : |t₁| ≤ |t₂|) :
    waveDamp k v t₂ ≤ waveDamp k v t₁ := by
  unfold waveDamp
  have hπ : 0 ≤ Real.pi := Real.pi_pos.le
  have hX := waveX_antitone hk h
  have hcoef : 0 ≤ (minorantB : ℝ) - 2 * k * v := sub_nonneg.mpr hB
  have hrad : v ^ 2 + ((minorantB : ℝ) - 2 * k * v) * waveX k t₂ ≤
      v ^ 2 + ((minorantB : ℝ) - 2 * k * v) * waveX k t₁ := by
    simpa [add_comm] using
      add_le_add_left (mul_le_mul_of_nonneg_left hX hcoef) (v ^ 2)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) hπ

lemma waveDamp_hh_coef :
    2 * (minorantH : ℝ) * minorantH ≤ (minorantB : ℝ) := by
  unfold minorantH minorantB
  norm_num

lemma waveDamp_hH_coef :
    2 * (minorantH : ℝ) * minorantHH ≤ (minorantB : ℝ) := by
  unfold minorantH minorantHH minorantB
  norm_num

lemma waveDamp_Hh_coef :
    2 * (minorantHH : ℝ) * minorantH ≤ (minorantB : ℝ) := by
  unfold minorantH minorantHH minorantB
  norm_num

lemma waveDamp_HH_coef :
    2 * (minorantHH : ℝ) * minorantHH ≤ (minorantB : ℝ) := by
  unfold minorantHH minorantB
  norm_num

theorem waveDamp_Hh_le_zero {t : ℝ} (_ht0 : 0 ≤ t) :
    waveDamp (minorantHH) (minorantH) t ≤ waveDamp (minorantHH) (minorantH) 0 :=
  waveDamp_antitone (k := minorantHH) (by unfold minorantHH; norm_num) waveDamp_Hh_coef
    (by simp [abs_zero])

theorem waveDamp_HH_le_zero {t : ℝ} (_ht0 : 0 ≤ t) :
    waveDamp (minorantHH) (minorantHH) t ≤ waveDamp (minorantHH) (minorantHH) 0 :=
  waveDamp_antitone (k := minorantHH) (by unfold minorantHH; norm_num) waveDamp_HH_coef
    (by simp [abs_zero])

lemma waveE_pos_of_endpoint {k v t : ℝ} (hk : 0 < k) (ht0 : 0 ≤ t) (ht1 : t ≤ 5 / 6)
    (hend : 0 < k * waveX k (5 / 6) - v) : 0 < waveE k v t := by
  have h := wave_damping_lower (k := k) (v := v) (t := t) hk ht0 ht1
  have hdiff : 0 < k * waveX k t - v := by linarith
  unfold waveE
  exact mul_pos Real.pi_pos hdiff

lemma waveE_hh_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 5 / 6) :
    0 < waveE (minorantH) (minorantH) t :=
  waveE_pos_of_endpoint (k := minorantH) (v := minorantH)
    (by unfold minorantH; norm_num) ht0 ht1 wave_endpoint_hh

lemma waveE_Hh_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 5 / 6) :
    0 < waveE (minorantHH) (minorantH) t :=
  waveE_pos_of_endpoint (k := minorantHH) (v := minorantH)
    (by unfold minorantHH; norm_num) ht0 ht1 wave_endpoint_Hh

lemma waveE_HH_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 5 / 6) :
    0 < waveE (minorantHH) (minorantHH) t :=
  waveE_pos_of_endpoint (k := minorantHH) (v := minorantHH)
    (by unfold minorantHH; norm_num) ht0 ht1 wave_endpoint_HH

lemma waveE_hH_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 5 / 6) :
    0 < waveE (minorantH) (minorantHH) t :=
  waveE_pos_of_endpoint (k := minorantH) (v := minorantHH)
    (by unfold minorantH; norm_num) ht0 ht1 wave_endpoint_hH_pos

end Hyperu.Minorant
