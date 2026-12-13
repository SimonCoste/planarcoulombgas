module

public import Hyperu.Minorant.Envelope
public import Hyperu.Minorant.Interpolation
public import Hyperu.Minorant.OwnSide
public import Hyperu.Minorant.OwnSideFactor
public import Hyperu.Minorant.Waves

@[expose] public section

/-!
# Scalar bounds for the tail couplings.

One opposite-side wave changes the node coordinates by the jet in
`wave_jet`. Its size is the envelope `(1 + |D| + |i π ζ|) |λ| e^{-E n} / |Q|`.
On `[0, 5/6]` the damping factor `√X exp(-E n)` is largest at `t = 5/6`.
The resulting geometric sums sit under the three Schur constants.
-/

open Complex

namespace Hyperu.Minorant

lemma wave_phase_re {k v t n : ℝ} :
    (Complex.I * Real.pi * waveZeta k v t * n).re = -waveE k v t * n := by
  unfold waveZeta waveE
  simp only [mul_re, mul_im, Complex.I_re, Complex.I_im, ofReal_re, ofReal_im, add_re, add_im,
    neg_re, neg_im, zero_mul, mul_zero, sub_re, sub_im]
  ring

lemma wave_phase_norm {k v t n : ℝ} :
    ‖cexp (Complex.I * Real.pi * waveZeta k v t * n)‖ = Real.exp (-waveE k v t * n) := by
  rw [norm_exp, wave_phase_re]

/-- The two output coordinates of one wave correction. -/
theorem wave_correction_l1 {Q D lam w ζ : ℂ} (hQ : Q ≠ 0) :
    ‖(jetCorrection Q D (lam * w) (lam * w * (Complex.I * Real.pi * ζ))).1‖ +
        ‖(jetCorrection Q D (lam * w) (lam * w * (Complex.I * Real.pi * ζ))).2‖ ≤
      ‖Q‖⁻¹ * ‖lam‖ * ‖w‖ * (1 + ‖D‖ + ‖Complex.I * Real.pi * ζ‖) := by
  rw [wave_jet Q D lam w ζ]
  have hQinv : ‖Q⁻¹‖ = ‖Q‖⁻¹ := norm_inv Q
  have h1 : ‖Q⁻¹ * lam * w * -1‖ = ‖Q‖⁻¹ * ‖lam‖ * ‖w‖ := by
    simp [norm_mul, norm_neg, norm_one, hQinv]
  have h2 : ‖Q⁻¹ * lam * w * (D - Complex.I * Real.pi * ζ)‖ ≤
      ‖Q‖⁻¹ * ‖lam‖ * ‖w‖ * (‖D‖ + ‖Complex.I * Real.pi * ζ‖) := by
    rw [norm_mul, norm_mul, norm_mul, hQinv]
    gcongr
    exact norm_sub_le _ _
  linarith

/-- Same bound with the phase norm written as the damping exponential. -/
theorem wave_jet_norm {k v t n : ℝ} (_hk : 0 < k) (Q D : ℂ) (hQ : Q ≠ 0) :
    ‖(jetCorrection Q D
        (waveLambda k t * cexp (Complex.I * Real.pi * waveZeta k v t * n))
        (waveLambda k t * cexp (Complex.I * Real.pi * waveZeta k v t * n) *
          (Complex.I * Real.pi * waveZeta k v t))).1‖ +
      ‖(jetCorrection Q D
        (waveLambda k t * cexp (Complex.I * Real.pi * waveZeta k v t * n))
        (waveLambda k t * cexp (Complex.I * Real.pi * waveZeta k v t * n) *
          (Complex.I * Real.pi * waveZeta k v t))).2‖ ≤
      ‖Q‖⁻¹ * ‖waveLambda k t‖ * Real.exp (-waveE k v t * n) *
        (1 + ‖D‖ + ‖Complex.I * Real.pi * waveZeta k v t‖) := by
  simpa [wave_phase_norm] using
    wave_correction_l1 (Q := Q) (D := D) (lam := waveLambda k t)
      (w := cexp (Complex.I * Real.pi * waveZeta k v t * n))
      (ζ := waveZeta k v t) hQ

/-- `√X₁ exp(-π k n X₁) ≤ √X₂ exp(-π k n X₂)` when `X₂ ≤ X₁` and `1/(2 X₂) ≤ π k n`. -/
lemma sqrt_exp_antitone {X₁ X₂ k n : ℝ} (hX₂ : 0 < X₂) (hX : X₂ ≤ X₁) (hk : 0 < k)
    (hn : 0 ≤ n) (hderiv : 1 / (2 * X₂) ≤ Real.pi * k * n) :
    Real.sqrt X₁ * Real.exp (-(Real.pi * k * n * X₁)) ≤
      Real.sqrt X₂ * Real.exp (-(Real.pi * k * n * X₂)) := by
  have hX₁ : 0 < X₁ := lt_of_lt_of_le hX₂ hX
  have hsq₁ : 0 < Real.sqrt X₁ := Real.sqrt_pos.mpr hX₁
  have hsq₂ : 0 < Real.sqrt X₂ := Real.sqrt_pos.mpr hX₂
  have hratio : Real.sqrt X₁ / Real.sqrt X₂ ≤ Real.exp (Real.pi * k * n * (X₁ - X₂)) := by
    rw [div_le_iff₀ hsq₂, ← Real.exp_log hsq₁, ← Real.exp_log hsq₂, ← Real.exp_add]
    rw [Real.exp_le_exp]
    have hlog : Real.log (Real.sqrt X₁) - Real.log (Real.sqrt X₂) =
        (1 / 2) * (Real.log X₁ - Real.log X₂) := by
      rw [Real.log_sqrt hX₁.le, Real.log_sqrt hX₂.le]
      ring
    rw [← sub_le_iff_le_add, hlog]
    have hsub : Real.log X₁ - Real.log X₂ = Real.log (X₁ / X₂) := by
      rw [Real.log_div hX₁.ne' hX₂.ne']
    rw [hsub]
    have hquot : 1 ≤ X₁ / X₂ := (one_le_div hX₂).mpr hX
    have hlogle : Real.log (X₁ / X₂) ≤ X₁ / X₂ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hX₁ hX₂)
    have hhalf : (1 / 2) * Real.log (X₁ / X₂) ≤ (1 / 2) * (X₁ / X₂ - 1) := by
      gcongr
    have hdiff : (1 / 2) * (X₁ / X₂ - 1) = (X₁ - X₂) / (2 * X₂) := by
      field_simp
    have hscale : (X₁ - X₂) / (2 * X₂) ≤ Real.pi * k * n * (X₁ - X₂) := by
      have hgap : 0 ≤ X₁ - X₂ := sub_nonneg.mpr hX
      have hmul : (X₁ - X₂) * (1 / (2 * X₂)) ≤ (X₁ - X₂) * (Real.pi * k * n) :=
        mul_le_mul_of_nonneg_left hderiv hgap
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
    linarith
  have hmul := mul_le_mul_of_nonneg_left hratio
    (mul_nonneg (Real.sqrt_nonneg X₂) (le_of_lt (Real.exp_pos (-(Real.pi * k * n * X₁)))))
  have hexp : Real.exp (Real.pi * k * n * (X₁ - X₂)) *
      Real.exp (-(Real.pi * k * n * X₁)) = Real.exp (-(Real.pi * k * n * X₂)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.sqrt X₁ * Real.exp (-(Real.pi * k * n * X₁))
        = Real.sqrt X₂ * (Real.sqrt X₁ / Real.sqrt X₂) *
            Real.exp (-(Real.pi * k * n * X₁)) := by
          field_simp
    _ ≤ Real.sqrt X₂ * Real.exp (Real.pi * k * n * (X₁ - X₂)) *
          Real.exp (-(Real.pi * k * n * X₁)) := by
          gcongr
    _ = Real.sqrt X₂ * Real.exp (-(Real.pi * k * n * X₂)) := by
          rw [mul_assoc, hexp]

lemma endpoint_slope_h :
    1 / (2 * waveX (minorantH) (5 / 6)) ≤ Real.pi * (minorantH : ℝ) := by
  have hnum : 1 / (2 * ((4 / 3 : ℝ) / ((17 / 50) ^ 2 + (5 / 6) ^ 2))) <
      3.14 * (17 / 50) := by norm_num
  have hπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  unfold waveX minorantH minorantB
  have hmul : 3.14 * (17 / 50) < Real.pi * (17 / 50) :=
    mul_lt_mul_of_pos_right hπ (by norm_num)
  linarith


lemma endpoint_slope_H :
    1 / (2 * waveX (minorantHH) (5 / 6)) ≤ Real.pi * (minorantHH : ℝ) := by
  have hnum : 1 / (2 * ((4 / 3 : ℝ) / ((27 / 50) ^ 2 + (5 / 6) ^ 2))) <
      3.14 * (27 / 50) := by norm_num
  have hπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  unfold waveX minorantHH minorantB
  have hmul : 3.14 * (27 / 50) < Real.pi * (27 / 50) :=
    mul_lt_mul_of_pos_right hπ (by norm_num)
  linarith

/-- For `n ≥ 1` and `k ∈ {h, H}`, the damping factor is largest at `t = 5/6`. -/
theorem damping_factor_le_endpoint {k v t n : ℝ} (hk : 0 < k) (ht0 : 0 ≤ t) (ht : t ≤ 5 / 6)
    (hn : 1 ≤ n) (hkH : k = minorantH ∨ k = minorantHH) :
    Real.sqrt (waveX k t) * Real.exp (-waveE k v t * n) ≤
      Real.sqrt (waveX k (5 / 6)) * Real.exp (-waveE k v (5 / 6) * n) := by
  have hX : waveX k (5 / 6) ≤ waveX k t := by
    refine waveX_antitone hk.ne' ?_
    rw [abs_of_nonneg ht0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 6)]
    exact ht
  have hpos : 0 < waveX k (5 / 6) := by
    cases hkH with
    | inl hk' =>
      rw [hk']
      unfold waveX minorantH minorantB
      positivity
    | inr hk' =>
      rw [hk']
      unfold waveX minorantHH minorantB
      positivity
  have hslope : 1 / (2 * waveX k (5 / 6)) ≤ Real.pi * k * n := by
    have hn1 : (1 : ℝ) ≤ n := hn
    have hkpi : 1 / (2 * waveX k (5 / 6)) ≤ Real.pi * k := by
      cases hkH with
      | inl hk' => simpa [hk'] using endpoint_slope_h
      | inr hk' => simpa [hk'] using endpoint_slope_H
    have hmul : Real.pi * k * 1 ≤ Real.pi * k * n :=
      mul_le_mul_of_nonneg_left hn1 (mul_nonneg Real.pi_pos.le hk.le)
    linarith
  have hmain := sqrt_exp_antitone (X₁ := waveX k t) (X₂ := waveX k (5 / 6))
    (k := k) (n := n) hpos hX hk (by linarith) hslope
  have hv (X : ℝ) : Real.exp (-waveE k v t * n) =
      Real.exp (-(Real.pi * k * n * waveX k t)) * Real.exp (Real.pi * v * n) := by
    unfold waveE
    rw [← Real.exp_add]
    congr 1
    ring
  -- The linear term in `v` does not depend on comparing two different `X` through this rewrite.
  have hleft : Real.exp (-waveE k v t * n) =
      Real.exp (-(Real.pi * k * n * waveX k t)) * Real.exp (Real.pi * v * n) := by
    unfold waveE
    rw [← Real.exp_add]
    congr 1
    ring
  have hright : Real.exp (-waveE k v (5 / 6) * n) =
      Real.exp (-(Real.pi * k * n * waveX k (5 / 6))) * Real.exp (Real.pi * v * n) := by
    unfold waveE
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hleft, hright]
  have hposv : 0 ≤ Real.exp (Real.pi * v * n) := (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_right hmain hposv
  simpa [mul_assoc, mul_left_comm, mul_comm] using hmul

lemma waveLambda_norm {k t : ℝ} (hk : 0 < k) :
    ‖waveLambda k t‖ = Real.sqrt (waveX k t) := by
  have hden : 0 < k ^ 2 + t ^ 2 := by nlinarith [sq_pos_of_ne_zero hk.ne', sq_nonneg t]
  unfold waveLambda waveX
  have htri : ‖(triB : ℂ)‖ = triB := by
    rw [show ‖(triB : ℂ)‖ = |triB| from Complex.norm_real triB, abs_of_pos triB_pos]
  have hsq : ‖(k : ℂ) ^ 2 + (t : ℂ) ^ 2‖ = k ^ 2 + t ^ 2 := by
    have : ((k : ℂ) ^ 2 + (t : ℂ) ^ 2) = ((k ^ 2 + t ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, show ‖((k ^ 2 + t ^ 2 : ℝ) : ℂ)‖ = |k ^ 2 + t ^ 2| from Complex.norm_real _,
      abs_of_pos hden]
  have hnum : ‖(k : ℂ) + Complex.I * t‖ = Real.sqrt (k ^ 2 + t ^ 2) := by
    rw [Complex.norm_def]
    refine congrArg Real.sqrt ?_
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [norm_div, norm_mul, htri, hsq, hnum, minorantB_eq, Real.sqrt_div (by positivity),
    Real.sqrt_sq (inv_nonneg.mpr triB_pos.le)]
  field_simp
  rw [Real.sq_sqrt hden.le]

/-- One opposite-side wave contributes at most the jet envelope. -/
theorem wave_jet_le_envelope {k v t n : ℝ} (hk : 0 < k) (Q D : ℂ) (hQ : Q ≠ 0) :
    ‖(jetCorrection Q D
        (waveLambda k t * cexp (Complex.I * Real.pi * waveZeta k v t * n))
        (waveLambda k t * cexp (Complex.I * Real.pi * waveZeta k v t * n) *
          (Complex.I * Real.pi * waveZeta k v t))).1‖ +
      ‖(jetCorrection Q D
        (waveLambda k t * cexp (Complex.I * Real.pi * waveZeta k v t * n))
        (waveLambda k t * cexp (Complex.I * Real.pi * waveZeta k v t * n) *
          (Complex.I * Real.pi * waveZeta k v t))).2‖ ≤
      jetEnvelope k v n t Q D := by
  have hjet := wave_jet_norm (k := k) (v := v) (t := t) (n := n) hk Q D hQ
  rw [waveLambda_norm hk, wave_phase_curvature hk.ne'] at hjet
  simpa [jetEnvelope, mul_assoc, mul_left_comm, mul_comm] using hjet

/-- Endpoint majorant of the jet envelope, keeping the curvature at `t`. -/
theorem jetEnvelope_le_endpoint_damp {k v t n : ℝ} (hk : 0 < k) (ht0 : 0 ≤ t) (ht : t ≤ 5 / 6)
    (hn : 1 ≤ n) (hkH : k = minorantH ∨ k = minorantHH)
    (hB : 2 * k * v ≤ (minorantB : ℝ)) (Q D : ℂ) :
    jetEnvelope k v n t Q D ≤
      ‖Q‖⁻¹ * (1 + ‖D‖ + waveDamp k v t) *
        (Real.sqrt (waveX k (5 / 6)) * Real.exp (-waveE k v (5 / 6) * n)) := by
  unfold jetEnvelope
  have hdamp := damping_factor_le_endpoint (k := k) (v := v) (t := t) (n := n)
    hk ht0 ht hn hkH
  have hpre : 0 ≤ ‖Q‖⁻¹ * (1 + ‖D‖ + waveDamp k v t) :=
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (add_nonneg (add_nonneg (by norm_num) (norm_nonneg _)) (waveDamp_nonneg hB t))
  have hmul := mul_le_mul_of_nonneg_left hdamp hpre
  simpa [mul_assoc, mul_left_comm, mul_comm] using hmul

/-- On the own-side pair `(h,h)`, curvature is largest at the origin. -/
theorem waveDamp_hh_le_zero {t : ℝ} (_ht0 : 0 ≤ t) :
    waveDamp (minorantH) (minorantH) t ≤ waveDamp (minorantH) (minorantH) 0 :=
  waveDamp_antitone (k := minorantH) (by unfold minorantH; norm_num) waveDamp_hh_coef
    (by simp [abs_zero])

/-- Same comparison for the mixed pair `(h,H)`. -/
theorem waveDamp_hH_le_zero {t : ℝ} (_ht0 : 0 ≤ t) :
    waveDamp (minorantH) (minorantHH) t ≤ waveDamp (minorantH) (minorantHH) 0 :=
  waveDamp_antitone (k := minorantH) (by unfold minorantH; norm_num) waveDamp_hH_coef
    (by simp [abs_zero])

/-- A Fourier wave at any `t ∈ [0, 5/6]` is at most the endpoint envelope. -/
theorem wave_jet_le_endpoint {k v t n : ℝ} (hk : 0 < k) (ht0 : 0 ≤ t) (ht : t ≤ 5 / 6)
    (hn : 1 ≤ n) (hkH : k = minorantH ∨ k = minorantHH) (Q D : ℂ) (hQ : Q ≠ 0) :
    ‖(jetCorrection Q D
        (waveLambda k t * cexp (Complex.I * Real.pi * waveZeta k v t * n))
        (waveLambda k t * cexp (Complex.I * Real.pi * waveZeta k v t * n) *
          (Complex.I * Real.pi * waveZeta k v t))).1‖ +
      ‖(jetCorrection Q D
        (waveLambda k t * cexp (Complex.I * Real.pi * waveZeta k v t * n))
        (waveLambda k t * cexp (Complex.I * Real.pi * waveZeta k v t * n) *
          (Complex.I * Real.pi * waveZeta k v t))).2‖ ≤
      ‖Q‖⁻¹ * (1 + ‖D‖ + ‖Complex.I * Real.pi * waveZeta k v t‖) *
        (Real.sqrt (waveX k (5 / 6)) * Real.exp (-waveE k v (5 / 6) * n)) := by
  have hjet := wave_jet_norm (k := k) (v := v) (t := t) (n := n) hk Q D hQ
  rw [waveLambda_norm hk] at hjet
  have hdamp := damping_factor_le_endpoint (k := k) (v := v) (t := t) (n := n)
    hk ht0 ht hn hkH
  have hpre : 0 ≤ ‖Q‖⁻¹ * (1 + ‖D‖ + ‖Complex.I * Real.pi * waveZeta k v t‖) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left hdamp hpre
  calc
    _ ≤ ‖Q‖⁻¹ * Real.sqrt (waveX k t) * Real.exp (-waveE k v t * n) *
          (1 + ‖D‖ + ‖Complex.I * Real.pi * waveZeta k v t‖) := hjet
    _ = ‖Q‖⁻¹ * (1 + ‖D‖ + ‖Complex.I * Real.pi * waveZeta k v t‖) *
          (Real.sqrt (waveX k t) * Real.exp (-waveE k v t * n)) := by ring
    _ ≤ ‖Q‖⁻¹ * (1 + ‖D‖ + ‖Complex.I * Real.pi * waveZeta k v t‖) *
          (Real.sqrt (waveX k (5 / 6)) * Real.exp (-waveE k v (5 / 6) * n)) := hmul

/-! ### Comparison with the Schur constants. -/

lemma damping_hH_lower :
    (1 / 20 : ℝ) < waveE (minorantH) (minorantHH) (5 / 6) := by
  rw [waveE, wave_endpoint_hH]
  have hπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hδ : (19 / 1000 : ℝ) < ((8949 : ℚ) / 455650 : ℝ) := by norm_num
  have h20 : (1 / 20 : ℝ) < 3.14 * (19 / 1000) := by norm_num
  have h1 : 3.14 * (19 / 1000) < 3.14 * ((8949 : ℚ) / 455650 : ℝ) :=
    mul_lt_mul_of_pos_left hδ (by norm_num)
  have h2 : 3.14 * ((8949 : ℚ) / 455650 : ℝ) < Real.pi * ((8949 : ℚ) / 455650 : ℝ) :=
    mul_lt_mul_of_pos_right hπ (by norm_num)
  linarith

theorem coupling_B_lt :
    Real.exp (-waveE (minorantH) (minorantHH) (5 / 6)) /
        (1 - Real.exp (-waveE (minorantH) (minorantHH) (5 / 6))) < schurB := by
  set E : ℝ := waveE (minorantH) (minorantHH) (5 / 6)
  have hE : (1 / 20 : ℝ) < E := damping_hH_lower
  have hexp1 : Real.exp (-E) < Real.exp (-(1 / 20 : ℝ)) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hE)
  have hx : (1 / 20 : ℝ) ≠ 0 := by norm_num
  have hlin : (21 / 20 : ℝ) < Real.exp (1 / 20) := by
    have hsum : (21 / 20 : ℝ) = 1 / 20 + 1 := by ring
    rw [hsum]
    exact Real.add_one_lt_exp hx
  have hsmall : Real.exp (-(1 / 20 : ℝ)) < (20 / 21 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
    have hmul := mul_lt_mul_of_pos_left hlin (by norm_num : (0 : ℝ) < 20 / 21)
    have hcancel : (20 / 21) * (21 / 20) = (1 : ℝ) := by ring
    linarith
  have ha : Real.exp (-E) < 20 / 21 := hexp1.trans hsmall
  have hden : 0 < 1 - Real.exp (-E) := by
    have : Real.exp (-E) < 1 := (Real.exp_lt_one_iff).mpr (neg_lt_zero.mpr (lt_trans (by norm_num) hE))
    linarith
  have hsum : Real.exp (-E) / (1 - Real.exp (-E)) < 20 := by
    rw [div_lt_iff₀ hden]
    have h21 : 21 * Real.exp (-E) < 21 * (20 / 21) :=
      mul_lt_mul_of_pos_left ha (by norm_num)
    have hcancel : 21 * (20 / 21) = (20 : ℝ) := by ring
    linarith
  have h340 : (20 : ℝ) < schurB := by unfold schurB; norm_num
  exact hsum.trans h340

lemma damping_hh_step :
    (24 : ℝ) < 36 * waveE (minorantH) (minorantH) (5 / 6) := by
  have hcoe : (minorantH : ℝ) * waveX (minorantH) (5 / 6) - minorantH =
      (100079 : ℝ) / 455650 := by
    unfold waveX minorantH minorantB
    norm_num
  unfold waveE
  rw [hcoe]
  have hπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hnum : (24 : ℝ) < 36 * 3.14 * (100079 / 455650) := by norm_num
  have hpos : 0 < (100079 : ℝ) / 455650 := by norm_num
  have hmul := mul_lt_mul_of_pos_right hπ (mul_pos (by norm_num : (0 : ℝ) < 36) hpos)
  linarith

theorem coupling_D_lt :
    119 * Real.exp (-(36 * waveE (minorantH) (minorantH) (5 / 6))) < schurDelta := by
  have hstep := damping_hh_step
  have hexp : Real.exp (-(36 * waveE (minorantH) (minorantH) (5 / 6))) <
      Real.exp (-(24 : ℝ)) := Real.exp_lt_exp.mpr (neg_lt_neg hstep)
  have hbase : (2718 / 1000 : ℝ) < Real.exp 1 := by
    exact (by norm_num : (2718 / 1000 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have hpow : (2718 / 1000 : ℝ) ^ 24 < Real.exp 24 := by
    have := pow_lt_pow_left₀ hbase (by norm_num) (by norm_num : 24 ≠ 0)
    simpa [Real.exp_nat_mul, Nat.cast_ofNat] using this
  have h119 : 119 * Real.exp (-(24 : ℝ)) < schurDelta := by
    rw [Real.exp_neg]
    have hdiv : 119 / (2718 / 1000 : ℝ) ^ 24 < 3 / 10 ^ 8 := by norm_num
    have hpos : 0 < (2718 / 1000 : ℝ) ^ 24 := by positivity
    have hinv : (Real.exp 24)⁻¹ < ((2718 / 1000 : ℝ) ^ 24)⁻¹ := by
      rw [inv_lt_inv₀ (Real.exp_pos _) hpos]
      exact hpow
    have hmul := mul_lt_mul_of_pos_left hinv (by norm_num : (0 : ℝ) < 119)
    unfold schurDelta
    exact hmul.trans hdiv
  exact (mul_lt_mul_of_pos_left hexp (by norm_num)).trans h119

/-- Periodic copies of an endpoint wave sum as a geometric series. -/
theorem damping_geometric {E s : ℝ} (hE : 0 < E) :
    ∑' ℓ : ℕ, Real.exp (-E * (s + 36 * (ℓ : ℝ))) =
      Real.exp (-E * s) / (1 - Real.exp (-(36 * E))) := by
  set r : ℝ := Real.exp (-(36 * E))
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ ℓ : ℕ, Real.exp (-E * (s + 36 * (ℓ : ℝ))) =
      Real.exp (-E * s) * r ^ ℓ := by
    intro ℓ
    rw [← Real.exp_nat_mul (-(36 * E)) ℓ, ← Real.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hsum : Summable fun ℓ : ℕ => r ^ ℓ := summable_geometric_of_norm_lt_one hr
  rw [hsum.tsum_mul_left, tsum_geometric_of_norm_lt_one hr]
  field_simp

/-- One period beyond the first shell, the variation times the geometric tail
is strictly less than `3 · 10⁻⁸`. -/
theorem coupling_tail_copy_lt :
    119 * (Real.exp (-(24 : ℝ)) / (1 - Real.exp (-(24 : ℝ)))) < schurDelta := by
  have hbase : (2718 / 1000 : ℝ) < Real.exp 1 :=
    (by norm_num : (2718 / 1000 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have hpow : (2718 / 1000 : ℝ) ^ 24 < Real.exp 24 := by
    have := pow_lt_pow_left₀ hbase (by norm_num) (by norm_num : 24 ≠ 0)
    simpa [Real.exp_nat_mul, Nat.cast_ofNat] using this
  have ha : Real.exp (-(24 : ℝ)) < ((2718 / 1000 : ℝ) ^ 24)⁻¹ := by
    rw [Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) (by positivity)]
    exact hpow
  have hsmall : Real.exp (-(24 : ℝ)) < (1 / 2 : ℝ) := by
    have hhalf : ((2718 / 1000 : ℝ) ^ 24)⁻¹ < 1 / 2 := by norm_num
    exact ha.trans hhalf
  have hden : 0 < 1 - Real.exp (-(24 : ℝ)) := by linarith
  have hdiv : Real.exp (-(24 : ℝ)) / (1 - Real.exp (-(24 : ℝ))) <
      2 * Real.exp (-(24 : ℝ)) := by
    rw [div_lt_iff₀ hden]
    have htwo : (1 : ℝ) < 2 * (1 - Real.exp (-(24 : ℝ))) := by linarith
    have hpos : 0 < Real.exp (-(24 : ℝ)) := Real.exp_pos _
    nlinarith
  have h119 : 119 * (2 * Real.exp (-(24 : ℝ))) < schurDelta := by
    have hone : 119 * Real.exp (-(24 : ℝ)) < (1 / 10 ^ 8 : ℝ) := by
      rw [Real.exp_neg]
      have hnum : 119 / (2718 / 1000 : ℝ) ^ 24 < 1 / 10 ^ 8 := by norm_num
      have hinv : (Real.exp 24)⁻¹ < ((2718 / 1000 : ℝ) ^ 24)⁻¹ := by
        rw [inv_lt_inv₀ (Real.exp_pos _) (by positivity)]
        exact hpow
      have hmul := mul_lt_mul_of_pos_left hinv (by norm_num : (0 : ℝ) < 119)
      exact hmul.trans hnum
    unfold schurDelta
    linarith
  exact (mul_lt_mul_of_pos_left hdiv (by norm_num)).trans h119

/-- Past the first period, variation times the geometric tail is below `schurDelta`. -/
theorem far_copy_variation_lt {E s : ℝ} (hE : 24 < 36 * E) (hs : 36 ≤ s) :
    119 * (Real.exp (-E * s) / (1 - Real.exp (-(36 * E)))) < schurDelta := by
  have hEs : 24 < E * s := by
    have h36 : 36 * E ≤ E * s := by
      have hEpos : 0 < E := by nlinarith
      nlinarith
    linarith
  have hnum : Real.exp (-E * s) < Real.exp (-(24 : ℝ)) := by
    have hneg : -(E * s) < -(24 : ℝ) := neg_lt_neg hEs
    have hsame : -(E * s) = -E * s := by ring
    rw [hsame] at hneg
    exact Real.exp_lt_exp.mpr hneg
  have hdenexp : Real.exp (-(36 * E)) < Real.exp (-(24 : ℝ)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hden : 1 - Real.exp (-(24 : ℝ)) < 1 - Real.exp (-(36 * E)) := by linarith
  have hden24 : 0 < 1 - Real.exp (-(24 : ℝ)) := by
    have : Real.exp (-(24 : ℝ)) < 1 := (Real.exp_lt_one_iff).mpr (by norm_num)
    linarith
  have hquot : Real.exp (-E * s) / (1 - Real.exp (-(36 * E))) <
      Real.exp (-(24 : ℝ)) / (1 - Real.exp (-(24 : ℝ))) := by
    have hleft := mul_lt_mul_of_pos_right hnum hden24
    have hright := mul_lt_mul_of_pos_left hden (Real.exp_pos (-(24 : ℝ)))
    have hcross := hleft.trans hright
    rw [div_lt_div_iff₀ (by
      have : Real.exp (-(36 * E)) < 1 := (Real.exp_lt_one_iff).mpr (by linarith)
      linarith) hden24]
    exact hcross
  have hmul := mul_lt_mul_of_pos_left hquot (by norm_num : (0 : ℝ) < 119)
  exact hmul.trans coupling_tail_copy_lt

/-- One node at distance at least one period, times the variation `119`. -/
theorem coupling_D_node_lt {s : ℝ} (hs : 36 ≤ s) :
    119 * Real.exp (-waveE (minorantH) (minorantH) (5 / 6) * s) < schurDelta := by
  set E : ℝ := waveE (minorantH) (minorantH) (5 / 6)
  have hE : 0 < E := by
    have := damping_hh_step
    linarith
  have hle : Real.exp (-E * s) ≤ Real.exp (-E * 36) := by
    apply Real.exp_le_exp.mpr
    have hmul : E * 36 ≤ E * s := mul_le_mul_of_nonneg_left hs hE.le
    linarith
  have hshift : -(36 * E) = -E * 36 := by ring
  have h119 : 119 * Real.exp (-E * s) ≤ 119 * Real.exp (-(36 * E)) := by
    rw [hshift]
    exact mul_le_mul_of_nonneg_left hle (by norm_num)
  exact lt_of_le_of_lt h119 coupling_D_lt

/-- The tail damping `E_{h,h}(5/6)`, from the first period onward. -/
theorem hh_far_copy_lt {s : ℝ} (hs : 36 ≤ s) :
    119 * (Real.exp (-waveE (minorantH) (minorantH) (5 / 6) * s) /
        (1 - Real.exp (-(36 * waveE (minorantH) (minorantH) (5 / 6))))) < schurDelta :=
  far_copy_variation_lt damping_hh_step hs

/-- A series dominated by the endpoint copies stays under `schurDelta`. -/
theorem copies_under_delta {s : ℝ} (hs : 36 ≤ s) {a : ℕ → ℝ}
    (h0 : ∀ ℓ, 0 ≤ a ℓ)
    (ha : ∀ ℓ, a ℓ ≤
      119 * Real.exp (-waveE (minorantH) (minorantH) (5 / 6) * (s + 36 * (ℓ : ℝ)))) :
    ∑' ℓ, a ℓ < schurDelta := by
  set E : ℝ := waveE (minorantH) (minorantH) (5 / 6)
  have hE : 0 < E := by
    have := damping_hh_step
    linarith
  set r : ℝ := Real.exp (-(36 * E))
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - r := by linarith
  have hterm : ∀ ℓ : ℕ, Real.exp (-E * (s + 36 * (ℓ : ℝ))) =
      Real.exp (-E * s) * r ^ ℓ := by
    intro ℓ
    rw [← Real.exp_nat_mul (-(36 * E)) ℓ, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hpartial : ∀ N, ∑ ℓ ∈ Finset.range N, a ℓ ≤
      119 * (Real.exp (-E * s) / (1 - r)) := by
    intro N
    have hsum := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.range N) => ha ℓ
    have hrewrite : ∑ ℓ ∈ Finset.range N,
        119 * Real.exp (-E * (s + 36 * (ℓ : ℝ))) =
        119 * Real.exp (-E * s) * ∑ ℓ ∈ Finset.range N, r ^ ℓ := by
      have hpoint : ∀ ℓ ∈ Finset.range N,
          119 * Real.exp (-E * (s + 36 * (ℓ : ℝ))) =
            119 * Real.exp (-E * s) * r ^ ℓ := by
        intro ℓ _
        rw [hterm ℓ]
        ring
      rw [Finset.sum_congr rfl hpoint, ← Finset.mul_sum]
    have hgeo : ∑ ℓ ∈ Finset.range N, r ^ ℓ ≤ 1 / (1 - r) := by
      have hflip : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
        have hrsub : r - 1 = -(1 - r) := by ring
        have hpow : r ^ N - 1 = -(1 - r ^ N) := by ring
        rw [hrsub, hpow, neg_div_neg_eq]
      rw [geom_sum_eq (ne_of_lt hr1) N, hflip]
      have hnum : 1 - r ^ N ≤ 1 := by
        have : 0 ≤ r ^ N := by positivity
        linarith
      exact div_le_div_of_nonneg_right hnum hden.le
    have hscale : 119 * Real.exp (-E * s) * ∑ ℓ ∈ Finset.range N, r ^ ℓ ≤
        119 * Real.exp (-E * s) * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left hgeo (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    have hdiv : 119 * Real.exp (-E * s) * (1 / (1 - r)) =
        119 * (Real.exp (-E * s) / (1 - r)) := by ring
    linarith
  have htsum := Real.tsum_le_of_sum_range_le h0 hpartial
  exact lt_of_le_of_lt htsum (by simpa [r] using hh_far_copy_lt hs)

theorem coupling_CA_lt :
    (1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1) < schurBeta := by
  refine lt_trans ownSide_factor_small ?_
  unfold schurBeta
  norm_num

/-- Endpoint jet weight at a fixed curvature level. -/
noncomputable def endpointJetWeight (k v n : ℝ) (Q D : ℂ) (d : ℝ) : ℝ :=
  ‖Q‖⁻¹ * (1 + ‖D‖ + d) * Real.sqrt (waveX k (5 / 6)) *
    Real.exp (-waveE k v (5 / 6) * n)

/-- Own-side envelope dominated by the origin curvature and the endpoint damping. -/
theorem jetEnvelope_hh_le_endpoint {t n : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 5 / 6) (hn : 1 ≤ n)
    (Q D : ℂ) :
    jetEnvelope (minorantH) (minorantH) n t Q D ≤
      endpointJetWeight (minorantH) (minorantH) n Q D
        (waveDamp (minorantH) (minorantH) 0) := by
  have h1 := jetEnvelope_le_endpoint_damp (k := minorantH) (v := minorantH)
    (t := t) (n := n) (by unfold minorantH; norm_num) ht0 ht hn (Or.inl rfl)
    waveDamp_hh_coef Q D
  have hd := waveDamp_hh_le_zero ht0
  have hscale : 0 ≤
      Real.sqrt (waveX (minorantH) (5 / 6)) *
        Real.exp (-waveE (minorantH) (minorantH) (5 / 6) * n) := by positivity
  have h2 : ‖Q‖⁻¹ * (1 + ‖D‖ + waveDamp (minorantH) (minorantH) t) *
      (Real.sqrt (waveX (minorantH) (5 / 6)) *
        Real.exp (-waveE (minorantH) (minorantH) (5 / 6) * n)) ≤
      endpointJetWeight (minorantH) (minorantH) n Q D
        (waveDamp (minorantH) (minorantH) 0) := by
    unfold endpointJetWeight
    have hcoef : ‖Q‖⁻¹ * (1 + ‖D‖ + waveDamp (minorantH) (minorantH) t) ≤
        ‖Q‖⁻¹ * (1 + ‖D‖ + waveDamp (minorantH) (minorantH) 0) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
      linarith [hd]
    refine (mul_le_mul_of_nonneg_right hcoef hscale).trans_eq ?_
    ring
  exact h1.trans h2

/-- Mixed pair `(h,H)` with the same endpoint comparison. -/
theorem jetEnvelope_hH_le_endpoint {t n : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 5 / 6) (hn : 1 ≤ n)
    (Q D : ℂ) :
    jetEnvelope (minorantH) (minorantHH) n t Q D ≤
      endpointJetWeight (minorantH) (minorantHH) n Q D
        (waveDamp (minorantH) (minorantHH) 0) := by
  have h1 := jetEnvelope_le_endpoint_damp (k := minorantH) (v := minorantHH)
    (t := t) (n := n) (by unfold minorantH; norm_num) ht0 ht hn (Or.inl rfl)
    waveDamp_hH_coef Q D
  have hd := waveDamp_hH_le_zero ht0
  have hscale : 0 ≤
      Real.sqrt (waveX (minorantH) (5 / 6)) *
        Real.exp (-waveE (minorantH) (minorantHH) (5 / 6) * n) := by positivity
  have h2 : ‖Q‖⁻¹ * (1 + ‖D‖ + waveDamp (minorantH) (minorantHH) t) *
      (Real.sqrt (waveX (minorantH) (5 / 6)) *
        Real.exp (-waveE (minorantH) (minorantHH) (5 / 6) * n)) ≤
      endpointJetWeight (minorantH) (minorantHH) n Q D
        (waveDamp (minorantH) (minorantHH) 0) := by
    unfold endpointJetWeight
    have hcoef : ‖Q‖⁻¹ * (1 + ‖D‖ + waveDamp (minorantH) (minorantHH) t) ≤
        ‖Q‖⁻¹ * (1 + ‖D‖ + waveDamp (minorantH) (minorantHH) 0) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
      linarith [hd]
    refine (mul_le_mul_of_nonneg_right hcoef hscale).trans_eq ?_
    ring
  exact h1.trans h2

end Hyperu.Minorant
