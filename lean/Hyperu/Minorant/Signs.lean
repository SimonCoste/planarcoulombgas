module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

/-!
# Convexity of the comparison polynomial in the Gaussian jet bound.

The sign argument compares `J₁` with `G_z` through
`(exp(-x) - 1 + x) (6 + 4x + x²) - x² (3 + x)`. That expression is `q(x)`,
and `q(0) = q'(0) = 0` with `q''(x) = x² exp(-x)` forces `q` to stay nonnegative
on `[0, ∞)`.
-/

open intervalIntegral MeasureTheory Set
open scoped Interval

namespace Hyperu.Minorant

/-- `q(x) = exp(-x) (6 + 4x + x²) - 6 + 2x`. -/
noncomputable def minorantQ (x : ℝ) : ℝ :=
  Real.exp (-x) * (6 + 4 * x + x ^ 2) - 6 + 2 * x

/-- First derivative of `minorantQ`. -/
noncomputable def minorantQ' (x : ℝ) : ℝ :=
  2 - Real.exp (-x) * (x ^ 2 + 2 * x + 2)

/-- Second derivative of `minorantQ`. -/
noncomputable def minorantQ'' (x : ℝ) : ℝ :=
  x ^ 2 * Real.exp (-x)

lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
  convert (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x) using 1
  · funext t
    rfl
  · simp

lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
  simpa [pow_one] using hasDerivAt_pow 2 x

lemma hasDerivAt_minorantQ (x : ℝ) : HasDerivAt minorantQ (minorantQ' x) x := by
  have hexp := hasDerivAt_exp_neg x
  have hpoly : HasDerivAt (fun t : ℝ => 6 + 4 * t + t ^ 2) (4 + 2 * x) x := by
    convert ((hasDerivAt_const x (6 : ℝ)).add ((hasDerivAt_id x).const_mul 4)).add (hasDerivAt_sq x)
      using 1
    · funext t
      simp [Pi.add_apply]
    · ring
  have hmul := hexp.mul hpoly
  have hlin : HasDerivAt (fun t : ℝ => -6 + 2 * t) 2 x := by
    convert (hasDerivAt_const x (-6 : ℝ)).add ((hasDerivAt_id x).const_mul 2) using 1
    · funext t
      simp [Pi.add_apply]
    · ring
  convert hmul.add hlin using 1
  · funext t
    simp [minorantQ]
    ring_nf
  · simp only [minorantQ']
    ring_nf

lemma hasDerivAt_minorantQ' (x : ℝ) : HasDerivAt minorantQ' (minorantQ'' x) x := by
  have hexp := hasDerivAt_exp_neg x
  have hpoly : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * t + 2) (2 * x + 2) x := by
    convert ((hasDerivAt_sq x).add ((hasDerivAt_id x).const_mul 2)).add (hasDerivAt_const x (2 : ℝ))
      using 1
    · funext t
      simp [Pi.add_apply]
    · ring
  convert (hasDerivAt_const x (2 : ℝ)).sub (hexp.mul hpoly) using 1
  · funext t
    simp [minorantQ']
  · simp only [minorantQ'']
    ring_nf

lemma minorantQ_zero : minorantQ 0 = 0 := by
  simp [minorantQ]

lemma minorantQ'_zero : minorantQ' 0 = 0 := by
  simp [minorantQ']

lemma minorantQ''_nonneg (x : ℝ) : 0 ≤ minorantQ'' x := by
  unfold minorantQ''
  positivity

lemma minorantQ''_continuous : Continuous minorantQ'' := by
  unfold minorantQ''
  exact (continuous_id.pow 2).mul (Real.continuous_exp.comp continuous_neg)

lemma minorantQ'_continuous : Continuous minorantQ' := by
  unfold minorantQ'
  continuity

lemma minorantQ'_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ minorantQ' x := by
  have hint : IntervalIntegrable minorantQ'' volume 0 x :=
    minorantQ''_continuous.continuousOn.intervalIntegrable_of_Icc hx
  have hsub : ∫ t in (0 : ℝ)..x, minorantQ'' t = minorantQ' x - minorantQ' 0 :=
    integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_minorantQ' t) hint
  rw [minorantQ'_zero, sub_zero] at hsub
  rw [← hsub]
  exact integral_nonneg_of_forall (μ := volume) hx fun t => minorantQ''_nonneg t

lemma minorantQ_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ minorantQ x := by
  have hint : IntervalIntegrable minorantQ' volume 0 x :=
    minorantQ'_continuous.continuousOn.intervalIntegrable_of_Icc hx
  have hsub : ∫ t in (0 : ℝ)..x, minorantQ' t = minorantQ x - minorantQ 0 :=
    integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_minorantQ t) hint
  rw [minorantQ_zero, sub_zero] at hsub
  rw [← hsub]
  exact integral_nonneg (μ := volume) hx fun t ht => minorantQ'_nonneg ht.1

/-- `(exp(-x) - 1 + x) (6 + 4x + x²) - x² (3 + x) = q(x)`. -/
lemma minorantQ_identity (x : ℝ) :
    (Real.exp (-x) - 1 + x) * (6 + 4 * x + x ^ 2) - x ^ 2 * (3 + x) = minorantQ x := by
  unfold minorantQ
  ring

/-- Curvature `(Q / z) exp((1 - s) / z)` of the Gaussian profile. -/
noncomputable def gaussCurvature (Q z s : ℝ) : ℝ :=
  (Q / z) * Real.exp ((1 - s) / z)

/-- Deleted jet `∫₀¹ (1 - t) φ(m + t v) dt`. -/
noncomputable def deletedJet (φ : ℝ → ℝ) (m v : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) * φ (m + t * v)

lemma integral_id_zero_one : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
    intro t _
    convert (hasDerivAt_sq t).div_const (2 : ℝ) using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.continuousOn.intervalIntegrable_of_Icc (by norm_num)
  have h := integral_eq_sub_of_hasDerivAt hderiv hint
  norm_num [h]

lemma integral_one_sub_zero_one : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.continuousOn.intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_sub hconst hid, intervalIntegral.integral_const, integral_id_zero_one]
  norm_num

lemma gaussCurvature_mono {Q z : ℝ} (hQ : 0 ≤ Q) (hz : 0 < z) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    gaussCurvature Q z s₂ ≤ gaussCurvature Q z s₁ := by
  unfold gaussCurvature
  have hdiv : (1 - s₂) / z ≤ (1 - s₁) / z := by
    rw [div_le_div_iff_of_pos_right hz]
    linarith
  exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp).mpr hdiv) (div_nonneg hQ hz.le)

/-- For a nonpositive step the curvature is at least its value at the node, so the jet is at
least half that value. -/
theorem deletedJet_gauss_of_nonpos {Q z m v : ℝ} (hQ : 0 < Q) (hz : 0 < z) (hv : v ≤ 0) :
    Q * Real.exp ((1 - m) / z) / (2 * z) ≤
      deletedJet (gaussCurvature Q z) m v := by
  have hmono : ∀ t ∈ Icc (0 : ℝ) 1, gaussCurvature Q z m ≤ gaussCurvature Q z (m + t * v) := by
    intro t ht
    have hstep : m + t * v ≤ m := by nlinarith [ht.1, ht.2, hv]
    exact gaussCurvature_mono (le_of_lt hQ) hz hstep
  have hconst : gaussCurvature Q z m * (1 / 2) ≤ deletedJet (gaussCurvature Q z) m v := by
    unfold deletedJet
    have hint : IntervalIntegrable (fun t : ℝ => (1 - t) * gaussCurvature Q z (m + t * v)) volume 0 1 := by
      have hcont : Continuous fun t : ℝ => (1 - t) * gaussCurvature Q z (m + t * v) := by
        unfold gaussCurvature
        continuity
      exact hcont.continuousOn.intervalIntegrable_of_Icc (by norm_num)
    have hbase : IntervalIntegrable (fun t : ℝ => (1 - t) * gaussCurvature Q z m) volume 0 1 := by
      have hcont : Continuous fun t : ℝ => (1 - t) * gaussCurvature Q z m := by
        unfold gaussCurvature
        continuity
      exact hcont.continuousOn.intervalIntegrable_of_Icc (by norm_num)
    have hcmp : ∫ t in (0 : ℝ)..1, (1 - t) * gaussCurvature Q z m ≤
        ∫ t in (0 : ℝ)..1, (1 - t) * gaussCurvature Q z (m + t * v) := by
      refine intervalIntegral.integral_mono_on (by norm_num) hbase hint fun t ht => ?_
      have hone : 0 ≤ 1 - t := by linarith [ht.2]
      exact mul_le_mul_of_nonneg_left (hmono t ⟨ht.1, ht.2⟩) hone
    have hfac : ∫ t in (0 : ℝ)..1, (1 - t) * gaussCurvature Q z m =
        gaussCurvature Q z m * (1 / 2) := by
      rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one]
      ring
    linarith
  have hcur : gaussCurvature Q z m = Q / z * Real.exp ((1 - m) / z) := rfl
  have hrewrite : Q * Real.exp ((1 - m) / z) / (2 * z) = gaussCurvature Q z m * (1 / 2) := by
    rw [hcur]
    ring
  linarith [hrewrite, hconst]

/-- Antiderivative of `(1 - t) exp(-a t)`. -/
noncomputable def expJetAntideriv (a t : ℝ) : ℝ :=
  Real.exp (-a * t) * (t / a - 1 / a + 1 / a ^ 2)

lemma hasDerivAt_expJetAntideriv {a t : ℝ} (ha : a ≠ 0) :
    HasDerivAt (expJetAntideriv a) ((1 - t) * Real.exp (-a * t)) t := by
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (-a * Real.exp (-a * t)) t := by
    convert (Real.hasDerivAt_exp (-a * t)).comp t ((hasDerivAt_id t).const_mul (-a)) using 1
    · funext s
      rfl
    · ring
  have hlin : HasDerivAt (fun s : ℝ => s / a - 1 / a + 1 / a ^ 2) (1 / a) t := by
    convert (((hasDerivAt_id t).div_const a).sub (hasDerivAt_const t (1 / a))).add
        (hasDerivAt_const t (1 / a ^ 2)) using 1
    · funext s
      rfl
    · ring
  convert hexp.mul hlin using 1
  · funext s
    rfl
  · field_simp [ha]
    ring

lemma integral_one_sub_exp {a : ℝ} (ha : a ≠ 0) :
    ∫ t in (0 : ℝ)..1, (1 - t) * Real.exp (-a * t) =
      (Real.exp (-a) - 1 + a) / a ^ 2 := by
  have hint : IntervalIntegrable (fun t : ℝ => (1 - t) * Real.exp (-a * t)) volume 0 1 := by
    have hcont : Continuous fun t : ℝ => (1 - t) * Real.exp (-a * t) :=
      (continuous_const.sub continuous_id).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact hcont.continuousOn.intervalIntegrable_of_Icc (by norm_num)
  have h := integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_expJetAntideriv ha) hint
  have h0 : expJetAntideriv a 0 = (1 - a) / a ^ 2 := by
    unfold expJetAntideriv
    simp [ha]
    field_simp [ha]
    ring
  have h1 : expJetAntideriv a 1 = Real.exp (-a) / a ^ 2 := by
    unfold expJetAntideriv
    field_simp [ha]
    ring
  rw [h0, h1] at h
  convert h using 1
  field_simp [ha]
  ring

/-- For a positive step the weighted exponential integral is the rational function of `q`. -/
theorem deletedJet_gauss_of_pos {Q z m v : ℝ} (hQ : 0 < Q) (hz : 0 < z) (hv : 0 < v) :
    Q * Real.exp ((1 - m) / z) * (3 * z + v) / (6 * z ^ 2 + 4 * z * v + v ^ 2) ≤
      deletedJet (gaussCurvature Q z) m v := by
  set a : ℝ := v / z
  have ha : 0 < a := div_pos hv hz
  have hcur : ∀ t, gaussCurvature Q z (m + t * v) =
      (Q / z) * Real.exp ((1 - m) / z) * Real.exp (-a * t) := by
    intro t
    unfold gaussCurvature a
    have : (1 - (m + t * v)) / z = (1 - m) / z + -(v / z) * t := by field_simp [hz.ne']; ring
    rw [this, Real.exp_add]
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ => (1 - t) * gaussCurvature Q z (m + t * v)) volume 0 1 := by
    have hcont : Continuous fun t : ℝ => (1 - t) * gaussCurvature Q z (m + t * v) := by
      unfold gaussCurvature
      continuity
    exact hcont.continuousOn.intervalIntegrable_of_Icc (by norm_num)
  have hpull : deletedJet (gaussCurvature Q z) m v =
      (Q / z) * Real.exp ((1 - m) / z) *
        ∫ t in (0 : ℝ)..1, (1 - t) * Real.exp (-a * t) := by
    unfold deletedJet
    have harr : ∀ t, (1 - t) * gaussCurvature Q z (m + t * v) =
        ((Q / z) * Real.exp ((1 - m) / z)) * ((1 - t) * Real.exp (-a * t)) := by
      intro t
      rw [hcur t]
      ring
    simp_rw [harr]
    rw [intervalIntegral.integral_const_mul]
  rw [hpull, integral_one_sub_exp ha.ne']
  have hq : 0 ≤ (Real.exp (-a) - 1 + a) * (6 + 4 * a + a ^ 2) - a ^ 2 * (3 + a) := by
    rw [minorantQ_identity]
    exact minorantQ_nonneg ha.le
  have hden : 0 < 6 + 4 * a + a ^ 2 := by nlinarith
  have hfrac : (3 + a) / (6 + 4 * a + a ^ 2) ≤ (Real.exp (-a) - 1 + a) / a ^ 2 := by
    have hcross : (3 + a) * a ^ 2 ≤ (Real.exp (-a) - 1 + a) * (6 + 4 * a + a ^ 2) := by
      linarith
    exact (div_le_div_iff₀ hden (pow_pos ha 2)).mpr hcross
  have hscale : (Q / z) * Real.exp ((1 - m) / z) * ((3 + a) / (6 + 4 * a + a ^ 2)) =
      Q * Real.exp ((1 - m) / z) * (3 * z + v) / (6 * z ^ 2 + 4 * z * v + v ^ 2) := by
    unfold a
    field_simp [hz.ne', ha.ne']
  have hpos : 0 ≤ (Q / z) * Real.exp ((1 - m) / z) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hfrac hpos
  linarith

end Hyperu.Minorant
