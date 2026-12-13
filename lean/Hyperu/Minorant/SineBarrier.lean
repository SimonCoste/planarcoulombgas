module

public import Hyperu.Minorant.QIdentity
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Log-concavity of the normalized sine product.

On each open half-gap the ratio `P(s) / (s - m)²` is log-concave, so its
smallest value is the smaller of the nodal constant `Q_m` and the value at the
midpoint.
-/

open Set
open scoped Real

namespace Hyperu.Minorant

lemma sin_le_id {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hmem : x ∈ Icc 0 x := ⟨hx, le_rfl⟩
  have h := image_le_of_deriv_right_le_deriv_boundary
    (f := Real.sin) (f' := Real.cos) (a := 0) (b := x)
    (B := id) (B' := fun _ => (1 : ℝ))
    Real.continuous_sin.continuousOn
    (fun t _ => (Real.hasDerivAt_sin t).hasDerivWithinAt)
    (by simp)
    continuous_id.continuousOn
    (fun t _ => (hasDerivAt_id t).hasDerivWithinAt)
    (fun t _ => by simpa using Real.cos_le_one t)
  exact h hmem

/-- Second derivative of `log (sin x / x)` on `(0, π)`. -/
lemma log_sinc_second {x : ℝ} (hx : 0 < x) (hxπ : x < Real.pi) :
    -1 / Real.sin x ^ 2 + 1 / x ^ 2 ≤ 0 := by
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx hxπ
  have hsin_le : Real.sin x ≤ x := sin_le_id hx.le
  have hsq : Real.sin x ^ 2 ≤ x ^ 2 := by
    have := mul_self_le_mul_self hsin.le hsin_le
    simpa [pow_two] using this
  have hsub : Real.sin x ^ 2 - x ^ 2 ≤ 0 := by linarith
  have hden : 0 < x ^ 2 * Real.sin x ^ 2 := by positivity
  have hquot : (Real.sin x ^ 2 - x ^ 2) / (x ^ 2 * Real.sin x ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hsub hden.le
  have hrewrite : 1 / x ^ 2 - 1 / Real.sin x ^ 2 =
      (Real.sin x ^ 2 - x ^ 2) / (x ^ 2 * Real.sin x ^ 2) := by
    field_simp [hx.ne', hsin.ne']
  have hgoal : -1 / Real.sin x ^ 2 + 1 / x ^ 2 = 1 / x ^ 2 - 1 / Real.sin x ^ 2 := by ring
  rw [hgoal, hrewrite]
  exact hquot

/-- The local factor of `P(s)/(s-m)²` is log-concave on `(0, π/κ)`. -/
theorem sinc_factor_concave_deriv {u : ℝ} (hu : 0 < u)
    (huπ : minorantKappa * u < Real.pi) :
    -minorantKappa ^ 2 / Real.sin (minorantKappa * u) ^ 2 + 1 / u ^ 2 ≤ 0 := by
  set x : ℝ := minorantKappa * u
  have hκ : 0 < minorantKappa := by unfold minorantKappa; positivity
  have hx : 0 < x := mul_pos hκ hu
  have hsec := log_sinc_second hx huπ
  have hmul := mul_le_mul_of_nonneg_left hsec (sq_nonneg minorantKappa)
  have hrewrite : minorantKappa ^ 2 * (-1 / Real.sin x ^ 2 + 1 / x ^ 2) =
      -minorantKappa ^ 2 / Real.sin x ^ 2 + 1 / u ^ 2 := by
    dsimp [x]
    field_simp [hu.ne', hκ.ne']
  linarith

lemma kappa_pos : 0 < minorantKappa := by
  unfold minorantKappa
  positivity

lemma hasDerivAt_angle (c s : ℝ) :
    HasDerivAt (fun t : ℝ => minorantKappa * (t - c)) minorantKappa s := by
  simpa using ((hasDerivAt_id s).sub_const c).const_mul minorantKappa

lemma hasDerivAt_sin_angle (c s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (minorantKappa * (t - c)))
      (minorantKappa * Real.cos (minorantKappa * (s - c))) s := by
  convert (Real.hasDerivAt_sin (minorantKappa * (s - c))).comp s (hasDerivAt_angle c s) using 1
  funext t
  congr 1
  ring

lemma hasDerivAt_cos_angle (c s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (minorantKappa * (t - c)))
      (-minorantKappa * Real.sin (minorantKappa * (s - c))) s := by
  convert (Real.hasDerivAt_cos (minorantKappa * (s - c))).comp s (hasDerivAt_angle c s) using 1
  funext t
  congr 1
  ring

lemma hasDerivAt_sin_sq (c s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (minorantKappa * (t - c)) ^ 2)
      (2 * Real.sin (minorantKappa * (s - c)) * Real.cos (minorantKappa * (s - c)) *
        minorantKappa) s := by
  convert (hasDerivAt_sin_angle c s).pow 2 using 1
  ring

/-- Logarithmic derivative of one squared sine factor. -/
lemma hasDerivAt_log_sin_sq {c s : ℝ} (hs : Real.sin (minorantKappa * (s - c)) ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log (Real.sin (minorantKappa * (t - c)) ^ 2))
      (2 * minorantKappa * Real.cos (minorantKappa * (s - c)) /
        Real.sin (minorantKappa * (s - c))) s := by
  have hsq : Real.sin (minorantKappa * (s - c)) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  convert ((Real.hasDerivAt_log hsq).comp s (hasDerivAt_sin_sq c s)) using 1
  · funext t
    congr 1
  · have harg : minorantKappa * s - minorantKappa * c = minorantKappa * (s - c) := by ring
    have hsin : Real.sin (minorantKappa * s - minorantKappa * c) ≠ 0 := by
      rw [harg]
      exact hs
    field_simp [hsin]

/-- Derivative of that logarithmic derivative. -/
lemma hasDerivAt_log_sin_sq' {c s : ℝ} (hs : Real.sin (minorantKappa * (s - c)) ≠ 0) :
    HasDerivAt (fun t : ℝ => 2 * minorantKappa * Real.cos (minorantKappa * (t - c)) /
        Real.sin (minorantKappa * (t - c)))
      (-(2 * minorantKappa ^ 2) / Real.sin (minorantKappa * (s - c)) ^ 2) s := by
  have hsin := hasDerivAt_sin_angle c s
  have hcos := hasDerivAt_cos_angle c s
  convert (hcos.div hsin hs).const_mul (2 * minorantKappa) using 1
  · funext t
    simp only [Pi.div_apply]
    ring
  · have hpyth : Real.sin (minorantKappa * (s - c)) ^ 2 +
        Real.cos (minorantKappa * (s - c)) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hnum : -minorantKappa * Real.sin (minorantKappa * (s - c)) *
          Real.sin (minorantKappa * (s - c)) -
        Real.cos (minorantKappa * (s - c)) *
          (minorantKappa * Real.cos (minorantKappa * (s - c))) =
        -minorantKappa * (Real.sin (minorantKappa * (s - c)) ^ 2 +
          Real.cos (minorantKappa * (s - c)) ^ 2) := by ring
    rw [hnum, hpyth]
    field_simp [hs]

lemma log_sin_sq_second_nonpos {c s : ℝ} (hs : Real.sin (minorantKappa * (s - c)) ≠ 0) :
    -(2 * minorantKappa ^ 2) / Real.sin (minorantKappa * (s - c)) ^ 2 ≤ 0 := by
  have hden : 0 < Real.sin (minorantKappa * (s - c)) ^ 2 := by positivity
  have hnum : -(2 * minorantKappa ^ 2) ≤ 0 := by
    have : 0 ≤ minorantKappa ^ 2 := sq_nonneg _
    linarith
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

/-- A concave function on a segment stays above the lower endpoint value. -/
lemma concaveOn_Icc_min {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ConcaveOn ℝ (Icc a b) f) {x : ℝ} (hx : x ∈ Icc a b) :
    min (f a) (f b) ≤ f x := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · have hx' : x = a := by
      rcases hx with ⟨hxa, hxb⟩
      linarith
    simp [hx']
  obtain ⟨hxa, hxb⟩ := hx
  set t : ℝ := (x - a) / (b - a)
  have hden : 0 < b - a := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxa) hden.le
  have ht1 : t ≤ 1 := by
    rw [div_le_one₀ hden]
    linarith
  have h1t : 0 ≤ 1 - t := by linarith
  have hxeq : (1 - t) * a + t * b = x := by
    have hlin : (1 - t) * a + t * b = a + t * (b - a) := by ring
    rw [hlin]
    have htmul : t * (b - a) = x - a := by
      unfold t
      exact div_mul_cancel₀ (x - a) hden.ne'
    rw [htmul]
    ring
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hcomb := hf.2 ha hb h1t ht0 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, hxeq] at hcomb
  have hmin : min (f a) (f b) ≤ (1 - t) * f a + t * f b := by
    have hleft : (1 - t) * min (f a) (f b) ≤ (1 - t) * f a :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) h1t
    have hright : t * min (f a) (f b) ≤ t * f b :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
    calc
      min (f a) (f b) = (1 - t) * min (f a) (f b) + t * min (f a) (f b) := by ring
      _ ≤ (1 - t) * f a + t * f b := add_le_add hleft hright
  exact hmin.trans hcomb

/-- `log sin²(κ(s - c))` is concave wherever the sine does not vanish. -/
lemma logSinSq_concave {c a b : ℝ} (hsin : ∀ s ∈ Icc a b, Real.sin (minorantKappa * (s - c)) ≠ 0) :
    ConcaveOn ℝ (Icc a b)
      (fun s : ℝ => Real.log (Real.sin (minorantKappa * (s - c)) ^ 2)) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b)
    (f' := fun s => 2 * minorantKappa * Real.cos (minorantKappa * (s - c)) /
      Real.sin (minorantKappa * (s - c)))
    (f'' := fun s => -(2 * minorantKappa ^ 2) / Real.sin (minorantKappa * (s - c)) ^ 2)
    ?_ ?_ ?_ ?_
  · refine ContinuousOn.log ?_ ?_
    · exact ((Real.continuous_sin.comp (continuous_const.mul (continuous_id.sub continuous_const))).pow
        2).continuousOn
    · intro s hs
      exact pow_ne_zero 2 (hsin s hs)
  · intro s hs
    have hs' : s ∈ Icc a b := interior_subset hs
    exact (hasDerivAt_log_sin_sq (hsin s hs')).hasDerivWithinAt (s := interior (Icc a b))
  · intro s hs
    have hs' : s ∈ Icc a b := interior_subset hs
    exact (hasDerivAt_log_sin_sq' (hsin s hs')).hasDerivWithinAt (s := interior (Icc a b))
  · intro s hs
    have hs' : s ∈ Icc a b := interior_subset hs
    exact log_sin_sq_second_nonpos (hsin s hs')

/-- Second derivative of `log((s - m)²)`. -/
lemma hasDerivAt_log_sq_shift {m s : ℝ} (hs : s ≠ m) :
    HasDerivAt (fun t : ℝ => Real.log ((t - m) ^ 2)) (2 / (s - m)) s := by
  have hne : s - m ≠ 0 := sub_ne_zero.mpr hs
  have hsq : (s - m) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hpow : HasDerivAt (fun t : ℝ => (t - m) ^ 2) (2 * (s - m)) s := by
    convert ((hasDerivAt_id s).sub_const m).pow 2 using 1
    · funext t
      simp [pow_two, id]
    · simp [id]
  convert ((Real.hasDerivAt_log hsq).comp s hpow) using 1
  · funext t
    rfl
  · field_simp [hne]

/-- Derivative of `2 / (t - m)`. -/
lemma hasDerivAt_two_div {m s : ℝ} (hs : s ≠ m) :
    HasDerivAt (fun t : ℝ => (2 : ℝ) / (t - m)) (-(2 : ℝ) / (s - m) ^ 2) s := by
  have hlin : HasDerivAt (fun t : ℝ => t - m) 1 s := by
    simpa using (hasDerivAt_id s).sub_const m
  convert (hlin.inv (sub_ne_zero.mpr hs)).const_mul 2 using 1
  · funext t
    simp [div_eq_mul_inv]
  · field_simp [sub_ne_zero.mpr hs]

/-- `log(sin(κ(s-m))²) - log((s-m)²)` is the logarithm of the squared sinc factor. -/
lemma sinc_log_second_nonpos {m s : ℝ} (hs : m < s)
    (hsπ : minorantKappa * (s - m) < Real.pi) :
    -(2 * minorantKappa ^ 2) / Real.sin (minorantKappa * (s - m)) ^ 2 -
        (-2 / (s - m) ^ 2) ≤ 0 := by
  have hu : 0 < s - m := sub_pos.mpr hs
  have hsec := sinc_factor_concave_deriv hu hsπ
  have hrewrite : -(2 * minorantKappa ^ 2) / Real.sin (minorantKappa * (s - m)) ^ 2 +
      2 / (s - m) ^ 2 = 2 * (-minorantKappa ^ 2 / Real.sin (minorantKappa * (s - m)) ^ 2 +
        1 / (s - m) ^ 2) := by ring
  have hgoal : -(2 * minorantKappa ^ 2) / Real.sin (minorantKappa * (s - m)) ^ 2 -
      (-2 / (s - m) ^ 2) = -(2 * minorantKappa ^ 2) /
        Real.sin (minorantKappa * (s - m)) ^ 2 + 2 / (s - m) ^ 2 := by ring
  linarith

/-- The squared sinc factor is log-concave on a segment to the right of its node. -/
lemma sincLog_concave {m a b : ℝ}
    (hright : ∀ s ∈ Icc a b, m < s)
    (hsin : ∀ s ∈ Icc a b, Real.sin (minorantKappa * (s - m)) ≠ 0)
    (hsπ : ∀ s ∈ Icc a b, minorantKappa * (s - m) < Real.pi) :
    ConcaveOn ℝ (Icc a b) (fun s : ℝ =>
      Real.log (Real.sin (minorantKappa * (s - m)) ^ 2) - Real.log ((s - m) ^ 2)) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b)
    (f' := fun s => 2 * minorantKappa * Real.cos (minorantKappa * (s - m)) /
        Real.sin (minorantKappa * (s - m)) - 2 / (s - m))
    (f'' := fun s => -(2 * minorantKappa ^ 2) / Real.sin (minorantKappa * (s - m)) ^ 2 -
        (-(2 : ℝ) / (s - m) ^ 2))
    ?_ ?_ ?_ ?_
  · refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.log ?_ ?_
      · exact ((Real.continuous_sin.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).pow 2).continuousOn
      · intro s hs
        exact pow_ne_zero 2 (hsin s hs)
    · refine ContinuousOn.log ?_ ?_
      · exact ((continuous_id.sub continuous_const).pow 2).continuousOn
      · intro s hs
        exact pow_ne_zero 2 (sub_ne_zero.mpr (hright s hs).ne')
  · intro s hs
    have hs' : s ∈ Icc a b := interior_subset hs
    exact ((hasDerivAt_log_sin_sq (hsin s hs')).sub
      (hasDerivAt_log_sq_shift (hright s hs').ne')).hasDerivWithinAt (s := interior (Icc a b))
  · intro s hs
    have hs' : s ∈ Icc a b := interior_subset hs
    exact ((hasDerivAt_log_sin_sq' (hsin s hs')).sub
      (hasDerivAt_two_div (hright s hs').ne')).hasDerivWithinAt (s := interior (Icc a b))
  · intro s hs
    have hs' : s ∈ Icc a b := interior_subset hs
    exact sinc_log_second_nonpos (hright s hs') (hsπ s hs')

/-- The same second derivative is nonpositive to the left of the node. -/
lemma sinc_log_second_nonpos_left {m s : ℝ} (hs : s < m)
    (hsπ : minorantKappa * (m - s) < Real.pi) :
    -(2 * minorantKappa ^ 2) / Real.sin (minorantKappa * (s - m)) ^ 2 -
        (-2 / (s - m) ^ 2) ≤ 0 := by
  have hsin : Real.sin (minorantKappa * (s - m)) ^ 2 =
      Real.sin (minorantKappa * (m - s)) ^ 2 := by
    rw [show minorantKappa * (s - m) = -(minorantKappa * (m - s)) by ring,
      Real.sin_neg, neg_sq]
  have hsq : (s - m) ^ 2 = (m - s) ^ 2 := by ring
  rw [hsin, hsq]
  have hπ : minorantKappa * (m - s - 0) < Real.pi := by simpa using hsπ
  simpa using sinc_log_second_nonpos (m := 0) (s := m - s) (sub_pos.mpr hs) hπ

/-- The squared sinc factor is log-concave on a segment to the left of its node. -/
lemma sincLog_concave_left {m a b : ℝ}
    (hleft : ∀ s ∈ Icc a b, s < m)
    (hsin : ∀ s ∈ Icc a b, Real.sin (minorantKappa * (s - m)) ≠ 0)
    (hsπ : ∀ s ∈ Icc a b, minorantKappa * (m - s) < Real.pi) :
    ConcaveOn ℝ (Icc a b) (fun s : ℝ =>
      Real.log (Real.sin (minorantKappa * (s - m)) ^ 2) - Real.log ((s - m) ^ 2)) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b)
    (f' := fun s => 2 * minorantKappa * Real.cos (minorantKappa * (s - m)) /
        Real.sin (minorantKappa * (s - m)) - 2 / (s - m))
    (f'' := fun s => -(2 * minorantKappa ^ 2) / Real.sin (minorantKappa * (s - m)) ^ 2 -
        (-(2 : ℝ) / (s - m) ^ 2))
    ?_ ?_ ?_ ?_
  · refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.log ?_ ?_
      · exact ((Real.continuous_sin.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).pow 2).continuousOn
      · intro s hs
        exact pow_ne_zero 2 (hsin s hs)
    · refine ContinuousOn.log ?_ ?_
      · exact ((continuous_id.sub continuous_const).pow 2).continuousOn
      · intro s hs
        exact pow_ne_zero 2 (sub_ne_zero.mpr (hleft s hs).ne)
  · intro s hs
    have hs' : s ∈ Icc a b := interior_subset hs
    exact ((hasDerivAt_log_sin_sq (hsin s hs')).sub
      (hasDerivAt_log_sq_shift (hleft s hs').ne)).hasDerivWithinAt (s := interior (Icc a b))
  · intro s hs
    have hs' : s ∈ Icc a b := interior_subset hs
    exact ((hasDerivAt_log_sin_sq' (hsin s hs')).sub
      (hasDerivAt_two_div (hleft s hs').ne)).hasDerivWithinAt (s := interior (Icc a b))
  · intro s hs
    have hs' : s ∈ Icc a b := interior_subset hs
    exact sinc_log_second_nonpos_left (hleft s hs') (hsπ s hs')

end Hyperu.Minorant
