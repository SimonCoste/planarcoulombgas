module

public import Hyperu.Minorant.Profiles

@[expose] public section

/-! # Exact first-order Taylor remainder in the shell coordinate -/

open MeasureTheory intervalIntegral
open scoped Interval

namespace Hyperu.Minorant

/-- Divided remainder away from the node. Its product with `(s-m)²` is all
that is used at the node itself. -/
noncomputable def jetQuot (f : ℝ → ℝ) (m s : ℝ) : ℝ :=
  (f s - f m - (s-m) * deriv f m) / (s-m)^2

theorem jetQuot_identity (f : ℝ → ℝ) (m s : ℝ) :
    (s-m)^2 * jetQuot f m s = f s - f m - (s-m) * deriv f m := by
  by_cases h : s = m
  · simp [h]
  · unfold jetQuot
    field_simp [sub_ne_zero.mpr h]

/-- Integrate the derivative of `f(m+tv) + (1-t) v f'(m+tv)`.
This works for either sign of `v`, without reversing interval endpoints. -/
theorem jetQuot_eq_deletedJet {f g k : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (k x) x)
    (hk : Continuous k) {m v : ℝ} (hv : v ≠ 0) : jetQuot f m (m+v) = deletedJet k m v := by
  let a := fun t : ℝ => m + t*v
  let L := fun t : ℝ => f (a t) + (1-t)*v*g (a t)
  have ha (t : ℝ) : HasDerivAt a v t := by
    simpa [a] using ((hasDerivAt_id t).mul_const v).const_add m
  have hL (t : ℝ) : HasDerivAt L (v^2 * ((1-t)*k (a t))) t := by
    have h₀ : HasDerivAt (fun u : ℝ => (1-u)*v) (-v) t := by
      simpa using (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const v)
    convert ((hf (a t)).comp t (ha t)).add (h₀.mul ((hg (a t)).comp t (ha t))) using 1 <;>
      first | rfl | simp only [Function.comp_apply]; ring
  have hcont : Continuous fun t : ℝ => v^2 * ((1-t)*k (a t)) := by dsimp [a]; fun_prop
  have h := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) (fun t _ => hL t)
    (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  change v^2 * deletedJet k m v = L 1 - L 0 at h
  simp [L,a] at h
  unfold jetQuot
  rw [(hf m).deriv, add_sub_cancel_left]
  apply (div_eq_iff (pow_ne_zero _ hv)).mpr
  linarith only [h]

/-- A bound for the half-curvature gives a bound for the divided jet on the
whole joining segment. -/
theorem abs_deletedJet_le {k : ℝ → ℝ} (hk : Continuous k) {m v K : ℝ}
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, |k (m+t*v)| ≤ 2*K) :
    |deletedJet k m v| ≤ K := by
  have hg : Continuous fun t : ℝ => (1-t)*k (m+t*v) := by fun_prop
  have hG : Continuous fun t : ℝ => (1-t)*(2*K) := by fun_prop
  have hunit : ∫ t in (0 : ℝ)..1, (1-t)*(2*K) = K := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one]
    ring
  apply abs_le.mpr
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1) (by norm_num)
      (hG.neg.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun t ht => by
        have h := mul_le_mul_of_nonneg_left (abs_le.mp (hK t ht)).1 (sub_nonneg.mpr ht.2)
        simpa [mul_neg] using h)
    simpa [deletedJet, intervalIntegral.integral_neg, hunit] using h
  · refine (intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) (hg.intervalIntegrable _ _)
      (hG.intervalIntegrable _ _) (fun t ht => ?_)).trans_eq hunit
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hK t ht)).2 (sub_nonneg.mpr ht.2)

theorem gauss_jetQuot_eq {z m v : ℝ} (hz : 0 < z) (hv : v ≠ 0) :
    jetQuot (minorantGz z) m (m+v) = deletedJet (gaussCurvature (minorantQN 1) z) m v := by
  have he (x : ℝ) : HasDerivAt (fun s : ℝ => Real.exp ((1-s)/z))
      (Real.exp ((1-x)/z) * (-1/z)) x := by
    simpa using (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).div_const z).exp
  apply jetQuot_eq_deletedJet (g := fun x => -minorantQN 1 * Real.exp ((1-x)/z)) _ _ _ hv
  · intro x
    convert (he x).const_mul (minorantQN 1 * z) using 1
    · rfl
    · field_simp [hz.ne']
  · intro x
    convert (he x).const_mul (-minorantQN 1) using 1
    dsimp [gaussCurvature]
    ring
  · unfold gaussCurvature
    fun_prop

theorem gauss_jetQuot_nonneg {z m v : ℝ} (hz : 0 < z) :
    0 ≤ jetQuot (minorantGz z) m (m+v) := by
  by_cases h : v = 0
  · simp [h, jetQuot]
  rw [gauss_jetQuot_eq hz h]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  exact mul_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg (div_nonneg minorantQN_one_pos.le hz.le) (Real.exp_pos _).le)

end Hyperu.Minorant
