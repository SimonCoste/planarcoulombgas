module

public import Hyperu.Minorant.ExactPair
public import Hyperu.Minorant.ShellCover
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

/-! # Propagation from a double contact using the curvature of the smooth remainder -/

open Set
open scoped ContDiff
namespace Hyperu.Minorant

lemma radiusPoint_smoothAt {s : ℝ} (hs : 0 < s) : ContDiffAt ℝ ∞ radiusPoint s := by
  have f : radiusPoint = fun t => Real.sqrt (t / triB) • ofCoords 1 0 := by
    ext t i
    fin_cases i <;> simp [radiusPoint, ofCoords]
  rw [f]
  have hg : ContDiffAt ℝ ∞ (fun t : ℝ => Real.sqrt (t / triB)) s :=
    (Real.contDiffAt_sqrt (div_pos hs triB_pos).ne').comp s (contDiffAt_id.div_const triB)
  exact hg.smul (contDiffAt_const (c := ofCoords 1 0))

lemma J1_smoothAt (p : CoefficientPair) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ∞ (J1 p) s := by
  have h := (Complex.reCLM.contDiff.comp (F1 p).smooth').contDiffAt.comp s (radiusPoint_smoothAt hs)
  unfold J1 minorantJWeight
  apply ContDiffAt.mul _ h
  fun_prop

lemma J2_smoothAt (p : CoefficientPair) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ∞ (J2 p) s := by
  have h := (Complex.reCLM.contDiff.comp (F2 p).smooth').contDiffAt.comp s (radiusPoint_smoothAt hs)
  unfold J2 minorantJWeight
  apply ContDiffAt.mul _ h
  fun_prop

lemma minorantP_smooth : ContDiff ℝ ∞ minorantP := (sineProduct_temperate shellResidues).1

lemma minorantP_at_zero {m : ℝ} (hm : isMinorantZero m) :
    minorantP m = 0 ∧ deriv minorantP m = 0 := by
  rcases hm with ⟨a, ha, k, rfl⟩
  have hz : minorantP ((a : ℝ) + 36 * k) = 0 := by
    rw [minorantP_period, minorantP_residue a ha]
  refine ⟨hz, IsLocalMin.deriv_eq_zero ?_⟩
  apply IsMinOn.isLocalMin (s := Set.univ) _ Filter.univ_mem
  intro x _
  rw [hz]
  change 0 ≤ minorantP x
  unfold minorantP
  apply Finset.prod_nonneg
  intro i _
  exact sq_nonneg _

/-- Taylor at either endpoint, with the sharp `1/2` curvature prefactor. -/
lemma lower_of_jet_curvature {f : ℝ → ℝ} {m s K : ℝ} (hf : ContDiffOn ℝ 2 f (uIcc m s))
    (hd : DifferentiableAt ℝ f m) (h₀ : f m = 0) (h₁ : deriv f m = 0)
    (h₂ : ∀ t ∈ uIoo m s, -2 * K ≤ iteratedDeriv 2 f t) :
    -K * (s-m)^2 ≤ f s := by
  by_cases he : m = s
  · subst s; simp [h₀]
  obtain ⟨t, ht, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) he hf
  have hu := uniqueDiffOn_uIcc he m left_mem_uIcc
  have hder : derivWithin f (uIcc m s) m = 0 :=
    (hd.derivWithin hu).trans h₁
  have hp : taylorWithinEval f 1 (uIcc m s) m s = 0 := by
    simp [taylorWithinEval_succ, iteratedDerivWithin_one, hder, h₀]
  rw [hp, sub_zero] at h
  norm_num at h
  nlinarith only [h, mul_le_mul_of_nonneg_right (h₂ t ht) (sq_nonneg (s-m))]

noncomputable def lowerDefect (p : CoefficientPair) (z s : ℝ) :=
  minorantGz z s - J1 p s - (3/500) * minorantP s

noncomputable def upperDefect (p : CoefficientPair) (s : ℝ) :=
  J2 p s - (3/500) * minorantP s

lemma lowerDefect_smoothAt (p : CoefficientPair) (z : ℝ) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ∞ (lowerDefect p z) s := by
  have h₁ := J1_smoothAt p hs
  have h₂ := minorantP_smooth.contDiffAt (x := s)
  unfold lowerDefect minorantGz
  fun_prop

lemma upperDefect_smoothAt (p : CoefficientPair) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ∞ (upperDefect p) s := by
  have h₁ := J2_smoothAt p hs
  have h₂ := minorantP_smooth.contDiffAt (x := s)
  unfold upperDefect
  fun_prop

theorem defect_lower_bounds (p : CoefficientPair) {z s K : ℝ} (hj : MatchesJets p z)
    {n : ℕ} (hn : n ∈ shellN) (hnz : isMinorantZero n) (hs : 0 < s)
    (ha : ∀ t ∈ uIoo (n : ℝ) s, -2 * K ≤ iteratedDeriv 2 (lowerDefect p z) t)
    (hb : ∀ t ∈ uIoo (n : ℝ) s, -2 * K ≤ iteratedDeriv 2 (upperDefect p) t) :
    J1 p s ≤ minorantGz z s - (3/500) * minorantP s + K * (s-n)^2 ∧
      (3/500) * minorantP s - K * (s-n)^2 ≤ J2 p s := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn.1
  have hpos {t : ℝ} (ht : t ∈ uIcc (n : ℝ) s) : 0 < t := (lt_min hn' hs).trans_le ht.1
  obtain ⟨hz, hdz⟩ := minorantP_at_zero hnz
  have hG : DifferentiableAt ℝ (minorantGz z) n := by unfold minorantGz; fun_prop
  have h₁ := (J1_smoothAt p hn').differentiableAt (by decide)
  have h₂ := (J2_smoothAt p hn').differentiableAt (by decide)
  have hP := minorantP_smooth.differentiable (by decide) (n : ℝ)
  have hC := hP.const_mul (3/500)
  have hdC : deriv (fun s => (3/500 : ℝ) * minorantP s) n = 0 := by
    rw [deriv_const_mul _ hP, hdz, mul_zero]
  have hA := lower_of_jet_curvature (f := lowerDefect p z) (m := (n : ℝ)) (s := s)
    (fun t ht => ((lowerDefect_smoothAt p z (hpos ht)).of_le (by decide)).contDiffWithinAt)
    ((hG.sub h₁).sub hC) (by simp [lowerDefect, hj.value₁ n hn, hz])
    (by
      have h := ((hG.hasDerivAt.sub h₁.hasDerivAt).sub hC.hasDerivAt).deriv
      rw [show lowerDefect p z = (minorantGz z - J1 p) - (fun y => (3/500 : ℝ) * minorantP y) from rfl]
      simpa only [hj.slope₁ n hn, hdC, sub_self] using h) ha
  have hB := lower_of_jet_curvature (f := upperDefect p) (m := (n : ℝ)) (s := s)
    (fun t ht => ((upperDefect_smoothAt p (hpos ht)).of_le (by decide)).contDiffWithinAt)
    (h₂.sub hC) (by simp [upperDefect, hj.value₂ n hn, hz])
    (by unfold upperDefect; rw [deriv_fun_sub h₂ hC, hj.slope₂ n hn, hdC, sub_zero]) hb
  unfold lowerDefect at hA
  unfold upperDefect at hB
  constructor <;> linarith

end Hyperu.Minorant
