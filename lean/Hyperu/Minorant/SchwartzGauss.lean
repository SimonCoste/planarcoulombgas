module

public import Hyperu.Minorant.Gaussian
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

@[expose] public section

/-!
# The Gaussian belongs to the Schwartz class.
-/

open scoped RealInnerProductSpace SchwartzMap ContDiff Topology
open Real Filter Set

namespace Hyperu.Minorant

lemma contDiff_normSq : ContDiff ℝ ω (fun x : Plane => ‖x‖ ^ 2) := by
  simpa [real_inner_self_eq_norm_sq] using (ContDiff.inner ℝ contDiff_id contDiff_id)

lemma contDiff_phase {c : ℝ} : ContDiff ℝ ω (fun x : Plane => -c * ‖x‖ ^ 2) :=
  (contDiff_const (c := -c)).smul contDiff_normSq

lemma contDiff_realGauss {c : ℝ} :
    ContDiff ℝ ∞ (fun x : Plane => Real.exp (-c * ‖x‖ ^ 2)) :=
  (contDiff_exp.comp (contDiff_phase (c := c))).of_le (le_top : ∞ ≤ ω)

/-- The derivative of `‖·‖²` is the linear map `2 • innerSL`. -/
lemma fderiv_normSq :
    fderiv ℝ (fun y : Plane => ‖y‖ ^ 2) = (2 • innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ) :=
  fderiv_norm_sq

lemma norm_iteratedFDeriv_exp (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n Real.exp t‖ = Real.exp t := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_exp]
  simp

/-- Derivatives of `‖·‖²` of order at least three vanish. -/
lemma iteratedFDeriv_normSq_of_ge_three {n : ℕ} (hn : 3 ≤ n) (x : Plane) :
    iteratedFDeriv ℝ n (fun y : Plane => ‖y‖ ^ 2) x = 0 := by
  let f : Plane → ℝ := fun y => ‖y‖ ^ 2
  let L : Plane →L[ℝ] Plane →L[ℝ] ℝ := 2 • innerSL ℝ
  have hf : fderiv ℝ f = (⇑L) := by simpa [f, L] using fderiv_normSq
  have h1 : ‖iteratedFDeriv ℝ n f x‖ =
      ‖iteratedFDeriv ℝ (n - 1) (fderiv ℝ f) x‖ := by
    have hk : n - 1 + 1 = n := by omega
    have h := (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (n := n - 1) (x := x)).symm
    rwa [hk] at h
  have h2 : ‖iteratedFDeriv ℝ (n - 1) (⇑L) x‖ =
      ‖iteratedFDeriv ℝ (n - 2) (fderiv ℝ (⇑L)) x‖ := by
    have hk : n - 2 + 1 = n - 1 := by omega
    have h := (norm_iteratedFDeriv_fderiv (𝕜 := ℝ)
      (f := (⇑L : Plane → Plane →L[ℝ] ℝ)) (n := n - 2) (x := x)).symm
    rwa [hk] at h
  have hconst : fderiv ℝ (⇑L) = fun _ => L :=
    funext fun y => L.fderiv (x := y)
  have hzero : iteratedFDeriv ℝ (n - 2) (fun _ : Plane => L) = 0 :=
    iteratedFDeriv_const_of_ne (by omega : n - 2 ≠ 0) L
  have hnorm : ‖iteratedFDeriv ℝ n f x‖ = 0 := by
    calc
      ‖iteratedFDeriv ℝ n f x‖ = ‖iteratedFDeriv ℝ (n - 1) (fderiv ℝ f) x‖ := h1
      _ = ‖iteratedFDeriv ℝ (n - 1) (⇑L) x‖ := by rw [hf]
      _ = ‖iteratedFDeriv ℝ (n - 2) (fderiv ℝ (⇑L)) x‖ := h2
      _ = ‖iteratedFDeriv ℝ (n - 2) (fun _ => L) x‖ := by rw [hconst]
      _ = 0 := by rw [hzero]; simp
  exact norm_eq_zero.mp hnorm

lemma norm_second_deriv_normSq (x : Plane) :
    ‖iteratedFDeriv ℝ 2 (fun y : Plane => ‖y‖ ^ 2) x‖ ≤ 2 := by
  have hderiv := (norm_iteratedFDeriv_fderiv (𝕜 := ℝ)
    (f := fun y : Plane => ‖y‖ ^ 2) (n := 1) (x := x)).symm
  rw [hderiv, fderiv_normSq, norm_iteratedFDeriv_one]
  have hf : fderiv ℝ (⇑(2 • innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ)) x =
      (2 • innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ) :=
    ContinuousLinearMap.fderiv (x := x) _
  rw [hf]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  rw [smul_apply, ← Nat.cast_smul_eq_nsmul ℝ 2, norm_smul, Real.norm_eq_abs,
    innerSL_apply_norm, Nat.cast_ofNat, abs_of_nonneg (a := (2 : ℝ)) (by norm_num)]

lemma norm_iteratedFDeriv_normSq_le {n : ℕ} (hn : 1 ≤ n) (x : Plane) :
    ‖iteratedFDeriv ℝ n (fun y : Plane => ‖y‖ ^ 2) x‖ ≤ 2 * (1 + ‖x‖) ^ n := by
  by_cases h3 : 3 ≤ n
  · rw [iteratedFDeriv_normSq_of_ge_three h3]
    simp
    positivity
  · have hn2 : n = 1 ∨ n = 2 := by omega
    rcases hn2 with rfl | rfl
    · rw [norm_iteratedFDeriv_one, fderiv_norm_sq_apply, ← Nat.cast_smul_eq_nsmul ℝ 2,
        norm_smul, Real.norm_eq_abs, innerSL_apply_norm,
        Nat.cast_ofNat, abs_of_nonneg (a := (2 : ℝ)) (by norm_num)]
      nlinarith [norm_nonneg x]
    · exact (norm_second_deriv_normSq x).trans (by nlinarith [norm_nonneg x])

lemma norm_iteratedFDeriv_phase {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) (x : Plane) :
    ‖iteratedFDeriv ℝ n (fun y : Plane => -c * ‖y‖ ^ 2) x‖ ≤
      (2 * c * (1 + ‖x‖) + 2) ^ n := by
  have hfun : (fun y : Plane => -c * ‖y‖ ^ 2) = (-c) • fun y : Plane => ‖y‖ ^ 2 := by
    ext y
    simp [smul_eq_mul]
  have hsmul := iteratedFDeriv_const_smul_apply (a := -c) (i := n)
    (f := fun y : Plane => ‖y‖ ^ 2) (x := x)
    (contDiff_normSq.contDiffAt.of_le (le_top : (n : ℕ∞ω) ≤ ω))
  rw [hfun, hsmul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hc]
  by_cases h3 : 3 ≤ n
  · rw [iteratedFDeriv_normSq_of_ge_three h3]
    simp
    positivity
  · have hn2 : n = 1 ∨ n = 2 := by omega
    rcases hn2 with rfl | rfl
    · rw [norm_iteratedFDeriv_one, fderiv_norm_sq_apply, ← Nat.cast_smul_eq_nsmul ℝ 2,
        norm_smul, Real.norm_eq_abs, innerSL_apply_norm,
        Nat.cast_ofNat, abs_of_nonneg (a := (2 : ℝ)) (by norm_num)]
      nlinarith [norm_nonneg x, hc]
    · have hle : c * ‖iteratedFDeriv ℝ 2 (fun y : Plane => ‖y‖ ^ 2) x‖ ≤ 2 * c := by
        have := norm_second_deriv_normSq x
        nlinarith
      have hsq : 2 * c ≤ (2 * c + 2) ^ 2 := by nlinarith
      have hgrow : 2 * c + 2 ≤ 2 * c * (1 + ‖x‖) + 2 := by nlinarith [norm_nonneg x, hc]
      have hpow := pow_le_pow_left₀ (by nlinarith [hc]) hgrow 2
      exact hle.trans (hsq.trans hpow)

lemma norm_iteratedFDeriv_realGauss {c : ℝ} (hc : 0 < c) (n : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ n (fun y : Plane => Real.exp (-c * ‖y‖ ^ 2)) x‖ ≤
      n.factorial * Real.exp (-c * ‖x‖ ^ 2) * (2 * c * (1 + ‖x‖) + 2) ^ n := by
  let φ : Plane → ℝ := fun y => -c * ‖y‖ ^ 2
  have hcomp : (fun y : Plane => Real.exp (-c * ‖y‖ ^ 2)) = Real.exp ∘ φ := rfl
  rw [hcomp]
  by_cases hn : n = 0
  · subst hn
    simp [φ, norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · let D : ℝ := 2 * c * (1 + ‖x‖) + 2
    have hbound := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := n) (N := ω)
      (g := Real.exp) (f := φ) contDiff_exp (contDiff_phase (c := c)) le_top x
      (C := Real.exp (φ x)) (D := D)
      (fun i _ => (norm_iteratedFDeriv_exp i (φ x)).le)
      (fun i hi1 _ => norm_iteratedFDeriv_phase hc.le hi1 x)
    simpa [φ, D, mul_assoc] using hbound

/-- `r^p (1+r)^q exp(-c r²)` is bounded for `r ≥ 0`. -/
lemma poly_gauss_bounded {c : ℝ} (hc : 0 < c) (p q : ℕ) :
    ∃ C, ∀ r : ℝ, 0 ≤ r → r ^ p * (1 + r) ^ q * Real.exp (-c * r ^ 2) ≤ C := by
  let ψ : ℝ → ℝ := fun r => |r| ^ p * (1 + |r|) ^ q * Real.exp (-c * r ^ 2)
  have hle : ∀ r : ℝ, ψ r ≤ 2 ^ q * (|r| ^ p * Real.exp (-c * r ^ 2) +
      |r| ^ (p + q) * Real.exp (-c * r ^ 2)) := by
    intro r
    have hsum : (1 + |r|) ^ q ≤ 2 ^ q * (1 + |r| ^ q) := by
      have hmax : 1 + |r| ≤ 2 * max (1 : ℝ) |r| := by
        by_cases hr : (1 : ℝ) ≤ |r|
        · rw [max_eq_right hr]
          nlinarith
        · push Not at hr
          rw [max_eq_left hr.le]
          nlinarith [abs_nonneg r]
      have hpow := pow_le_pow_left₀ (by linarith [abs_nonneg r]) hmax q
      rw [mul_pow] at hpow
      have hmaxpow : (max (1 : ℝ) |r|) ^ q ≤ 1 + |r| ^ q := by
        by_cases hr : (1 : ℝ) ≤ |r|
        · rw [max_eq_right hr]
          exact le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ 1)
        · push Not at hr
          rw [max_eq_left hr.le, one_pow]
          exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg r) q)
      exact hpow.trans (mul_le_mul_of_nonneg_left hmaxpow (by positivity))
    calc
      ψ r = |r| ^ p * (1 + |r|) ^ q * Real.exp (-c * r ^ 2) := rfl
      _ ≤ |r| ^ p * (2 ^ q * (1 + |r| ^ q)) * Real.exp (-c * r ^ 2) := by gcongr
      _ = 2 ^ q * (|r| ^ p * Real.exp (-c * r ^ 2) +
          |r| ^ (p + q) * Real.exp (-c * r ^ 2)) := by
        rw [pow_add]
        ring
  have htend : Tendsto ψ (cocompact ℝ) (𝓝 0) := by
    have h1 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hc (p : ℝ)
    have h2 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hc ((p + q : ℕ) : ℝ)
    simp only [Real.rpow_natCast] at h1 h2
    have hsum : Tendsto (fun r : ℝ => |r| ^ p * Real.exp (-c * r ^ 2) +
        |r| ^ (p + q) * Real.exp (-c * r ^ 2)) (cocompact ℝ) (𝓝 0) := by
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hsum.const_mul (2 ^ q)) ?_ ?_
    · filter_upwards with r
      unfold ψ
      positivity
    · filter_upwards with r
      simpa [neg_mul] using hle r
  have hev : ∀ᶠ r in cocompact ℝ, ψ r ≤ 1 := by
    filter_upwards [htend.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with r hr
    have hdist : dist (ψ r) 0 < 1 := Metric.mem_ball.mp hr
    rw [Real.dist_eq, sub_zero] at hdist
    have hnn : 0 ≤ ψ r := by unfold ψ; positivity
    exact le_of_lt ((le_abs_self _).trans_lt hdist)
  rw [cocompact_eq_atBot_atTop, eventually_sup] at hev
  obtain ⟨_, hevTop⟩ := hev
  obtain ⟨R, hR⟩ := eventually_atTop.mp hevTop
  let T : ℝ := max R 0
  have hT : 0 ≤ T := le_max_right _ _
  let fcomp : ℝ → ℝ := fun r => r ^ p * (1 + r) ^ q * Real.exp (-c * r ^ 2)
  have hcont : ContinuousOn fcomp (Icc 0 T) := by
    unfold fcomp
    fun_prop
  obtain ⟨r0, hr0, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hT) hcont
  refine ⟨max (fcomp r0) 1, ?_⟩
  intro r hr
  by_cases hrt : r ≤ T
  · have hmem : r ∈ Icc 0 T := ⟨hr, hrt⟩
    exact (hmax hmem).trans (le_max_left _ _)
  · push Not at hrt
    have hψle : ψ r ≤ 1 := hR r (le_trans (le_max_left R 0) hrt.le)
    have hψeq : r ^ p * (1 + r) ^ q * Real.exp (-c * r ^ 2) = ψ r := by
      simp [ψ, abs_of_nonneg hr]
    rw [hψeq]
    exact hψle.trans (le_max_right _ _)

lemma realGauss_decay {c : ℝ} (hc : 0 < c) (k n : ℕ) :
    ∃ C : ℝ, ∀ x : Plane,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y : Plane => Real.exp (-c * ‖y‖ ^ 2)) x‖ ≤ C := by
  obtain ⟨B, hB⟩ := poly_gauss_bounded hc k n
  refine ⟨n.factorial * (2 * c + 2) ^ n * B, ?_⟩
  intro x
  have hder := norm_iteratedFDeriv_realGauss hc n x
  have hfac : 2 * c * (1 + ‖x‖) + 2 ≤ (2 * c + 2) * (1 + ‖x‖) := by
    nlinarith [norm_nonneg x]
  have hpoly := hB ‖x‖ (norm_nonneg x)
  calc
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => Real.exp (-c * ‖y‖ ^ 2)) x‖
      ≤ ‖x‖ ^ k * (n.factorial * Real.exp (-c * ‖x‖ ^ 2) *
          (2 * c * (1 + ‖x‖) + 2) ^ n) := by gcongr
    _ ≤ ‖x‖ ^ k * (n.factorial * Real.exp (-c * ‖x‖ ^ 2) *
          ((2 * c + 2) * (1 + ‖x‖)) ^ n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfac n)
            (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)))
          (pow_nonneg (norm_nonneg x) _)
    _ = n.factorial * (2 * c + 2) ^ n *
          (‖x‖ ^ k * (1 + ‖x‖) ^ n * Real.exp (-c * ‖x‖ ^ 2)) := by
        rw [mul_pow]
        ring
    _ ≤ n.factorial * (2 * c + 2) ^ n * B :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)

noncomputable def realGaussSchwartz (c : ℝ) (hc : 0 < c) : SchwartzMap Plane ℝ :=
  ⟨fun x => Real.exp (-c * ‖x‖ ^ 2), contDiff_realGauss, fun k n => realGauss_decay hc k n⟩

noncomputable def gaussCSchwartz (α : ℝ) (hα : 0 < α) : SchwartzMap Plane ℂ :=
  SchwartzMap.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] ℂ)
    (realGaussSchwartz (Real.pi * α) (mul_pos Real.pi_pos hα))

lemma gaussCSchwartz_apply (α : ℝ) (hα : 0 < α) (x : Plane) :
    gaussCSchwartz α hα x = gaussC (α : ℂ) x := by
  rw [gaussCSchwartz, SchwartzMap.postcompCLM_apply, RCLike.ofRealCLM_apply]
  have hfun : realGaussSchwartz (Real.pi * α) (mul_pos Real.pi_pos hα) x =
      Real.exp (-(Real.pi * α) * ‖x‖ ^ 2) := rfl
  rw [hfun]
  change (Real.exp (-(Real.pi * α) * ‖x‖ ^ 2) : ℂ) = gaussC (α : ℂ) x
  rw [gaussC, Complex.ofReal_exp]
  congr 1
  simp [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]

end Hyperu.Minorant
