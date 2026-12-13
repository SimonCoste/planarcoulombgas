module

public import Hyperu.Minorant.SchwartzPair
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Schwartz convergence of wave series.

Every Schwartz seminorm of `Φ_{k,t}` is bounded uniformly for `|t| ≤ 5/6`.
An absolutely summable superposition of such waves therefore converges in every
Schwartz seminorm.
-/

open Complex FourierTransform RealInnerProductSpace
open scoped FourierTransform ContDiff

namespace Hyperu.Minorant

lemma iteratedDeriv_circle (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun r : ℝ => cexp ((r : ℂ) * I)) x =
      I ^ n * cexp ((x : ℂ) * I) := by
  induction n generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    have hfun : iteratedDeriv n (fun r : ℝ => cexp ((r : ℂ) * I)) =
        fun r : ℝ => I ^ n * cexp ((r : ℂ) * I) := by
      ext r
      exact ih r
    rw [iteratedDeriv_succ, hfun]
    have hbase : HasDerivAt (fun r : ℝ => cexp ((r : ℂ) * I))
        (cexp ((x : ℂ) * I) * I) x := by
      have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * I) I x := by
        simpa using (ofRealCLM.hasDerivAt (x := x)).mul_const I
      simpa [mul_one] using hlin.cexp
    rw [(hbase.const_mul (I ^ n)).deriv]
    ring

lemma norm_iteratedDeriv_circle (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (fun r : ℝ => cexp ((r : ℂ) * I)) x‖ = 1 := by
  rw [iteratedDeriv_circle, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    Complex.norm_exp]
  simp [mul_re, I_re, I_im, ofReal_re, ofReal_im]

lemma contDiff_circle : ContDiff ℝ ω (fun r : ℝ => cexp ((r : ℂ) * I)) :=
  contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

lemma contDiff_quadratic (c : ℝ) : ContDiff ℝ ω (fun y : Plane => c * ‖y‖ ^ 2) :=
  (contDiff_const (c := c)).smul contDiff_normSq

lemma norm_iteratedFDeriv_quadratic {c : ℝ} {n : ℕ} (hn : 1 ≤ n) (x : Plane) :
    ‖iteratedFDeriv ℝ n (fun y : Plane => c * ‖y‖ ^ 2) x‖ ≤
      2 * |c| * (1 + ‖x‖) ^ n := by
  have hfun : (fun y : Plane => c * ‖y‖ ^ 2) = c • fun y : Plane => ‖y‖ ^ 2 := by
    ext y
    simp
  have hsmul := iteratedFDeriv_const_smul_apply (a := c) (i := n)
    (f := fun y : Plane => ‖y‖ ^ 2) (x := x)
    (contDiff_normSq.contDiffAt.of_le (le_top : (n : ℕ∞ω) ≤ ω))
  rw [hfun, hsmul, norm_smul, Real.norm_eq_abs]
  calc
    |c| * ‖iteratedFDeriv ℝ n (fun y : Plane => ‖y‖ ^ 2) x‖
      ≤ |c| * (2 * (1 + ‖x‖) ^ n) :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_normSq_le hn x) (abs_nonneg c)
    _ = 2 * |c| * (1 + ‖x‖) ^ n := by ring

lemma quadratic_pow_le {a δ : ℝ} (ha : 0 ≤ a) (hδ : 1 ≤ δ) {i : ℕ} (hi : 1 ≤ i) :
    2 * a * δ ^ i ≤ (2 * (1 + a) * δ) ^ i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hfac : 2 * a * δ ≤ 2 * (1 + a) * δ := by nlinarith
  have hrest : δ ≤ 2 * (1 + a) * δ := by nlinarith
  calc
    2 * a * δ ^ (j + 1) = (2 * a * δ) * δ ^ j := by
      rw [pow_succ]
      ring
    _ ≤ (2 * (1 + a) * δ) * δ ^ j := by gcongr
    _ ≤ (2 * (1 + a) * δ) * (2 * (1 + a) * δ) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hrest j) (by nlinarith)
    _ = (2 * (1 + a) * δ) ^ (j + 1) := by
      rw [mul_comm, ← pow_succ]

/-- Derivative bound for the phase `exp(i c ‖x‖²)`. -/
lemma norm_phase_deriv (c : ℝ) (n : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ n
        ((fun r : ℝ => cexp ((r : ℂ) * I)) ∘ fun y : Plane => c * ‖y‖ ^ 2) x‖ ≤
      (n.factorial : ℝ) * (2 * (1 + |c|) * (1 + ‖x‖)) ^ n := by
  let D : ℝ := 2 * (1 + |c|) * (1 + ‖x‖)
  have hD : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun y : Plane => c * ‖y‖ ^ 2) x‖ ≤ D ^ i := by
    intro i hi _
    refine (norm_iteratedFDeriv_quadratic hi x).trans ?_
    simpa [D] using quadratic_pow_le (abs_nonneg c)
      (by linarith [norm_nonneg x] : (1 : ℝ) ≤ 1 + ‖x‖) hi
  have hC : ∀ i, i ≤ n →
      ‖iteratedFDeriv ℝ i (fun r : ℝ => cexp ((r : ℂ) * I)) (c * ‖x‖ ^ 2)‖ ≤ 1 := by
    intro i _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedDeriv_circle]
  have hcomp := norm_iteratedFDeriv_comp_le contDiff_circle (contDiff_quadratic c)
    (le_top : (n : ℕ∞ω) ≤ ω) x hC hD
  simpa [D, mul_assoc] using hcomp

lemma norm_gaussLift_deriv {k : ℝ} (hk : 0 < k) (n : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ n
        (fun y : Plane => (Real.exp (-(Real.pi * triB * k) * ‖y‖ ^ 2) : ℂ)) x‖ ≤
      (n.factorial : ℝ) * Real.exp (-(Real.pi * triB * k) * ‖x‖ ^ 2) *
        (2 * (Real.pi * triB * k) * (1 + ‖x‖) + 2) ^ n := by
  have hρ : 0 < Real.pi * triB * k := mul_pos (mul_pos Real.pi_pos triB_pos) hk
  have hreal := norm_iteratedFDeriv_realGauss hρ n x
  have hsmooth : ContDiff ℝ ω (fun y : Plane =>
      Real.exp (-(Real.pi * triB * k) * ‖y‖ ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_phase (c := Real.pi * triB * k))
  have heq := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    (f := fun y : Plane => Real.exp (-(Real.pi * triB * k) * ‖y‖ ^ 2))
    (hsmooth.contDiffAt (x := x)) (i := n) le_top
  have hcoe : (fun y : Plane => (Real.exp (-(Real.pi * triB * k) * ‖y‖ ^ 2) : ℂ)) =
      (⇑Complex.ofRealLI) ∘ fun y : Plane => Real.exp (-(Real.pi * triB * k) * ‖y‖ ^ 2) := by
    ext y
    rfl
  rw [hcoe, heq]
  simpa [mul_assoc] using hreal

/-- Pointwise derivative bound for `Φ_{k,t}`, uniform for `|t| ≤ 5/6`. -/
lemma wave_deriv_le {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : |t| ≤ (5 : ℝ) / 6) (n : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ n (fun y : Plane => gaussC (waveParam k t) y) x‖ ≤
      (n.factorial : ℝ) * ((n : ℝ) + 1) *
        (2 * (1 + Real.pi * triB * (5 / 6)) + 2 * (Real.pi * triB * k) + 2) ^ n *
        (1 + ‖x‖) ^ n * Real.exp (-(Real.pi * triB * k) * ‖x‖ ^ 2) := by
  let c : ℝ := Real.pi * triB * t
  let ρ : ℝ := Real.pi * triB * k
  let phase : Plane → ℂ :=
    (fun r : ℝ => cexp ((r : ℂ) * I)) ∘ fun y : Plane => c * ‖y‖ ^ 2
  let gauss : Plane → ℂ := fun y => (Real.exp (-ρ * ‖y‖ ^ 2) : ℂ)
  have hprod : (fun y : Plane => gaussC (waveParam k t) y) = fun y => phase y * gauss y := by
    ext y
    simp only [phase, gauss, Function.comp_apply, gaussC, waveParam, c, ρ]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphase_cd : ContDiff ℝ ω phase :=
    contDiff_circle.comp (contDiff_quadratic c)
  have hgauss_cd : ContDiff ℝ ω gauss := by
    have hreal : ContDiff ℝ ω (fun y : Plane => Real.exp (-ρ * ‖y‖ ^ 2)) :=
      Real.contDiff_exp.comp (contDiff_phase (c := ρ))
    exact Complex.ofRealCLM.contDiff.comp hreal
  rw [hprod]
  let S : ℝ := 2 * (1 + Real.pi * triB * (5 / 6)) * (1 + ‖x‖) + (2 * ρ * (1 + ‖x‖) + 2)
  let K : ℝ := 2 * (1 + Real.pi * triB * (5 / 6)) + 2 * ρ + 2
  have habs : |c| ≤ Real.pi * triB * (5 / 6) := by
    unfold c
    have hpi : 0 ≤ Real.pi * triB := mul_nonneg Real.pi_pos.le triB_pos.le
    simpa [abs_mul, abs_of_nonneg hpi] using mul_le_mul_of_nonneg_left ht hpi
  have hS : S ≤ K * (1 + ‖x‖) := by
    unfold S K
    nlinarith [norm_nonneg x]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i phase x‖ *
          ‖iteratedFDeriv ℝ (n - i) gauss x‖ ≤
        (n.factorial : ℝ) * Real.exp (-ρ * ‖x‖ ^ 2) * S ^ n := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hphase := norm_phase_deriv c i x
    have hgauss := norm_gaussLift_deriv hk (n - i) x
    have h1 : 2 * (1 + |c|) * (1 + ‖x‖) ≤ S := by
      unfold S
      have hgap : 0 ≤ Real.pi * triB * (5 / 6) - |c| := by linarith [habs]
      have hr : 0 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
      have hρ0 : 0 ≤ ρ := mul_nonneg (mul_nonneg Real.pi_pos.le triB_pos.le) hk.le
      nlinarith [hgap, hr, hρ0]
    have h2 : 2 * ρ * (1 + ‖x‖) + 2 ≤ S := by
      unfold S
      have hr : 0 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
      have hπb : 0 ≤ Real.pi * triB * (5 / 6) :=
        mul_nonneg (mul_nonneg Real.pi_pos.le triB_pos.le) (by norm_num)
      nlinarith [hr, hπb]
    have hA0 : 0 ≤ 2 * (1 + |c|) * (1 + ‖x‖) := by
      have hr : 0 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
      nlinarith [hr, abs_nonneg c]
    have hE0 : 0 ≤ 2 * ρ * (1 + ‖x‖) + 2 := by
      have hr : 0 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
      have hρ0 : 0 ≤ ρ := mul_nonneg (mul_nonneg Real.pi_pos.le triB_pos.le) hk.le
      nlinarith [hr, hρ0]
    have hpow : (2 * (1 + |c|) * (1 + ‖x‖)) ^ i * (2 * ρ * (1 + ‖x‖) + 2) ^ (n - i) ≤
        S ^ n := by
      have hS0 : 0 ≤ S := le_trans hA0 h1
      have := mul_le_mul (pow_le_pow_left₀ hA0 h1 i) (pow_le_pow_left₀ hE0 h2 (n - i))
        (pow_nonneg hE0 _) (pow_nonneg hS0 _)
      rw [← pow_add, Nat.add_sub_of_le hi'] at this
      exact this
    have hchoose : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
        (n.factorial : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hi']
    calc
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i phase x‖ *
          ‖iteratedFDeriv ℝ (n - i) gauss x‖
        ≤ (n.choose i : ℝ) * ((i.factorial : ℝ) * (2 * (1 + |c|) * (1 + ‖x‖)) ^ i) *
            (((n - i).factorial : ℝ) * Real.exp (-ρ * ‖x‖ ^ 2) *
              (2 * ρ * (1 + ‖x‖) + 2) ^ (n - i)) := by
          unfold phase gauss ρ
          have hgf : (fun y : Plane => (Real.exp (-(Real.pi * triB * k) * ‖y‖ ^ 2) : ℂ)) =
              fun y : Plane => cexp (-(↑Real.pi * ↑triB * ↑k * ↑‖y‖ ^ 2)) := by
            ext y
            rw [Complex.ofReal_exp]
            congr 1
            push_cast
            ring
          rw [hgf]
          have hphase' := hphase
          have hgauss' := hgauss
          rw [hgf] at hgauss'
          have hnn : 0 ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
          have hmul := mul_le_mul hphase' hgauss' (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hA0 _))
          have hbound := mul_le_mul_of_nonneg_left hmul hnn
          simpa [mul_assoc] using hbound
      _ = (n.factorial : ℝ) * Real.exp (-ρ * ‖x‖ ^ 2) *
            ((2 * (1 + |c|) * (1 + ‖x‖)) ^ i * (2 * ρ * (1 + ‖x‖) + 2) ^ (n - i)) := by
        calc
          (n.choose i : ℝ) * ((i.factorial : ℝ) * (2 * (1 + |c|) * (1 + ‖x‖)) ^ i) *
              (((n - i).factorial : ℝ) * Real.exp (-ρ * ‖x‖ ^ 2) *
                (2 * ρ * (1 + ‖x‖) + 2) ^ (n - i))
            = ((n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ)) *
                Real.exp (-ρ * ‖x‖ ^ 2) *
                ((2 * (1 + |c|) * (1 + ‖x‖)) ^ i *
                  (2 * ρ * (1 + ‖x‖) + 2) ^ (n - i)) := by ring
          _ = (n.factorial : ℝ) * Real.exp (-ρ * ‖x‖ ^ 2) *
                ((2 * (1 + |c|) * (1 + ‖x‖)) ^ i *
                  (2 * ρ * (1 + ‖x‖) + 2) ^ (n - i)) := by
            rw [hchoose]
      _ ≤ (n.factorial : ℝ) * Real.exp (-ρ * ‖x‖ ^ 2) * S ^ n :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (by positivity) (Real.exp_nonneg _))
  refine (norm_iteratedFDeriv_mul_le hphase_cd hgauss_cd x (le_top : (n : ℕ∞ω) ≤ ω)).trans ?_
  calc
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i phase x‖ *
        ‖iteratedFDeriv ℝ (n - i) gauss x‖
      ≤ ∑ i ∈ Finset.range (n + 1),
          (n.factorial : ℝ) * Real.exp (-ρ * ‖x‖ ^ 2) * S ^ n := Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 1) * (n.factorial : ℝ) * Real.exp (-ρ * ‖x‖ ^ 2) * S ^ n := by
      rw [Finset.sum_const, Finset.card_range]
      push_cast
      ring
    _ ≤ ((n : ℝ) + 1) * (n.factorial : ℝ) * Real.exp (-ρ * ‖x‖ ^ 2) *
          (K * (1 + ‖x‖)) ^ n := by
      have hS0 : 0 ≤ S := by
        have hA0 : 0 ≤ 2 * (1 + |c|) * (1 + ‖x‖) := by
          have hr : 0 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
          nlinarith [hr, abs_nonneg c]
        exact le_trans hA0 (by
          unfold S
          have hgap : 0 ≤ Real.pi * triB * (5 / 6) - |c| := by linarith [habs]
          have hr : 0 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
          have hρ0 : 0 ≤ ρ := mul_nonneg (mul_nonneg Real.pi_pos.le triB_pos.le) hk.le
          nlinarith [hgap, hr, hρ0])
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0 hS n)
        (mul_nonneg (mul_nonneg (by nlinarith) (Nat.cast_nonneg _)) (Real.exp_nonneg _))
    _ = (n.factorial : ℝ) * ((n : ℝ) + 1) *
          (2 * (1 + Real.pi * triB * (5 / 6)) + 2 * (Real.pi * triB * k) + 2) ^ n *
          (1 + ‖x‖) ^ n * Real.exp (-(Real.pi * triB * k) * ‖x‖ ^ 2) := by
      rw [mul_pow]
      simp [K, ρ]
      ring

/-- Every Schwartz seminorm of `Φ_{k,t}` is bounded for `|t| ≤ 5/6`. -/
lemma wave_seminorm_uniform {k : ℝ} (hk : 0 < k) (p n : ℕ) :
    ∃ C, ∀ t, |t| ≤ (5 : ℝ) / 6 → ∀ x : Plane,
      ‖x‖ ^ p * ‖iteratedFDeriv ℝ n (fun y => gaussC (waveParam k t) y) x‖ ≤ C := by
  let ρ : ℝ := Real.pi * triB * k
  have hρ : 0 < ρ := mul_pos (mul_pos Real.pi_pos triB_pos) hk
  obtain ⟨B, hB⟩ := poly_gauss_bounded hρ p n
  let K : ℝ := 2 * (1 + Real.pi * triB * (5 / 6)) + 2 * ρ + 2
  refine ⟨(n.factorial : ℝ) * ((n : ℝ) + 1) * K ^ n * B, ?_⟩
  intro t ht x
  have hle := wave_deriv_le hk ht n x
  calc
    ‖x‖ ^ p * ‖iteratedFDeriv ℝ n (fun y => gaussC (waveParam k t) y) x‖
      ≤ ‖x‖ ^ p * ((n.factorial : ℝ) * ((n : ℝ) + 1) * K ^ n * (1 + ‖x‖) ^ n *
          Real.exp (-ρ * ‖x‖ ^ 2)) := by
        gcongr
    _ = (n.factorial : ℝ) * ((n : ℝ) + 1) * K ^ n *
          (‖x‖ ^ p * (1 + ‖x‖) ^ n * Real.exp (-ρ * ‖x‖ ^ 2)) := by ring
    _ ≤ (n.factorial : ℝ) * ((n : ℝ) + 1) * K ^ n * B := by
      have hpoly := hB ‖x‖ (norm_nonneg x)
      exact mul_le_mul_of_nonneg_left hpoly
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by nlinarith))
          (pow_nonneg (by unfold K ρ; nlinarith [Real.pi_pos, triB_pos, hk]) _))

lemma wave_contDiff (k t : ℝ) (hk : 0 < k) :
    ContDiff ℝ ∞ (fun y : Plane => gaussC (waveParam k t) y) := by
  have hfun : (fun y : Plane => gaussC (waveParam k t) y) = waveSchwartz k t hk := by
    ext y
    exact (waveSchwartz_apply k t hk y).symm
  rw [hfun]
  exact (waveSchwartz k t hk).smooth'

lemma natCast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by
  simpa using (le_top : (n : ℕ∞) ≤ ⊤)

/-- An absolutely summable family of waves with frequencies in `[-5/6, 5/6]`
converges in the Schwartz class. -/
theorem waveSeries_schwartz {k : ℝ} (hk : 0 < k) (a : ℕ → ℂ)
    (ha : Summable fun i => ‖a i‖) (t : ℕ → ℝ) (ht : ∀ i, |t i| ≤ (5 : ℝ) / 6) :
    ∃ f : SchwartzMap Plane ℂ, ∀ x, f x = ∑' i, a i • waveSchwartz k (t i) hk x := by
  let term : ℕ → Plane → ℂ := fun i x => a i • gaussC (waveParam k (t i)) x
  have hcd : ∀ i, ContDiff ℝ ∞ (term i) := by
    intro i
    simpa [term] using (wave_contDiff k (t i) hk).const_smul (a i)
  have hbound : ∀ n i x, ‖iteratedFDeriv ℝ n (term i) x‖ ≤ ‖a i‖ *
      Classical.choose (wave_seminorm_uniform hk 0 n) := by
    intro n i x
    have hM := Classical.choose_spec (wave_seminorm_uniform hk 0 n) (t i) (ht i) x
    have hsmul := iteratedFDeriv_const_smul_apply (a := a i) (i := n)
      (f := fun y => gaussC (waveParam k (t i)) y) (x := x)
      ((wave_contDiff k (t i) hk).contDiffAt.of_le (natCast_le_infty n))
    have hfun : term i = a i • fun y => gaussC (waveParam k (t i)) y := by
      ext y
      rfl
    rw [hfun, hsmul, norm_smul]
    simpa [pow_zero, one_mul] using mul_le_mul_of_nonneg_left hM (norm_nonneg (a i))
  have hv : ∀ n : ℕ, (n : ℕ∞) ≤ ⊤ →
      Summable fun i => ‖a i‖ * Classical.choose (wave_seminorm_uniform hk 0 n) :=
    fun n _ => ha.mul_right _
  have hsmooth : ContDiff ℝ ∞ (fun x => ∑' i, term i x) :=
    contDiff_tsum (N := (⊤ : ℕ∞)) hcd hv fun n i x _ => hbound n i x
  have hdecay : ∀ p n : ℕ, ∃ C, ∀ x,
      ‖x‖ ^ p * ‖iteratedFDeriv ℝ n (fun y => ∑' i, term i y) x‖ ≤ C := by
    intro p n
    obtain ⟨B, hB⟩ := wave_seminorm_uniform hk p n
    have hsum : Summable fun i => ‖a i‖ * B := ha.mul_right B
    refine ⟨∑' i, ‖a i‖ * B, ?_⟩
    intro x
    have hder := iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) hcd hv
      (fun k i y _ => hbound k i y) (le_top : (n : ℕ∞) ≤ ⊤) x
    rw [hder]
    have hnormsum : Summable fun i => ‖iteratedFDeriv ℝ n (term i) x‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hbound n i x) (hv n le_top)
    have hnorm : ‖∑' i, iteratedFDeriv ℝ n (term i) x‖ ≤
        ∑' i, ‖iteratedFDeriv ℝ n (term i) x‖ :=
      norm_tsum_le_tsum_norm hnormsum
    have hpt : ∀ i, ‖x‖ ^ p * ‖iteratedFDeriv ℝ n (term i) x‖ ≤ ‖a i‖ * B := by
      intro i
      have hwave := hB (t i) (ht i) x
      have hsmul := iteratedFDeriv_const_smul_apply (a := a i) (i := n)
        (f := fun y => gaussC (waveParam k (t i)) y) (x := x)
        ((wave_contDiff k (t i) hk).contDiffAt.of_le (natCast_le_infty n))
      have hfun : term i = a i • fun y => gaussC (waveParam k (t i)) y := by
        ext y
        rfl
      rw [hfun, hsmul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hwave (norm_nonneg (a i))
    have hweighted : Summable fun i => ‖x‖ ^ p * ‖iteratedFDeriv ℝ n (term i) x‖ :=
      Summable.of_nonneg_of_le
        (fun _ => mul_nonneg (pow_nonneg (norm_nonneg x) _) (norm_nonneg _)) hpt hsum
    calc
      ‖x‖ ^ p * ‖∑' i, iteratedFDeriv ℝ n (term i) x‖
        ≤ ‖x‖ ^ p * ∑' i, ‖iteratedFDeriv ℝ n (term i) x‖ :=
          mul_le_mul_of_nonneg_left hnorm (pow_nonneg (norm_nonneg x) _)
      _ = ∑' i, ‖x‖ ^ p * ‖iteratedFDeriv ℝ n (term i) x‖ := by
          rw [← hnormsum.tsum_mul_left]
      _ ≤ ∑' i, ‖a i‖ * B := hweighted.tsum_le_tsum hpt hsum
  refine ⟨⟨fun x => ∑' i, term i x, hsmooth, hdecay⟩, ?_⟩
  intro x
  simp [term, waveSchwartz_apply, smul_eq_mul]
  rfl

end Hyperu.Minorant
