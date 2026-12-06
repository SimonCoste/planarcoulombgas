import Hyperu.Minorant.CertSignSoundness
import Hyperu.Minorant.Interpolation
import Hyperu.Minorant.UniformGainPsi
import Hyperu.Minorant.OwnSideFactor
import Hyperu.Minorant.TailNodalJets

/-!
# True real Schur operators and certified `JetBlocks.Bounds`

Constructs the true `α`-dependent comparators `compA1 hα, compA2 hα : FiniteJets`
and the true continuous linear operators `realL`, `realB`, `realA_own`, `realC_opp`,
`realD`, and forcings `real_r`, `real_s` on `FiniteJets` and `TailJets`, and proves
`(trueJetBlocks hα plus).Bounds plus` using the soundness theorems from
`CertRSoundness`, `CertBoundsSoundness`, `JetEnvSoundness`, and `OwnSideFactor`.
-/

open Complex (I)
open Finset
open scoped BigOperators lp ENNReal intervalIntegral Matrix

noncomputable section
namespace Hyperu.Minorant

lemma minorantQN_pos_of_res {r : ℕ} (hr : r ∈ shellResidues) : 0 < minorantQN r := by
  have hrI : r ∈ nodesI := (by decide : ∀ k ∈ shellResidues, k ∈ nodesI) r hr
  have hq := qAt_holds_minorantQN r hr
  have hlo : (1 : ℤ) ≤ (qAt piTight coeffList r).lo := qAt_lo_ge_one_of_mem r hrI
  have hpos : (0 : ℝ) < ((qAt piTight coeffList r).lo : ℝ) / (scale : ℝ) :=
    div_pos (by exact_mod_cast lt_of_lt_of_le Int.zero_lt_one hlo) (by norm_num [scale])
  exact lt_of_lt_of_le hpos hq.1

/-! ### 1. Monotonicity of `jetEnvelope` in `t ∈ [0, 5/6]` for `n ≥ 1` -/

theorem jetEnvelope_mono_right {v n t₁ t₂ : ℝ}
    (hv : v = (minorantH : ℝ) ∨ v = (minorantHH : ℝ))
    (hn : 1 ≤ n) (ht1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ 5 / 6) (Q D : ℂ) :
    jetEnvelope (minorantH : ℝ) v n t₁ Q D ≤ jetEnvelope (minorantH : ℝ) v n t₂ Q D := by
  set h : ℝ := (minorantH : ℝ)
  set B : ℝ := (minorantB : ℝ)
  set c : ℝ := B - 2 * h * v
  set a : ℝ := 1 + ‖D‖
  have hh : h = 17 / 50 := by norm_num [h, minorantH]
  have hB : B = 4 / 3 := by norm_num [B, minorantB]
  have hc_pos : 0 < c := by
    rcases hv with rfl | rfl <;> norm_num [c, h, B, minorantH, minorantHH, minorantB]
  have ha_ge : 1 ≤ a := by linarith [norm_nonneg D]
  have hXpos (u : ℝ) : 0 < waveX h u := by
    unfold waveX; rw [show (minorantB : ℝ) = B from rfl, hh, hB]; positivity
  have hX56_gt : (16 : ℝ) / 10 < waveX h (5 / 6) := by
    unfold waveX; rw [show (minorantB : ℝ) = B from rfl, hh, hB]; norm_num
  have hX_mono : waveX h (5 / 6) ≤ waveX h t₂ ∧ waveX h t₂ ≤ waveX h t₁ ∧ waveX h t₁ ≤ waveX h 0 := by
    have hanti {u₁ u₂ : ℝ} (hu1 : 0 ≤ u₁) (hu12 : u₁ ≤ u₂) : waveX h u₂ ≤ waveX h u₁ := by
      apply waveX_antitone (by rw [hh]; norm_num)
      rw [abs_of_nonneg hu1, abs_of_nonneg (hu1.trans hu12)]; exact hu12
    exact ⟨hanti (ht1.trans h12) ht2, hanti ht1 h12, hanti le_rfl ht1⟩
  have hform (u : ℝ) :
      jetEnvelope h v n u Q D =
        ‖Q‖⁻¹ * Real.exp (Real.pi * v * n) *
          ((a + Real.pi * Real.sqrt (v ^ 2 + c * waveX h u)) *
            Real.sqrt (waveX h u) * Real.exp (-(Real.pi * h * n * waveX h u))) := by
    unfold jetEnvelope waveDamp waveE
    have heq : Real.exp (-(Real.pi * (h * waveX h u - v)) * n) =
        Real.exp (Real.pi * v * n) * Real.exp (-(Real.pi * h * n * waveX h u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hc_eq : B - 2 * h * v = (minorantB : ℝ) - 2 * h * v := rfl
    rw [heq]; dsimp only [a, c, B]; ring
  rw [hform t₁, hform t₂]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (inv_nonneg.mpr (norm_nonneg Q)) (Real.exp_pos _).le)
  let g : ℝ → ℝ := fun X =>
    (a + Real.pi * Real.sqrt (v ^ 2 + c * X)) * Real.sqrt X * Real.exp (-(Real.pi * h * n * X))
  have hderiv_nonpos : ∀ X ∈ Set.Icc (waveX h (5 / 6)) (waveX h 0),
      HasDerivAt g
        ((Real.pi * (c / (2 * Real.sqrt (v ^ 2 + c * X))) * Real.sqrt X +
          (a + Real.pi * Real.sqrt (v ^ 2 + c * X)) * (2 * Real.sqrt X)⁻¹ -
          (a + Real.pi * Real.sqrt (v ^ 2 + c * X)) * Real.sqrt X * (Real.pi * h * n)) *
          Real.exp (-(Real.pi * h * n * X))) X ∧
      ((Real.pi * (c / (2 * Real.sqrt (v ^ 2 + c * X))) * Real.sqrt X +
        (a + Real.pi * Real.sqrt (v ^ 2 + c * X)) * (2 * Real.sqrt X)⁻¹ -
        (a + Real.pi * Real.sqrt (v ^ 2 + c * X)) * Real.sqrt X * (Real.pi * h * n)) *
        Real.exp (-(Real.pi * h * n * X))) ≤ 0 := by
    intro X hX
    have hXgt : (16 : ℝ) / 10 < X := lt_of_lt_of_le hX56_gt hX.1
    have hX0 : 0 < X := by linarith
    have hsqX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
    have hrad0 : 0 < v ^ 2 + c * X := by positivity
    have hsqR : 0 < Real.sqrt (v ^ 2 + c * X) := Real.sqrt_pos.mpr hrad0
    have hd_lin : HasDerivAt (fun x => v ^ 2 + c * x) c X := by
      simpa using ((hasDerivAt_id X).const_mul c).const_add (v ^ 2)
    have hd_sqR : HasDerivAt (fun x => Real.sqrt (v ^ 2 + c * x)) (c / (2 * Real.sqrt (v ^ 2 + c * X))) X := by
      have h1 := (Real.hasDerivAt_sqrt hrad0.ne').comp X hd_lin
      exact h1.congr_deriv (by ring)
    have hd1 : HasDerivAt (fun x => a + Real.pi * Real.sqrt (v ^ 2 + c * x))
        (Real.pi * (c / (2 * Real.sqrt (v ^ 2 + c * X)))) X :=
      (hd_sqR.const_mul Real.pi).const_add a
    have hd2 : HasDerivAt Real.sqrt (2 * Real.sqrt X)⁻¹ X := by
      simpa [one_div] using Real.hasDerivAt_sqrt hX0.ne'
    have hd3 : HasDerivAt (fun x => Real.exp (-(Real.pi * h * n * x)))
        (Real.exp (-(Real.pi * h * n * X)) * (-(Real.pi * h * n))) X := by
      have hlin : HasDerivAt (fun x => -(Real.pi * h * n * x)) (-(Real.pi * h * n)) X :=
        (((hasDerivAt_id X).const_mul (Real.pi * h * n)).fun_neg).congr_deriv (by ring)
      exact hlin.exp
    have hd := (hd1.fun_mul hd2).fun_mul hd3
    refine ⟨hd.congr_deriv (by ring), ?_⟩
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have hmul_pos : 0 < 2 * Real.sqrt X * Real.sqrt (v ^ 2 + c * X) := by positivity
    suffices h2 : (2 * Real.sqrt X * Real.sqrt (v ^ 2 + c * X)) *
        (Real.pi * (c / (2 * Real.sqrt (v ^ 2 + c * X))) * Real.sqrt X +
          (a + Real.pi * Real.sqrt (v ^ 2 + c * X)) * (2 * Real.sqrt X)⁻¹ -
          (a + Real.pi * Real.sqrt (v ^ 2 + c * X)) * Real.sqrt X * (Real.pi * h * n)) ≤ 0 by
      nlinarith
    have hsimp : (2 * Real.sqrt X * Real.sqrt (v ^ 2 + c * X)) *
        (Real.pi * (c / (2 * Real.sqrt (v ^ 2 + c * X))) * Real.sqrt X +
          (a + Real.pi * Real.sqrt (v ^ 2 + c * X)) * (2 * Real.sqrt X)⁻¹ -
          (a + Real.pi * Real.sqrt (v ^ 2 + c * X)) * Real.sqrt X * (Real.pi * h * n)) =
        Real.pi * c * X + (a + Real.pi * Real.sqrt (v ^ 2 + c * X)) * Real.sqrt (v ^ 2 + c * X) *
          (1 - 2 * Real.pi * h * n * X) := by
      field_simp [hsqX.ne', hsqR.ne']
      rw [Real.sq_sqrt hX0.le]; ring
    rw [hsimp]
    have hcX_le : Real.pi * c * X ≤ (a + Real.pi * Real.sqrt (v ^ 2 + c * X)) * Real.sqrt (v ^ 2 + c * X) := by
      have h1 : c * X ≤ v ^ 2 + c * X := by nlinarith [sq_nonneg v]
      have h2 : Real.pi * (c * X) ≤ Real.pi * (Real.sqrt (v ^ 2 + c * X) * Real.sqrt (v ^ 2 + c * X)) := by
        rw [Real.mul_self_sqrt hrad0.le]
        exact mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      nlinarith [Real.pi_pos, hsqR]
    have hpi : (314 : ℝ) / 100 < Real.pi := by linarith [Real.pi_gt_d2]
    have hphnX : (17 : ℝ) / 10 < Real.pi * h * n * X := by
      have hph : (106 : ℝ) / 100 < Real.pi * h := by rw [hh]; nlinarith
      have hphn : (106 : ℝ) / 100 < Real.pi * h * n := by nlinarith
      nlinarith
    have hcoef_pos : 0 ≤ (a + Real.pi * Real.sqrt (v ^ 2 + c * X)) * Real.sqrt (v ^ 2 + c * X) := by positivity
    nlinarith
  have hanti : AntitoneOn g (Set.Icc (waveX h (5 / 6)) (waveX h 0)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · intro X hX; exact (hderiv_nonpos X hX).1.continuousAt.continuousWithinAt
    · intro X hX; exact (hderiv_nonpos X (interior_subset hX)).1.differentiableAt.differentiableWithinAt
    · intro X hX
      rw [(hderiv_nonpos X (interior_subset hX)).1.deriv]
      exact (hderiv_nonpos X (interior_subset hX)).2
  exact hanti ⟨hX_mono.1, hX_mono.2.1.trans hX_mono.2.2⟩
    ⟨hX_mono.1.trans hX_mono.2.1, hX_mono.2.2⟩ hX_mono.2.1

/-! ### 2. Ordering of `finiteJetOrder` and `fNodeAt` -/

lemma minorantNodes_orderIso_val (k : Fin 10) :
    ((minorantNodes.orderIsoOfFin minorantNodes_card) k).val = fNodeAt k := by
  let g : Fin 10 ↪o ℕ :=
    OrderEmbedding.ofStrictMono fNodeAt (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [fNodeAt, fNodes])
  have hmem : ∀ i : Fin 10, g i ∈ minorantNodes := fun i => fNodeAt_mem_minorantNodes i
  have heq : ⇑(minorantNodes.orderEmbOfFin minorantNodes_card) = ⇑g :=
    (Finset.orderEmbOfFin_unique minorantNodes_card hmem g.strictMono).symm
  exact congrFun heq k

lemma finiteJetOrder_eq (i : Fin 20) :
    (finiteJetOrder i).1.val = fNodeAt ⟨i.val / 2, by omega⟩ ∧
    (finiteJetOrder i).2 = decide (i.val % 2 = 1) := by
  have h1 : ((finProdFinEquiv.symm i : Fin 10 × Fin 2)).1 = ⟨i.val / 2, by omega⟩ := rfl
  have h2 : ((finProdFinEquiv.symm i : Fin 10 × Fin 2)).2 = ⟨i.val % 2, by omega⟩ := rfl
  refine ⟨?_, ?_⟩
  · change ((minorantNodes.orderIsoOfFin minorantNodes_card) ((finProdFinEquiv.symm i : Fin 10 × Fin 2).1)).val = _
    rw [minorantNodes_orderIso_val, h1]
  · change finTwoEquiv ((finProdFinEquiv.symm i : Fin 10 × Fin 2).2) = _
    rw [h2]
    have hmod : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
    rcases hmod with hm | hm <;> simp [hm, finTwoEquiv]

/-! ### 3. Comparator vectors and norms -/

def compA1 {α : ℝ} (hα : 1 ≤ α) : FiniteJets :=
  finiteJetsOfVec (realA1f *ᵥ (SignCertificate.gaussianParameters hα).coord)

def compA2 {α : ℝ} (hα : 1 ≤ α) : FiniteJets :=
  finiteJetsOfVec (realA2f *ᵥ (SignCertificate.gaussianParameters hα).coord)

lemma norm_compA1_add_c0_lt {α : ℝ} (hα : 1 ≤ α) :
    |(minorantC0 : ℝ)| + ‖compA1 hα‖ < 258 / 100 := by
  set e := SignCertificate.gaussianParameters hα
  have h := realA1_param_norm_lt e
  unfold compA1
  rw [norm_finiteJetsOfVec]
  have hsum : ∑ i : Fin 23, |∑ j : Fin 8, realA1 i j * e.coord j| =
      |(minorantC0 : ℝ)| + (∑ k : Fin 20, |(realA1f *ᵥ e.coord) k|) + |(-3 / 500 : ℝ)| := by
    have hsplit : ∑ i : Fin 23, |∑ j : Fin 8, realA1 i j * e.coord j| =
        |∑ j : Fin 8, realA1 ⟨0, by decide⟩ j * e.coord j| +
        |∑ j : Fin 8, realA1 ⟨1, by decide⟩ j * e.coord j| +
        (∑ k : Fin 20, |∑ j : Fin 8, realA1 ⟨k.val + 2, by omega⟩ j * e.coord j|) +
        |∑ j : Fin 8, realA1 ⟨22, by decide⟩ j * e.coord j| := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0eq : (0 : Fin 22).castSucc = ⟨0, by decide⟩ := rfl
      have h1eq : (Fin.succ (0 : Fin 21)).castSucc = ⟨1, by decide⟩ := rfl
      have h22eq : Fin.last 22 = ⟨22, by decide⟩ := rfl
      have hkeq : ∀ k : Fin 20, k.succ.succ.castSucc = ⟨k.val + 2, by omega⟩ := fun k => Fin.ext rfl
      change |∑ j : Fin 8, realA1 (0 : Fin 22).castSucc j * e.coord j| +
          (|∑ j : Fin 8, realA1 (Fin.succ (0 : Fin 21)).castSucc j * e.coord j| +
            ∑ k : Fin 20, |∑ j : Fin 8, realA1 k.succ.succ.castSucc j * e.coord j|) +
          |∑ j : Fin 8, realA1 (Fin.last 22) j * e.coord j| = _
      rw [h0eq, h1eq, h22eq]
      have hsumk : ∑ k : Fin 20, |∑ j : Fin 8, realA1 k.succ.succ.castSucc j * e.coord j| =
          ∑ k : Fin 20, |∑ j : Fin 8, realA1 ⟨k.val + 2, by omega⟩ j * e.coord j| :=
        Finset.sum_congr rfl fun k _ => by rw [hkeq k]
      rw [hsumk]
      ring
    rw [hsplit]
    have h0 : ∑ j : Fin 8, realA1 ⟨0, by decide⟩ j * e.coord j = (minorantC0 : ℝ) := by
      rw [Finset.sum_eq_single (1 : Fin 8)]
      · simp [realA1, realGamma1, SignCertificate.Parameters.coord]
      · intro j _ hj; have : j.val ≠ 1 := fun h => hj (Fin.ext h); simp [realA1, realGamma1, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : ∑ j : Fin 8, realA1 ⟨1, by decide⟩ j * e.coord j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [realA1, realGamma1]
    have h22 : ∑ j : Fin 8, realA1 ⟨22, by decide⟩ j * e.coord j = -3 / 500 := by
      rw [Finset.sum_eq_single (1 : Fin 8)]
      · simp [realA1, realGamma1, minorantC1, SignCertificate.Parameters.coord]
      · intro j _ hj; have : j.val ≠ 1 := fun h => hj (Fin.ext h); simp [realA1, realGamma1, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmid : ∀ k : Fin 20, ∑ j : Fin 8, realA1 ⟨k.val + 2, by omega⟩ j * e.coord j =
        (realA1f *ᵥ e.coord) k := fun k => by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [realA1]
      rw [dif_neg (by omega), dif_pos (by omega)]
      simp
    simp_rw [h0, h1, h22, hmid, abs_zero, add_zero]
  rw [hsum] at h
  have hpos : 0 ≤ |(-3 / 500 : ℝ)| := abs_nonneg _
  linarith

lemma norm_compA2_add_c0_lt {α : ℝ} (hα : 1 ≤ α) :
    |(minorantC0 : ℝ)| + ‖compA2 hα‖ < 280 / 100 := by
  set e := SignCertificate.gaussianParameters hα
  have h := realA2_param_norm_lt e
  unfold compA2
  rw [norm_finiteJetsOfVec]
  have hsum : ∑ i : Fin 23, |∑ j : Fin 8, realA2 i j * e.coord j| =
      |(minorantC0 : ℝ)| + (∑ k : Fin 20, |(realA2f *ᵥ e.coord) k|) + |(3 / 500 : ℝ)| := by
    have hsplit : ∑ i : Fin 23, |∑ j : Fin 8, realA2 i j * e.coord j| =
        |∑ j : Fin 8, realA2 ⟨0, by decide⟩ j * e.coord j| +
        |∑ j : Fin 8, realA2 ⟨1, by decide⟩ j * e.coord j| +
        (∑ k : Fin 20, |∑ j : Fin 8, realA2 ⟨k.val + 2, by omega⟩ j * e.coord j|) +
        |∑ j : Fin 8, realA2 ⟨22, by decide⟩ j * e.coord j| := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0eq : (0 : Fin 22).castSucc = ⟨0, by decide⟩ := rfl
      have h1eq : (Fin.succ (0 : Fin 21)).castSucc = ⟨1, by decide⟩ := rfl
      have h22eq : Fin.last 22 = ⟨22, by decide⟩ := rfl
      have hkeq : ∀ k : Fin 20, k.succ.succ.castSucc = ⟨k.val + 2, by omega⟩ := fun k => Fin.ext rfl
      change |∑ j : Fin 8, realA2 (0 : Fin 22).castSucc j * e.coord j| +
          (|∑ j : Fin 8, realA2 (Fin.succ (0 : Fin 21)).castSucc j * e.coord j| +
            ∑ k : Fin 20, |∑ j : Fin 8, realA2 k.succ.succ.castSucc j * e.coord j|) +
          |∑ j : Fin 8, realA2 (Fin.last 22) j * e.coord j| = _
      rw [h0eq, h1eq, h22eq]
      have hsumk : ∑ k : Fin 20, |∑ j : Fin 8, realA2 k.succ.succ.castSucc j * e.coord j| =
          ∑ k : Fin 20, |∑ j : Fin 8, realA2 ⟨k.val + 2, by omega⟩ j * e.coord j| :=
        Finset.sum_congr rfl fun k _ => by rw [hkeq k]
      rw [hsumk]
      ring
    rw [hsplit]
    have h0 : ∑ j : Fin 8, realA2 ⟨0, by decide⟩ j * e.coord j = (minorantC0 : ℝ) := by
      rw [Finset.sum_eq_single (1 : Fin 8)]
      · simp [realA2, realGamma2, SignCertificate.Parameters.coord]
      · intro j _ hj; have : j.val ≠ 1 := fun h => hj (Fin.ext h); simp [realA2, realGamma2, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : ∑ j : Fin 8, realA2 ⟨1, by decide⟩ j * e.coord j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [realA2, realGamma2]
    have h22 : ∑ j : Fin 8, realA2 ⟨22, by decide⟩ j * e.coord j = 3 / 500 := by
      rw [Finset.sum_eq_single (1 : Fin 8)]
      · simp [realA2, realGamma2, minorantC2, SignCertificate.Parameters.coord]
      · intro j _ hj; have : j.val ≠ 1 := fun h => hj (Fin.ext h); simp [realA2, realGamma2, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmid : ∀ k : Fin 20, ∑ j : Fin 8, realA2 ⟨k.val + 2, by omega⟩ j * e.coord j =
        (realA2f *ᵥ e.coord) k := fun k => by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [realA2]
      rw [dif_neg (by omega), dif_pos (by omega)]
      simp
    simp_rw [h0, h1, h22, hmid, abs_zero, add_zero]
  rw [hsum] at h
  have hpos : 0 ≤ |(3 / 500 : ℝ)| := abs_nonneg _
  linarith

/-! ### 4. Finite resolvent `realL` -/

def realL (plus : Bool) : FiniteJets →L[ℝ] FiniteJets :=
  if plus then jetMatrix realInvMinus else jetMatrix realInvPlus

lemma realL_comp_left (plus : Bool) :
    (realL plus).comp (jetMatrix (if plus then 1 - realR else 1 + realR)) = 1 := by
  cases plus
  · simp only [realL, Bool.false_eq_true, ↓reduceIte, ← jetMatrix_mul, realInvPlus_spec.2.1, jetMatrix_one]
  · simp only [realL, ↓reduceIte, ← jetMatrix_mul, realInvMinus_spec.2.1, jetMatrix_one]

lemma realL_comp_right (plus : Bool) :
    (jetMatrix (if plus then 1 - realR else 1 + realR)).comp (realL plus) = 1 := by
  cases plus
  · simp only [realL, Bool.false_eq_true, ↓reduceIte, ← jetMatrix_mul, realInvPlus_spec.1, jetMatrix_one]
  · simp only [realL, ↓reduceIte, ← jetMatrix_mul, realInvMinus_spec.1, jetMatrix_one]

lemma realL_norm_le (plus : Bool) : ‖realL plus‖ ≤ branchN plus := by
  cases plus
  · exact (jetMatrix_norm_le realInvPlus).trans (realInvPlus_spec.2.2.le.trans resolventNeumannMinus.le)
  · exact (jetMatrix_norm_le realInvMinus).trans (realInvMinus_spec.2.2.le.trans resolventNeumannPlus.le)

/-! ### 5. Helper: `TailJets` norm and `lp` constructor -/

lemma tailJets_norm_eq (w : TailJets) :
    ‖w‖ = ∑' m : minorantTail, (|w (m, false)| + |w (m, true)|) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, Real.norm_eq_abs]
  have hsum : Summable (fun x : minorantTail × Bool => |w x|) := by
    simpa [Real.norm_eq_abs] using w.property.summable (by norm_num : 0 < (1 : ENNReal).toReal)
  rw [hsum.tsum_prod' (fun m => hasSum_fintype _ |>.summable)]
  refine tsum_congr fun m => by simp [tsum_fintype, Fintype.sum_bool, add_comm]

def tailJetsOfFun (f : minorantTail × Bool → ℝ)
    (hsum : Summable (fun m : minorantTail => |f (m, false)| + |f (m, true)|)) : TailJets :=
  ⟨f, memℓp_gen (by
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa [tsum_fintype, Fintype.sum_bool, add_comm] using hsum)⟩

lemma norm_tailJetsOfFun (f : minorantTail × Bool → ℝ)
    (hsum : Summable (fun m : minorantTail => |f (m, false)| + |f (m, true)|)) :
    ‖tailJetsOfFun f hsum‖ = ∑' m : minorantTail, (|f (m, false)| + |f (m, true)|) :=
  tailJets_norm_eq (tailJetsOfFun f hsum)

/-! ### 6. Tail-to-finite operator `realB` (`‖realB‖ ≤ schurB = 340`) -/

/-- The raw slot-integral value/slope jet at node `s` with parameters `(minorantH, v)`. -/
def slotJetPair (w : TailJets) (v s Q D : ℝ) : ℝ × ℝ :=
  let val := ∑ j ∈ Finset.Icc (1 : ℤ) 15,
    (∫ t in minorantAtom (j - 1)..minorantAtom j,
      slotDensity (jetsToNodes 0 w) j t * waveLambda (minorantH : ℝ) t *
        Complex.exp (I * Real.pi * waveZeta (minorantH : ℝ) v t * s)).re
  let der := ∑ j ∈ Finset.Icc (1 : ℤ) 15,
    (∫ t in minorantAtom (j - 1)..minorantAtom j,
      slotDensity (jetsToNodes 0 w) j t * waveLambda (minorantH : ℝ) t *
        (I * Real.pi * waveZeta (minorantH : ℝ) v t) *
        Complex.exp (I * Real.pi * waveZeta (minorantH : ℝ) v t * s)).re
  (val / Q, (der - D * val) / Q)

private lemma slotDensity_add (w₁ w₂ : TailJets) (j : ℤ) (t : ℝ) :
    slotDensity (jetsToNodes 0 (w₁ + w₂)) j t =
      slotDensity (jetsToNodes 0 w₁) j t + slotDensity (jetsToNodes 0 w₂) j t := by
  have h1 := slotDensity_hasSum (jetsToNodes 0 w₁) j t
  have h2 := slotDensity_hasSum (jetsToNodes 0 w₂) j t
  have h12 := slotDensity_hasSum (jetsToNodes 0 (w₁ + w₂)) j t
  have hsum : HasSum (fun n : minorantTail =>
      ((jetsToNodes 0 (w₁ + w₂)).a n : ℂ) * tailDensityC j n.val t +
      ((jetsToNodes 0 (w₁ + w₂)).b n : ℂ) * tailDensityD j n.val t)
      (slotDensity (jetsToNodes 0 w₁) j t + slotDensity (jetsToNodes 0 w₂) j t) := by
    convert h1.add h2 using 1
    funext n
    simp only [jetsToNodes]
    change (((w₁ (n, false) + w₂ (n, false) : ℝ) : ℂ) * tailDensityC j n.val t +
        ((w₁ (n, true) + w₂ (n, true) : ℝ) : ℂ) * tailDensityD j n.val t) = _
    push_cast; ring
  exact h12.unique hsum

private lemma slotDensity_smul (r : ℝ) (w : TailJets) (j : ℤ) (t : ℝ) :
    slotDensity (jetsToNodes 0 (r • w)) j t =
      (r : ℂ) * slotDensity (jetsToNodes 0 w) j t := by
  have h1 := slotDensity_hasSum (jetsToNodes 0 w) j t
  have hr := slotDensity_hasSum (jetsToNodes 0 (r • w)) j t
  have hsum : HasSum (fun n : minorantTail =>
      ((jetsToNodes 0 (r • w)).a n : ℂ) * tailDensityC j n.val t +
      ((jetsToNodes 0 (r • w)).b n : ℂ) * tailDensityD j n.val t)
      ((r : ℂ) * slotDensity (jetsToNodes 0 w) j t) := by
    convert h1.mul_left (r : ℂ) using 1
    funext n
    simp only [jetsToNodes]
    change (((r * w (n, false) : ℝ) : ℂ) * tailDensityC j n.val t +
        ((r * w (n, true) : ℝ) : ℂ) * tailDensityD j n.val t) = _
    push_cast; ring
  exact hr.unique hsum

private lemma slotJetPair_add (w₁ w₂ : TailJets) (v s Q D : ℝ) :
    slotJetPair (w₁ + w₂) v s Q D =
      ((slotJetPair w₁ v s Q D).1 + (slotJetPair w₂ v s Q D).1,
       (slotJetPair w₁ v s Q D).2 + (slotJetPair w₂ v s Q D).2) := by
  have hk : (0 : ℝ) < minorantH := minorantH_pos
  have hcont_w (k : ℕ) : Continuous fun t : ℝ =>
      waveLambda (minorantH : ℝ) t * (I * Real.pi * waveZeta (minorantH : ℝ) v t) ^ k *
        Complex.exp (I * Real.pi * waveZeta (minorantH : ℝ) v t * s) := by
    have hden : ∀ t : ℝ, (minorantH : ℝ) ^ 2 + t ^ 2 ≠ 0 := fun t => by positivity
    have hdenC : ∀ t : ℝ, ((minorantH : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := fun t h =>
      hden t (by exact_mod_cast h)
    have hX : Continuous (waveX minorantH) := continuous_const.div (by fun_prop) hden
    have hlam : Continuous (waveLambda minorantH) :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).div
        (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.pow 2)))
        (fun t => mul_ne_zero (by exact_mod_cast triB_ne_zero) (hdenC t))
    have hzeta : Continuous (waveZeta minorantH v) :=
      ((Complex.continuous_ofReal.neg).mul (Complex.continuous_ofReal.comp hX)).add
        (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp hX)).sub continuous_const))
    fun_prop
  have hval : (slotJetPair (w₁ + w₂) v s Q D).1 = (slotJetPair w₁ v s Q D).1 + (slotJetPair w₂ v s Q D).1 := by
    unfold slotJetPair; dsimp only
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi1 : IntervalIntegrable (fun t => slotDensity (jetsToNodes 0 w₁) j t * waveLambda minorantH t *
        Complex.exp (I * Real.pi * waveZeta minorantH v t * s)) MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) := by
      have hc := (slotDensity_continuous (jetsToNodes 0 w₁) j).mul (hcont_w 0)
      exact (hc.congr fun t => by simp [mul_assoc]).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => slotDensity (jetsToNodes 0 w₂) j t * waveLambda minorantH t *
        Complex.exp (I * Real.pi * waveZeta minorantH v t * s)) MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) := by
      have hc := (slotDensity_continuous (jetsToNodes 0 w₂) j).mul (hcont_w 0)
      exact (hc.congr fun t => by simp [mul_assoc]).intervalIntegrable _ _
    rw [← Complex.add_re, ← intervalIntegral.integral_add hi1 hi2]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => by rw [slotDensity_add]; ring
  have hder : (slotJetPair (w₁ + w₂) v s Q D).2 = (slotJetPair w₁ v s Q D).2 + (slotJetPair w₂ v s Q D).2 := by
    have hsum_d :
        (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j,
            slotDensity (jetsToNodes 0 (w₁ + w₂)) j t * waveLambda minorantH t *
              (I * Real.pi * waveZeta minorantH v t) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re) =
        (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j,
            slotDensity (jetsToNodes 0 w₁) j t * waveLambda minorantH t *
              (I * Real.pi * waveZeta minorantH v t) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re) +
        (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j,
            slotDensity (jetsToNodes 0 w₂) j t * waveLambda minorantH t *
              (I * Real.pi * waveZeta minorantH v t) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hi1 : IntervalIntegrable (fun t => slotDensity (jetsToNodes 0 w₁) j t * waveLambda minorantH t *
          (I * Real.pi * waveZeta minorantH v t) *
          Complex.exp (I * Real.pi * waveZeta minorantH v t * s)) MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) := by
        have hc := (slotDensity_continuous (jetsToNodes 0 w₁) j).mul (hcont_w 1)
        exact (hc.congr fun t => by simp [mul_assoc]).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t => slotDensity (jetsToNodes 0 w₂) j t * waveLambda minorantH t *
          (I * Real.pi * waveZeta minorantH v t) *
          Complex.exp (I * Real.pi * waveZeta minorantH v t * s)) MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) := by
        have hc := (slotDensity_continuous (jetsToNodes 0 w₂) j).mul (hcont_w 1)
        exact (hc.congr fun t => by simp [mul_assoc]).intervalIntegrable _ _
      rw [← Complex.add_re, ← intervalIntegral.integral_add hi1 hi2]
      congr 1
      refine intervalIntegral.integral_congr fun t _ => by rw [slotDensity_add]; ring
    have hsum_v :
        (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j,
            slotDensity (jetsToNodes 0 (w₁ + w₂)) j t * waveLambda minorantH t *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re) =
        (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j,
            slotDensity (jetsToNodes 0 w₁) j t * waveLambda minorantH t *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re) +
        (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j,
            slotDensity (jetsToNodes 0 w₂) j t * waveLambda minorantH t *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hi1 : IntervalIntegrable (fun t => slotDensity (jetsToNodes 0 w₁) j t * waveLambda minorantH t *
          Complex.exp (I * Real.pi * waveZeta minorantH v t * s)) MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) := by
        have hc := (slotDensity_continuous (jetsToNodes 0 w₁) j).mul (hcont_w 0)
        exact (hc.congr fun t => by simp [mul_assoc]).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t => slotDensity (jetsToNodes 0 w₂) j t * waveLambda minorantH t *
          Complex.exp (I * Real.pi * waveZeta minorantH v t * s)) MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) := by
        have hc := (slotDensity_continuous (jetsToNodes 0 w₂) j).mul (hcont_w 0)
        exact (hc.congr fun t => by simp [mul_assoc]).intervalIntegrable _ _
      rw [← Complex.add_re, ← intervalIntegral.integral_add hi1 hi2]
      congr 1
      refine intervalIntegral.integral_congr fun t _ => by rw [slotDensity_add]; ring
    unfold slotJetPair; dsimp only
    rw [hsum_d, hsum_v]; ring
  exact Prod.ext hval hder

private lemma slotJetPair_smul (r : ℝ) (w : TailJets) (v s Q D : ℝ) :
    slotJetPair (r • w) v s Q D =
      (r * (slotJetPair w v s Q D).1, r * (slotJetPair w v s Q D).2) := by
  have hval : (slotJetPair (r • w) v s Q D).1 = r * (slotJetPair w v s Q D).1 := by
    unfold slotJetPair; dsimp only
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hre : r * (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
          Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re =
        ((r : ℂ) * ∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
            Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re := by
      rw [Complex.re_ofReal_mul]
    rw [hre, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => by rw [slotDensity_smul]; ring
  have hder : (slotJetPair (r • w) v s Q D).2 = r * (slotJetPair w v s Q D).2 := by
    have hsum_d :
        (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j,
            slotDensity (jetsToNodes 0 (r • w)) j t * waveLambda minorantH t *
              (I * Real.pi * waveZeta minorantH v t) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re) =
        r * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j,
            slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
              (I * Real.pi * waveZeta minorantH v t) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hre : r * (∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
            (I * Real.pi * waveZeta minorantH v t) *
            Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re =
          ((r : ℂ) * ∫ t in minorantAtom (j - 1)..minorantAtom j,
            slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
              (I * Real.pi * waveZeta minorantH v t) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re := by
        rw [Complex.re_ofReal_mul]
      rw [hre, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun t _ => by rw [slotDensity_smul]; ring
    have hsum_v :
        (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j,
            slotDensity (jetsToNodes 0 (r • w)) j t * waveLambda minorantH t *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re) =
        r * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j,
            slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hre : r * (∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
            Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re =
          ((r : ℂ) * ∫ t in minorantAtom (j - 1)..minorantAtom j,
            slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re := by
        rw [Complex.re_ofReal_mul]
      rw [hre, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun t _ => by rw [slotDensity_smul]; ring
    unfold slotJetPair; dsimp only
    rw [hsum_d, hsum_v]; ring
  exact Prod.ext hval hder

/-- Pointwise jet bound for `slotJetPair w v s Q D` in terms of `tailDensityC`/`tailDensityD`
and `jetEnvelope` at right slot endpoints `minorantAtom j`. -/
private lemma slotJetPair_norm_le (w : TailJets) {v s Q D : ℝ}
    (hv : v = (minorantH : ℝ) ∨ v = (minorantHH : ℝ)) (hs : 1 ≤ s) (hQ : 0 < Q) :
    |(slotJetPair w v s Q D).1| + |(slotJetPair w v s Q D).2| ≤
      ∑' m : minorantTail,
        (|w (m, false)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖) *
            jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ)) +
         |w (m, true)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖) *
            jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ))) := by
  have hk : (0 : ℝ) < minorantH := minorantH_pos
  have hQne : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hcont_w0 : Continuous fun t : ℝ =>
      waveLambda (minorantH : ℝ) t * Complex.exp (I * Real.pi * waveZeta (minorantH : ℝ) v t * s) := by
    have hden : ∀ t : ℝ, (minorantH : ℝ) ^ 2 + t ^ 2 ≠ 0 := fun t => by positivity
    have hdenC : ∀ t : ℝ, ((minorantH : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := fun t h =>
      hden t (by exact_mod_cast h)
    have hX : Continuous (waveX minorantH) := continuous_const.div (by fun_prop) hden
    have hlam : Continuous (waveLambda minorantH) :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).div
        (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.pow 2)))
        (fun t => mul_ne_zero (by exact_mod_cast triB_ne_zero) (hdenC t))
    have hzeta : Continuous (waveZeta minorantH v) :=
      ((Complex.continuous_ofReal.neg).mul (Complex.continuous_ofReal.comp hX)).add
        (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp hX)).sub continuous_const))
    fun_prop
  have hcont_w1 : Continuous fun t : ℝ =>
      waveLambda (minorantH : ℝ) t * (I * Real.pi * waveZeta (minorantH : ℝ) v t - (D : ℂ)) *
        Complex.exp (I * Real.pi * waveZeta (minorantH : ℝ) v t * s) := by
    have hden : ∀ t : ℝ, (minorantH : ℝ) ^ 2 + t ^ 2 ≠ 0 := fun t => by positivity
    have hdenC : ∀ t : ℝ, ((minorantH : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := fun t h =>
      hden t (by exact_mod_cast h)
    have hX : Continuous (waveX minorantH) := continuous_const.div (by fun_prop) hden
    have hlam : Continuous (waveLambda minorantH) :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).div
        (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.pow 2)))
        (fun t => mul_ne_zero (by exact_mod_cast triB_ne_zero) (hdenC t))
    have hzeta : Continuous (waveZeta minorantH v) :=
      ((Complex.continuous_ofReal.neg).mul (Complex.continuous_ofReal.comp hX)).add
        (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp hX)).sub continuous_const))
    fun_prop
  -- Expand both integrals as tsums over m : minorantTail using slotIntegral_hasSum_tail
  have hslot (j : ℤ) (hj : j ∈ Finset.Icc (1 : ℤ) 15) :
      |(∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes 0 w) j t *
          (waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s))).re| / Q +
      |(∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes 0 w) j t *
          (waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
            Complex.exp (I * Real.pi * waveZeta minorantH v t * s))).re| / Q ≤
      ∑' m : minorantTail,
        (|w (m, false)| * (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖) *
          jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ) +
         |w (m, true)| * (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖) *
          jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ)) := by
    have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
    have hs0 := slotIntegral_hasSum_tail (jetsToNodes 0 w) j _ hcont_w0
    have hs1 := slotIntegral_hasSum_tail (jetsToNodes 0 w) j _ hcont_w1
    have hj_mem := Finset.mem_Icc.mp hj
    have hpt_le (t : ℝ) (ht : t ∈ Set.Icc (minorantAtom (j - 1)) (minorantAtom j)) :
        ‖waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖ / Q +
        ‖waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
          Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖ / Q ≤
        jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ) := by
      have ht0 : 0 ≤ t := le_trans (by
        unfold minorantAtom
        have : (0 : ℝ) ≤ ((j - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ j - 1)
        exact div_nonneg this (by norm_num)) ht.1
      have ht56 : minorantAtom j ≤ 5 / 6 := by
        unfold minorantAtom
        have : (j : ℝ) ≤ 15 := by exact_mod_cast hj_mem.2
        linarith
      have h1 := wave_jet_le_envelope (k := minorantH) (v := v) (t := t) (n := s) hk (Q : ℂ) (D : ℂ) hQne
      have h2 := jetEnvelope_mono_right hv hs ht0 ht.2 ht56 (Q : ℂ) (D : ℂ)
      refine le_trans ?_ (h1.trans h2)
      unfold jetCorrection
      have h1eq : ‖(Q : ℂ)⁻¹ * -(waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s))‖ =
          ‖waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖ / Q := by
        rw [norm_mul, norm_inv, norm_neg, Complex.norm_real, Real.norm_of_nonneg hQ.le, inv_mul_eq_div]
      have h2eq : ‖(Q : ℂ)⁻¹ * ((D : ℂ) * (waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)) -
          waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s) *
            (I * Real.pi * waveZeta minorantH v t))‖ =
          ‖waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
            Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖ / Q := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hQ.le, inv_mul_eq_div, norm_sub_rev]
        congr 2; ring
      rw [h1eq, h2eq]
    have hterm_le (m : minorantTail) :
        ‖(w (m, false) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
            tailDensityC j m.val t * (waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s))) +
          (w (m, true) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
            tailDensityD j m.val t * (waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)))‖ / Q +
        ‖(w (m, false) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
            tailDensityC j m.val t * (waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s))) +
          (w (m, true) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
            tailDensityD j m.val t * (waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)))‖ / Q ≤
        |w (m, false)| * (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖) *
          jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ) +
        |w (m, true)| * (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖) *
          jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ) := by
      have hintC (g : ℝ → ℂ) (hg : Continuous g) :
          ‖∫ t in minorantAtom (j - 1)..minorantAtom j, tailDensityC j m.val t * g t‖ ≤
            ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖ * ‖g t‖ := by
        simpa [norm_mul] using intervalIntegral.norm_integral_le_integral_norm hab
          (f := fun t => tailDensityC j m.val t * g t)
      have hintD (g : ℝ → ℂ) (hg : Continuous g) :
          ‖∫ t in minorantAtom (j - 1)..minorantAtom j, tailDensityD j m.val t * g t‖ ≤
            ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖ * ‖g t‖ := by
        simpa [norm_mul] using intervalIntegral.norm_integral_le_integral_norm hab
          (f := fun t => tailDensityD j m.val t * g t)
      have htri0 := norm_add_le
        ((w (m, false) : ℂ) * ∫ t in minorantAtom (j - 1)..minorantAtom j,
          tailDensityC j m.val t * (waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)))
        ((w (m, true) : ℂ) * ∫ t in minorantAtom (j - 1)..minorantAtom j,
          tailDensityD j m.val t * (waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)))
      have htri1 := norm_add_le
        ((w (m, false) : ℂ) * ∫ t in minorantAtom (j - 1)..minorantAtom j,
          tailDensityC j m.val t * (waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
            Complex.exp (I * Real.pi * waveZeta minorantH v t * s)))
        ((w (m, true) : ℂ) * ∫ t in minorantAtom (j - 1)..minorantAtom j,
          tailDensityD j m.val t * (waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
            Complex.exp (I * Real.pi * waveZeta minorantH v t * s)))
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri0 htri1
      have hC_sum :
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖ *
            ‖waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖) / Q +
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖ *
            ‖waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖) / Q ≤
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖) *
            jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ) := by
        have hcC : Continuous (fun t => ‖tailDensityC j m.val t‖) := (tailDensityC_continuous j m.val).norm
        have hi0 : IntervalIntegrable (fun t => ‖tailDensityC j m.val t‖ *
            (‖waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖ / Q))
            MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) :=
          (hcC.mul (hcont_w0.norm.div_const Q)).intervalIntegrable _ _
        have hi1 : IntervalIntegrable (fun t => ‖tailDensityC j m.val t‖ *
            (‖waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖ / Q))
            MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) :=
          (hcC.mul (hcont_w1.norm.div_const Q)).intervalIntegrable _ _
        have hiR : IntervalIntegrable (fun t => ‖tailDensityC j m.val t‖ *
            jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ))
            MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) :=
          (hcC.mul continuous_const).intervalIntegrable _ _
        have hrew : (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖ *
              ‖waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖) / Q +
            (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖ *
              ‖waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
                Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖) / Q =
            ∫ t in minorantAtom (j - 1)..minorantAtom j,
              ‖tailDensityC j m.val t‖ *
                (‖waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖ / Q +
                 ‖waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
                  Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖ / Q) := by
          simp_rw [mul_add]
          rw [intervalIntegral.integral_add hi0 hi1]
          congr 1 <;> rw [← intervalIntegral.integral_div] <;>
            refine intervalIntegral.integral_congr fun t _ => by ring
        rw [hrew, ← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_mono_on hab (hi0.add hi1 |>.congr fun t => by simp [mul_add]) hiR
          fun t ht => mul_le_mul_of_nonneg_left (hpt_le t ht) (norm_nonneg _)
      have hD_sum :
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖ *
            ‖waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖) / Q +
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖ *
            ‖waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖) / Q ≤
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖) *
            jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ) := by
        have hcD : Continuous (fun t => ‖tailDensityD j m.val t‖) :=
          (by unfold tailDensityD; fun_prop : Continuous (tailDensityD j m.val)).norm
        have hi0 : IntervalIntegrable (fun t => ‖tailDensityD j m.val t‖ *
            (‖waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖ / Q))
            MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) :=
          (hcD.mul (hcont_w0.norm.div_const Q)).intervalIntegrable _ _
        have hi1 : IntervalIntegrable (fun t => ‖tailDensityD j m.val t‖ *
            (‖waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖ / Q))
            MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) :=
          (hcD.mul (hcont_w1.norm.div_const Q)).intervalIntegrable _ _
        have hiR : IntervalIntegrable (fun t => ‖tailDensityD j m.val t‖ *
            jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ))
            MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) :=
          (hcD.mul continuous_const).intervalIntegrable _ _
        have hrew : (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖ *
              ‖waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖) / Q +
            (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖ *
              ‖waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
                Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖) / Q =
            ∫ t in minorantAtom (j - 1)..minorantAtom j,
              ‖tailDensityD j m.val t‖ *
                (‖waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖ / Q +
                 ‖waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
                  Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖ / Q) := by
          simp_rw [mul_add]
          rw [intervalIntegral.integral_add hi0 hi1]
          congr 1 <;> rw [← intervalIntegral.integral_div] <;>
            refine intervalIntegral.integral_congr fun t _ => by ring
        rw [hrew, ← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_mono_on hab (hi0.add hi1 |>.congr fun t => by simp [mul_add]) hiR
          fun t ht => mul_le_mul_of_nonneg_left (hpt_le t ht) (norm_nonneg _)
      have h0' := htri0.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hintC _ hcont_w0) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hintD _ hcont_w0) (abs_nonneg _)))
      have h1' := htri1.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hintC _ hcont_w1) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hintD _ hcont_w1) (abs_nonneg _)))
      have hdiv0 := div_le_div_of_nonneg_right h0' hQ.le
      have hdiv1 := div_le_div_of_nonneg_right h1' hQ.le
      have hcomb := add_le_add hdiv0 hdiv1
      have hC_mul := mul_le_mul_of_nonneg_left hC_sum (abs_nonneg (w (m, false)))
      have hD_mul := mul_le_mul_of_nonneg_left hD_sum (abs_nonneg (w (m, true)))
      calc _ ≤ _ := hcomb
        _ = |w (m, false)| * ((∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖ *
              ‖waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖) / Q +
            (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖ *
              ‖waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
                Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖) / Q) +
            |w (m, true)| * ((∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖ *
              ‖waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖) / Q +
            (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖ *
              ‖waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
                Complex.exp (I * Real.pi * waveZeta minorantH v t * s)‖) / Q) := by ring
        _ ≤ _ := add_le_add hC_mul hD_mul
        _ = _ := by ring
    -- Summability of RHS over m : minorantTail
    have hRsum : Summable (fun m : minorantTail =>
        |w (m, false)| * (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖) *
          jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ) +
        |w (m, true)| * (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖) *
          jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ)) := by
      have hEnv_nn : 0 ≤ jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ) := by
        unfold jetEnvelope
        have hB : 2 * (minorantH : ℝ) * v ≤ (minorantB : ℝ) := by
          rcases hv with rfl | rfl <;> norm_num [minorantH, minorantHH, minorantB]
        exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (add_nonneg (add_nonneg (by norm_num) (norm_nonneg _)) (waveDamp_nonneg hB _)))
          (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      have hC_bd (m : minorantTail) :
          ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖ ≤ variationC j :=
        tailDensityC_variation j m.val
      have hD_bd (m : minorantTail) :
          ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖ ≤ variationD j :=
        tailDensityD_variation j m.val
      have hmaj : Summable (fun m : minorantTail =>
          |w (m, false)| * (variationC j * jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ)) +
          |w (m, true)| * (variationD j * jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ))) :=
        ((summable_lp_tail_factor w false).mul_right _).add ((summable_lp_tail_factor w true).mul_right _)
      refine Summable.of_nonneg_of_le (fun m => add_nonneg
        (mul_nonneg (mul_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _)) hEnv_nn)
        (mul_nonneg (mul_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _)) hEnv_nn))
        (fun m => add_le_add
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC_bd m) hEnv_nn) (abs_nonneg _))
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hD_bd m) hEnv_nn) (abs_nonneg _)))
        hmaj
    have hLsum : Summable (fun m : minorantTail =>
        ‖(w (m, false) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
            tailDensityC j m.val t * (waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s))) +
          (w (m, true) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
            tailDensityD j m.val t * (waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)))‖ / Q +
        ‖(w (m, false) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
            tailDensityC j m.val t * (waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s))) +
          (w (m, true) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
            tailDensityD j m.val t * (waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)))‖ / Q) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le hRsum
    have hL0 : Summable (fun m : minorantTail =>
        ‖(w (m, false) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
            tailDensityC j m.val t * (waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s))) +
          (w (m, true) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
            tailDensityD j m.val t * (waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)))‖) := by
      have h := Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => le_add_of_nonneg_right (by positivity)) hLsum
      simpa [div_mul_cancel₀ _ hQ.ne'] using h.mul_right Q
    have hL1 : Summable (fun m : minorantTail =>
        ‖(w (m, false) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
            tailDensityC j m.val t * (waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s))) +
          (w (m, true) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
            tailDensityD j m.val t * (waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s)))‖) := by
      have h := Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => le_add_of_nonneg_left (by positivity)) hLsum
      simpa [div_mul_cancel₀ _ hQ.ne'] using h.mul_right Q
    have hsplit_int (g : ℝ → ℂ) (hg : Continuous g) (m : minorantTail) :
        ∫ t in minorantAtom (j - 1)..minorantAtom j,
          (((jetsToNodes 0 w).a m : ℂ) * tailDensityC j m.val t +
            ((jetsToNodes 0 w).b m : ℂ) * tailDensityD j m.val t) * g t =
          (w (m, false) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j, tailDensityC j m.val t * g t) +
          (w (m, true) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j, tailDensityD j m.val t * g t) := by
      have hC : IntervalIntegrable (fun t => (w (m, false) : ℂ) * (tailDensityC j m.val t * g t))
          MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) :=
        (continuous_const.mul ((tailDensityC_continuous j m.val).mul hg)).intervalIntegrable _ _
      have hD : IntervalIntegrable (fun t => (w (m, true) : ℂ) * (tailDensityD j m.val t * g t))
          MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) :=
        (continuous_const.mul ((by unfold tailDensityD; fun_prop : Continuous (tailDensityD j m.val)).mul hg)).intervalIntegrable _ _
      have hcongr : ∀ t, (((jetsToNodes 0 w).a m : ℂ) * tailDensityC j m.val t +
            ((jetsToNodes 0 w).b m : ℂ) * tailDensityD j m.val t) * g t =
          (w (m, false) : ℂ) * (tailDensityC j m.val t * g t) +
          (w (m, true) : ℂ) * (tailDensityD j m.val t * g t) := fun t => by
        simp only [jetsToNodes]; ring
      simp_rw [hcongr]
      rw [intervalIntegral.integral_add hC hD, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hre0 : |(∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes 0 w) j t * (waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s))).re| / Q ≤
        ∑' m : minorantTail,
          ‖(w (m, false) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
              tailDensityC j m.val t * (waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s))) +
            (w (m, true) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
              tailDensityD j m.val t * (waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)))‖ / Q := by
      rw [tsum_div_const]
      refine div_le_div_of_nonneg_right ?_ hQ.le
      rw [← hs0.tsum_eq]
      simp_rw [hsplit_int _ hcont_w0]
      exact (Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm hL0)
    have hre1 : |(∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes 0 w) j t * (waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
          Complex.exp (I * Real.pi * waveZeta minorantH v t * s))).re| / Q ≤
        ∑' m : minorantTail,
          ‖(w (m, false) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
              tailDensityC j m.val t * (waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
                Complex.exp (I * Real.pi * waveZeta minorantH v t * s))) +
            (w (m, true) : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
              tailDensityD j m.val t * (waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
                Complex.exp (I * Real.pi * waveZeta minorantH v t * s)))‖ / Q := by
      rw [tsum_div_const]
      refine div_le_div_of_nonneg_right ?_ hQ.le
      rw [← hs1.tsum_eq]
      simp_rw [hsplit_int _ hcont_w1]
      exact (Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm hL1)
    calc _ ≤ _ := add_le_add hre0 hre1
      _ = _ := ((hL0.div_const Q).tsum_add (hL1.div_const Q)).symm
      _ ≤ _ := hLsum.tsum_le_tsum hterm_le hRsum
  -- Combine over j ∈ Icc 1 15
  unfold slotJetPair; dsimp only
  have hval_le : |∑ j ∈ Finset.Icc (1 : ℤ) 15,
      (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
          Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re| / Q ≤
      ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        |(∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity (jetsToNodes 0 w) j t *
            (waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s))).re| / Q := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) hQ.le
    refine Finset.sum_congr rfl fun j _ => by congr 2; refine intervalIntegral.integral_congr fun t _ => by ring
  have hder_le : |(∑ j ∈ Finset.Icc (1 : ℤ) 15,
        (∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
            (I * Real.pi * waveZeta minorantH v t) *
            Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re) -
      D * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
        (∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
            Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re)| / Q ≤
      ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        |(∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity (jetsToNodes 0 w) j t *
            (waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s))).re| / Q := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) hQ.le
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi0 : IntervalIntegrable (fun t => slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
        (I * Real.pi * waveZeta minorantH v t) * Complex.exp (I * Real.pi * waveZeta minorantH v t * s))
        MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) := by
      have hc : Continuous (fun t => slotDensity (jetsToNodes 0 w) j t *
          (waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
            Complex.exp (I * Real.pi * waveZeta minorantH v t * s) +
           (D : ℂ) * (waveLambda minorantH t * Complex.exp (I * Real.pi * waveZeta minorantH v t * s)))) :=
        (slotDensity_continuous (jetsToNodes 0 w) j).mul (hcont_w1.add (continuous_const.mul hcont_w0))
      exact (hc.congr fun t => by ring).intervalIntegrable _ _
    have hi1 : IntervalIntegrable (fun t => (D : ℂ) * (slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
        Complex.exp (I * Real.pi * waveZeta minorantH v t * s)))
        MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) :=
      (continuous_const.mul (((slotDensity_continuous (jetsToNodes 0 w) j).mul hcont_w0).congr fun t => by
        dsimp only [Pi.mul_apply]; ring)).intervalIntegrable _ _
    have hsub : (∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
            (I * Real.pi * waveZeta minorantH v t) *
            Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re -
        D * (∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
            Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re =
        (∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity (jetsToNodes 0 w) j t *
            (waveLambda minorantH t * (I * Real.pi * waveZeta minorantH v t - (D : ℂ)) *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s))).re := by
      have hreD : D * (∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
            Complex.exp (I * Real.pi * waveZeta minorantH v t * s)).re =
          (∫ t in minorantAtom (j - 1)..minorantAtom j,
            (D : ℂ) * (slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
              Complex.exp (I * Real.pi * waveZeta minorantH v t * s))).re := by
        rw [intervalIntegral.integral_const_mul, Complex.re_ofReal_mul]
      rw [hreD, ← Complex.sub_re, ← intervalIntegral.integral_sub hi0 hi1]
      congr 1; refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hsub]
  rw [abs_div, abs_div, abs_of_pos hQ]
  refine (add_le_add hval_le hder_le).trans ?_
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun j hj => hslot j hj).trans ?_
  have htsum_eq :
      ∑ j ∈ Finset.Icc (1 : ℤ) 15, ∑' m : minorantTail,
        (|w (m, false)| * (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖) *
          jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ) +
         |w (m, true)| * (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖) *
          jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ)) =
      ∑' m : minorantTail,
        (|w (m, false)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖) *
            jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ)) +
         |w (m, true)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖) *
            jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ))) := by
    have hsum_j (j : ℤ) (hj : j ∈ Finset.Icc (1 : ℤ) 15) :
        Summable (fun m : minorantTail =>
          |w (m, false)| * (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖) *
            jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ) +
          |w (m, true)| * (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖) *
            jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ)) := by
      have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
      have hEnv_nn : 0 ≤ jetEnvelope (minorantH : ℝ) v s (minorantAtom j) (Q : ℂ) (D : ℂ) := by
        unfold jetEnvelope
        have hB : 2 * (minorantH : ℝ) * v ≤ (minorantB : ℝ) := by
          rcases hv with rfl | rfl <;> norm_num [minorantH, minorantHH, minorantB]
        exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (add_nonneg (add_nonneg (by norm_num) (norm_nonneg _)) (waveDamp_nonneg hB _)))
          (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      refine Summable.of_nonneg_of_le (fun m => add_nonneg
        (mul_nonneg (mul_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _)) hEnv_nn)
        (mul_nonneg (mul_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _)) hEnv_nn))
        (fun m => add_le_add
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (tailDensityC_variation j m.val) hEnv_nn) (abs_nonneg _))
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (tailDensityD_variation j m.val) hEnv_nn) (abs_nonneg _)))
        (((summable_lp_tail_factor w false).mul_right _).add ((summable_lp_tail_factor w true).mul_right _))
    rw [← Summable.tsum_finsetSum hsum_j]
    refine tsum_congr fun m => ?_
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
  exact htsum_eq.le

private def realBLinear : TailJets →ₗ[ℝ] FiniteJets where
  toFun w := ⟨fun ⟨n, b⟩ =>
    let p := slotJetPair w (minorantHH : ℝ) (n.val : ℝ) (minorantQN n.val) (minorantDN n.val)
    if b then -p.2 else -p.1, Memℓp.all _⟩
  map_add' w₁ w₂ := by
    apply lp.ext; funext ⟨n, b⟩
    change (if b then -(slotJetPair (w₁ + w₂) _ _ _ _).2 else -(slotJetPair (w₁ + w₂) _ _ _ _).1) =
      (if b then -(slotJetPair w₁ _ _ _ _).2 else -(slotJetPair w₁ _ _ _ _).1) +
      (if b then -(slotJetPair w₂ _ _ _ _).2 else -(slotJetPair w₂ _ _ _ _).1)
    rw [slotJetPair_add]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  map_smul' r w := by
    apply lp.ext; funext ⟨n, b⟩
    change (if b then -(slotJetPair (r • w) _ _ _ _).2 else -(slotJetPair (r • w) _ _ _ _).1) =
      r * (if b then -(slotJetPair w _ _ _ _).2 else -(slotJetPair w _ _ _ _).1)
    rw [slotJetPair_smul]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

private lemma realBLinear_bound (w : TailJets) : ‖realBLinear w‖ ≤ schurB * ‖w‖ := by
  have hnorm : ‖realBLinear w‖ = ∑ n : minorantNodes,
      (|(slotJetPair w (minorantHH : ℝ) (n.val : ℝ) (minorantQN n.val) (minorantDN n.val)).1| +
       |(slotJetPair w (minorantHH : ℝ) (n.val : ℝ) (minorantQN n.val) (minorantDN n.val)).2|) := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, Real.norm_eq_abs, tsum_fintype]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [Fintype.sum_bool, realBLinear, add_comm]
  rw [hnorm]
  have hnode (n : minorantNodes) :
      |(slotJetPair w (minorantHH : ℝ) (n.val : ℝ) (minorantQN n.val) (minorantDN n.val)).1| +
      |(slotJetPair w (minorantHH : ℝ) (n.val : ℝ) (minorantQN n.val) (minorantDN n.val)).2| ≤
      ∑' m : minorantTail,
        (|w (m, false)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖) *
            atomEndpointWeight n j) +
         |w (m, true)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖) *
            atomEndpointWeight n j)) := by
    have hn_res : n.val ∈ shellResidues := by
      have hn := n.property; fin_cases n <;> decide
    have hn_pos : (1 : ℝ) ≤ (n.val : ℝ) := by
      have hn := n.property; fin_cases n <;> norm_num
    have hQpos : 0 < minorantQN n.val := minorantQN_pos_of_res hn_res
    have h1 := slotJetPair_norm_le w (D := minorantDN n.val) (Or.inr rfl) hn_pos hQpos
    have hQeq : minorantQN n.val = fourierQN n.val := (fourierQN_eq_minorantQN hn_res).symm
    have hDeq : minorantDN n.val = fourierDN n.val := (fourierDN_eq_minorantDN hn_res).symm
    simpa only [atomEndpointWeight, hQeq, hDeq] using h1
  have hsum_n (n : minorantNodes) : Summable (fun m : minorantTail =>
      |w (m, false)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
        (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖) * atomEndpointWeight n j) +
      |w (m, true)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
        (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖) * atomEndpointWeight n j)) := by
    refine Summable.of_nonneg_of_le (fun m => add_nonneg
      (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (intervalIntegral.integral_nonneg (by unfold minorantAtom; push_cast; linarith) fun _ _ => norm_nonneg _)
          (atomEndpointWeight_nonneg n j)))
      (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (intervalIntegral.integral_nonneg (by unfold minorantAtom; push_cast; linarith) fun _ _ => norm_nonneg _)
          (atomEndpointWeight_nonneg n j))))
      (fun m => add_le_add
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (tailDensityC_variation j m.val) (atomEndpointWeight_nonneg n j)) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (tailDensityD_variation j m.val) (atomEndpointWeight_nonneg n j)) (abs_nonneg _)))
      (((summable_lp_tail_factor w false).mul_right _).add ((summable_lp_tail_factor w true).mul_right _))
  have hgain_le : densityBGain ≤ schurB := by
    have h1 := densityBGain_le_psiFW PsiFinite_le_psiFW.proved
    have h2 : (psiFW.hi : ℝ) / scale < 335 := psi_fW_lt
    unfold schurB; linarith
  have htot_sum : Summable (fun m : minorantTail =>
      ∑ n : minorantNodes,
        (|w (m, false)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖) * atomEndpointWeight n j) +
         |w (m, true)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖) * atomEndpointWeight n j))) :=
    summable_sum fun n _ => hsum_n n
  have hschur_sum : Summable (fun m : minorantTail => schurB * (|w (m, false)| + |w (m, true)|)) :=
    ((summable_lp_tail_factor w false).add (summable_lp_tail_factor w true)).mul_left schurB
  calc ∑ n : minorantNodes,
        (|(slotJetPair w (minorantHH : ℝ) (n.val : ℝ) (minorantQN n.val) (minorantDN n.val)).1| +
         |(slotJetPair w (minorantHH : ℝ) (n.val : ℝ) (minorantQN n.val) (minorantDN n.val)).2|)
      ≤ ∑ n : minorantNodes, ∑' m : minorantTail,
          (|w (m, false)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
            (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖) * atomEndpointWeight n j) +
           |w (m, true)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
            (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖) * atomEndpointWeight n j)) :=
        Finset.sum_le_sum fun n _ => hnode n
    _ = ∑' m : minorantTail, ∑ n : minorantNodes,
          (|w (m, false)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
            (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j m.val t‖) * atomEndpointWeight n j) +
           |w (m, true)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
            (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j m.val t‖) * atomEndpointWeight n j)) :=
        (Summable.tsum_finsetSum fun n _ => hsum_n n).symm
    _ ≤ ∑' m : minorantTail, schurB * (|w (m, false)| + |w (m, true)|) := by
        refine htot_sum.tsum_le_tsum (fun m => ?_) hschur_sum
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hC := (density_columnC_le_gain m.val).trans hgain_le
        have hD := (density_columnD_le_gain m.val).trans hgain_le
        have := add_le_add (mul_le_mul_of_nonneg_left hC (abs_nonneg (w (m, false))))
          (mul_le_mul_of_nonneg_left hD (abs_nonneg (w (m, true))))
        linarith
    _ = schurB * ‖w‖ := by rw [tsum_mul_left, tailJets_norm_eq]

def realB : TailJets →L[ℝ] FiniteJets :=
  realBLinear.mkContinuous schurB realBLinear_bound

lemma realB_norm_le : ‖realB‖ ≤ schurB :=
  realBLinear.mkContinuous_norm_le (by norm_num [schurB]) realBLinear_bound

/-! ### 7. Own-side finite-to-tail operator `realA_own` and fixed `realA_own_c0` -/

private lemma geom_eta_36_sum (r : ℕ) :
    Summable (fun k : ℕ => Real.exp (-(Real.pi * (minorantEta : ℝ)) * (r + 36 * (k + 1) : ℕ))) ∧
    ∑' k : ℕ, Real.exp (-(Real.pi * (minorantEta : ℝ)) * (r + 36 * (k + 1) : ℕ)) ≤
      1 / (Real.exp (36 * Real.pi / 5) - 1) := by
  have hα : 0 < 36 * Real.pi / 5 := by positivity
  have hlt1 : Real.exp (-(36 * Real.pi / 5)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrew (k : ℕ) : Real.exp (-(Real.pi * (minorantEta : ℝ)) * (r + 36 * (k + 1) : ℕ)) =
      (Real.exp (-(Real.pi * (minorantEta : ℝ) * r)) * Real.exp (-(36 * Real.pi / 5))) *
        (Real.exp (-(36 * Real.pi / 5))) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; unfold minorantEta; push_cast; ring
  simp_rw [hrew]
  have hsum := (summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).mul_left
    (Real.exp (-(Real.pi * (minorantEta : ℝ) * r)) * Real.exp (-(36 * Real.pi / 5)))
  refine ⟨hsum, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt1]
  have hr_le : Real.exp (-(Real.pi * (minorantEta : ℝ) * r)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnn : 0 ≤ Real.pi * (minorantEta : ℝ) * r := by unfold minorantEta; positivity
    linarith
  have hden : 0 < 1 - Real.exp (-(36 * Real.pi / 5)) := by linarith
  have hfrac : Real.exp (-(36 * Real.pi / 5)) / (1 - Real.exp (-(36 * Real.pi / 5))) =
      1 / (Real.exp (36 * Real.pi / 5) - 1) := by
    rw [Real.exp_neg]
    have hepos : 0 < Real.exp (36 * Real.pi / 5) := Real.exp_pos _
    have hgt1 : 1 < Real.exp (36 * Real.pi / 5) := Real.one_lt_exp_iff.mpr hα
    field_simp [hepos.ne', (sub_pos.mpr hgt1).ne']
  rw [mul_assoc, ← div_eq_mul_inv, hfrac]
  exact mul_le_of_le_one_left (div_nonneg zero_le_one (sub_nonneg.mpr (Real.one_le_exp hα.le))) hr_le

private lemma ownSide_tail_sum {r : ℕ} (hr : r ∈ minorantNodes ∨ r = 0) (c d : ℝ) :
    Summable (fun m : minorantTail =>
      if m.val % 36 = r then
        Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * (|c| + |d - Real.pi * (minorantEta : ℝ) * c|)
      else 0) ∧
    (∑' m : minorantTail,
      if m.val % 36 = r then
        Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * (|c| + |d - Real.pi * (minorantEta : ℝ) * c|)
      else 0) ≤
      ((1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1)) * (|c| + |d|) := by
  have hr_res : r ∈ shellResidues := by
    rcases hr with h | rfl
    · have : ∀ x ∈ minorantNodes, x ∈ shellResidues := by decide
      exact this r h
    · decide
  have hr36 : r < 36 := by
    have : ∀ x ∈ shellResidues, x < 36 := by decide
    exact this r hr_res
  let f : minorantTail → ℝ := fun m =>
    if m.val % 36 = r then
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * (|c| + |d - Real.pi * (minorantEta : ℝ) * c|)
    else 0
  have heq_sub : ∀ k : ℕ, (r + 36 * (k + 1)) ∈ minorantTail := fun k => by
    have hmod : (r + 36 * (k + 1)) % 36 = r := by omega
    refine ⟨⟨by omega, by rwa [hmod]⟩, ?_⟩
    intro hmem
    have hle : r + 36 * (k + 1) ≤ 21 := by
      have : ∀ x ∈ minorantNodes, x ≤ 21 := by decide
      exact this _ hmem
    omega
  let emb : ℕ → minorantTail := fun k => ⟨r + 36 * (k + 1), heq_sub k⟩
  have hemb_inj : Function.Injective emb := fun a b h => by
    have hv := congrArg Subtype.val h; dsimp [emb] at hv; omega
  have hsupp : ∀ m : minorantTail, f m ≠ 0 → m ∈ Set.range emb := by
    intro m hm
    have hmod : m.val % 36 = r := by
      by_contra hne; exact hm (if_neg hne)
    have hdiv_pos : 1 ≤ m.val / 36 := by
      by_contra h0
      have hlt : m.val < 36 := by omega
      have hm_eq : m.val = r := by omega
      rcases hr with hmem | rfl
      · exact m.property.2 (hm_eq ▸ hmem)
      · have := m.property.1.1; omega
    exact ⟨m.val / 36 - 1, Subtype.ext (by dsimp [emb]; omega)⟩
  have hgeom := geom_eta_36_sum r
  have hcomp_eq (k : ℕ) : f (emb k) =
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * (r + 36 * (k + 1) : ℕ)) *
        (|c| + |d - Real.pi * (minorantEta : ℝ) * c|) := by
    have hmod : (emb k).val % 36 = r := by dsimp [emb]; omega
    simp [f, emb, hmod]
  have hcomp_sum : Summable (f ∘ emb) := by
    simpa only [Function.comp_def, hcomp_eq] using hgeom.1.mul_right (|c| + |d - Real.pi * (minorantEta : ℝ) * c|)
  have hsupp' : ∀ m ∉ Set.range emb, f m = 0 := fun m hm => by_contra fun hne => hm (hsupp m hne)
  have hsupp_sub : Function.support f ⊆ Set.range emb := fun m hm => hsupp m hm
  have hf_sum : Summable f :=
    (Function.Injective.summable_iff hemb_inj hsupp').mp hcomp_sum
  refine ⟨hf_sum, ?_⟩
  rw [← Function.Injective.tsum_eq hemb_inj hsupp_sub]
  simp_rw [hcomp_eq, tsum_mul_right]
  have htri : |c| + |d - Real.pi * (minorantEta : ℝ) * c| ≤ (1 + Real.pi / 5) * (|c| + |d|) := by
    have h1 : |d - Real.pi * (minorantEta : ℝ) * c| ≤ |d| + (Real.pi / 5) * |c| := by
      have h := abs_sub d (Real.pi * (minorantEta : ℝ) * c)
      have heta : (0 : ℝ) < (minorantEta : ℝ) := by unfold minorantEta; norm_num
      have hpi : |Real.pi * (minorantEta : ℝ) * c| = (Real.pi / 5) * |c| := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos heta]
        unfold minorantEta; push_cast; ring
      linarith
    have hpi_nn : 0 ≤ Real.pi / 5 := by positivity
    nlinarith [abs_nonneg c, abs_nonneg d]
  have hden_pos : 0 < Real.exp (36 * Real.pi / 5) - 1 := by
    have : 1 < Real.exp (36 * Real.pi / 5) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  have hprod := mul_le_mul hgeom.2 htri (by positivity) (div_nonneg zero_le_one hden_pos.le)
  linarith [show (1 / (Real.exp (36 * Real.pi / 5) - 1)) * ((1 + Real.pi / 5) * (|c| + |d|)) =
      ((1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1)) * (|c| + |d|) by ring]

private def realA_own_fun (u : FiniteJets) (x : minorantTail × Bool) : ℝ :=
  let r := x.1.val % 36
  let e := Real.exp (-(Real.pi * (minorantEta : ℝ)) * x.1.val)
  if h : r ∈ minorantNodes then
    if x.2 then e * (u (⟨r, h⟩, true) - Real.pi * (minorantEta : ℝ) * u (⟨r, h⟩, false))
    else e * u (⟨r, h⟩, false)
  else 0

private lemma realA_own_summable_and_bound (u : FiniteJets) :
    Summable (fun m : minorantTail => |realA_own_fun u (m, false)| + |realA_own_fun u (m, true)|) ∧
    (∑' m : minorantTail, (|realA_own_fun u (m, false)| + |realA_own_fun u (m, true)|)) ≤
      ((1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1)) * ‖u‖ := by
  have hdecomp (m : minorantTail) :
      |realA_own_fun u (m, false)| + |realA_own_fun u (m, true)| =
        ∑ n : minorantNodes,
          if m.val % 36 = n.val then
            Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) *
              (|u (n, false)| + |u (n, true) - Real.pi * (minorantEta : ℝ) * u (n, false)|)
          else 0 := by
    unfold realA_own_fun
    by_cases h : m.val % 36 ∈ minorantNodes
    · rw [dif_pos h, dif_pos h, if_neg Bool.false_ne_true, if_pos rfl,
        abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_add]
      rw [Finset.sum_eq_single (⟨m.val % 36, h⟩ : minorantNodes)]
      · simp
      · intro n _ hne; have : m.val % 36 ≠ n.val := fun hv => hne (Subtype.ext hv.symm); simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dif_neg h, dif_neg h, abs_zero, add_zero]
      symm
      refine Finset.sum_eq_zero fun n _ => ?_
      have hne : m.val % 36 ≠ n.val := fun hv => h (hv ▸ n.property)
      simp [hne]
  simp_rw [hdecomp]
  have hsum_n (n : minorantNodes) := ownSide_tail_sum (Or.inl n.property) (u (n, false)) (u (n, true))
  refine ⟨summable_sum fun n _ => (hsum_n n).1, ?_⟩
  rw [Summable.tsum_finsetSum fun n _ => (hsum_n n).1]
  have hnorm_u : ‖u‖ = ∑ n : minorantNodes, (|u (n, false)| + |u (n, true)|) := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, Real.norm_eq_abs, tsum_fintype]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ => by simp [Fintype.sum_bool, add_comm]
  rw [hnorm_u, Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => (hsum_n n).2

private def realA_ownLinear : FiniteJets →ₗ[ℝ] TailJets where
  toFun u := tailJetsOfFun (realA_own_fun u) (realA_own_summable_and_bound u).1
  map_add' u₁ u₂ := by
    apply lp.ext; funext ⟨m, b⟩
    change realA_own_fun (u₁ + u₂) (m, b) = realA_own_fun u₁ (m, b) + realA_own_fun u₂ (m, b)
    unfold realA_own_fun
    dsimp only
    by_cases h : m.val % 36 ∈ minorantNodes
    · rw [dif_pos h, dif_pos h, dif_pos h]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, lp.coeFn_add, Pi.add_apply] <;> ring
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  map_smul' r u := by
    apply lp.ext; funext ⟨m, b⟩
    change realA_own_fun (r • u) (m, b) = r * realA_own_fun u (m, b)
    unfold realA_own_fun
    dsimp only
    by_cases h : m.val % 36 ∈ minorantNodes
    · rw [dif_pos h, dif_pos h]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] <;> ring
    · rw [dif_neg h, dif_neg h, mul_zero]

def realA_own : FiniteJets →L[ℝ] TailJets :=
  realA_ownLinear.mkContinuous ((1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1))
    (fun u => by
      change ‖tailJetsOfFun (realA_own_fun u) (realA_own_summable_and_bound u).1‖ ≤ _
      rw [norm_tailJetsOfFun]
      exact (realA_own_summable_and_bound u).2)

lemma realA_own_norm_le :
    ‖realA_own‖ ≤ (1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1) := by
  have hden : 0 < Real.exp (36 * Real.pi / 5) - 1 := by
    have : 1 < Real.exp (36 * Real.pi / 5) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  exact realA_ownLinear.mkContinuous_norm_le (div_nonneg (by positivity) hden.le) _

private def realA_own_c0_fun (x : minorantTail × Bool) : ℝ :=
  let e := Real.exp (-(Real.pi * (minorantEta : ℝ)) * x.1.val)
  if x.1.val % 36 = 0 then
    if x.2 then e * (-Real.pi * (minorantEta : ℝ) * (minorantC0 : ℝ))
    else e * (minorantC0 : ℝ)
  else 0

private lemma realA_own_c0_summable_and_bound :
    Summable (fun m : minorantTail => |realA_own_c0_fun (m, false)| + |realA_own_c0_fun (m, true)|) ∧
    (∑' m : minorantTail, (|realA_own_c0_fun (m, false)| + |realA_own_c0_fun (m, true)|)) ≤
      ((1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1)) * |(minorantC0 : ℝ)| := by
  have h0 := ownSide_tail_sum (Or.inr rfl) (minorantC0 : ℝ) 0
  have heq (m : minorantTail) :
      |realA_own_c0_fun (m, false)| + |realA_own_c0_fun (m, true)| =
        if m.val % 36 = 0 then
          Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) *
            (|(minorantC0 : ℝ)| + |0 - Real.pi * (minorantEta : ℝ) * (minorantC0 : ℝ)|)
        else 0 := by
    unfold realA_own_c0_fun
    by_cases h : m.val % 36 = 0
    · rw [if_pos h, if_pos h, if_pos h, if_neg Bool.false_ne_true, if_pos rfl,
        abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_add]
      congr 2; ring
    · simp [h]
  simp_rw [heq]
  exact ⟨h0.1, by simpa using h0.2⟩

def realA_own_c0 : TailJets :=
  tailJetsOfFun realA_own_c0_fun realA_own_c0_summable_and_bound.1

lemma realA_own_c0_norm_le :
    ‖realA_own_c0‖ ≤ ((1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1)) * |(minorantC0 : ℝ)| := by
  rw [realA_own_c0, norm_tailJetsOfFun]
  exact realA_own_c0_summable_and_bound.2

/-! ### 8. Opposite-side finite-to-tail operator `realC_opp`, fixed `realC_opp_c0`, and `realC_v` -/

/-- Tail jet of a single 16-atom complex spectral column `col` with wave parameters `(κ, minorantH)`. -/
def colTailJetFun (κ : ℝ) (col : Fin 16 → ℂ) (x : minorantTail × Bool) : ℝ :=
  let r := x.1.val % 36
  let Q := minorantQN r
  let D := minorantDN r
  let val := ∑ j : Fin 16,
    (col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
      Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * x.1.val)).re
  let der := ∑ j : Fin 16,
    (col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
      (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ))) *
      Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * x.1.val)).re
  if x.2 then (der - D * val) / Q else val / Q

private lemma colTailJetFun_norm_le {κ : ℝ} (hκ : 0 < κ) (col : Fin 16 → ℂ) (m : minorantTail) :
    |colTailJetFun κ col (m, false)| + |colTailJetFun κ col (m, true)| ≤
      ∑ j : Fin 16,
        jetEnvelope κ (minorantH : ℝ) (m.val : ℝ) (minorantAtom (j.val : ℤ))
          (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ) * ‖col j‖ := by
  have hQpos : 0 < minorantQN (m.val % 36) := minorantQN_pos_of_res m.property.1.2
  have hQne : (minorantQN (m.val % 36) : ℂ) ≠ 0 := by exact_mod_cast hQpos.ne'
  unfold colTailJetFun
  simp only [Bool.false_eq_true, ↓reduceIte, abs_div, abs_of_pos hQpos]
  rw [← add_div]
  have hsum_v : |∑ j : Fin 16,
      (col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val)).re| ≤
      ∑ j : Fin 16, ‖col j‖ *
        ‖waveLambda κ (minorantAtom (j.val : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val)‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (Complex.abs_re_le_norm _).trans (by rw [mul_assoc, norm_mul])
  have hsum_d : |(∑ j : Fin 16,
      (col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ))) *
        Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val)).re) -
      minorantDN (m.val % 36) * (∑ j : Fin 16,
      (col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val)).re)| ≤
      ∑ j : Fin 16, ‖col j‖ *
        ‖waveLambda κ (minorantAtom (j.val : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val) *
          (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ))) -
        (minorantDN (m.val % 36) : ℂ) *
          (waveLambda κ (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val))‖ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hre : (col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ))) *
        Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val)).re -
        minorantDN (m.val % 36) *
          (col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val)).re =
        (col j * (waveLambda κ (minorantAtom (j.val : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val) *
          (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ))) -
        (minorantDN (m.val % 36) : ℂ) *
          (waveLambda κ (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val)))).re := by
      have hD : minorantDN (m.val % 36) *
          (col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val)).re =
          ((minorantDN (m.val % 36) : ℂ) * (col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val))).re := by
        rw [Complex.re_ofReal_mul]
      rw [hD, ← Complex.sub_re]; congr 1; ring
    rw [hre]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul])
  refine (div_le_div_of_nonneg_right (add_le_add hsum_v hsum_d) hQpos.le).trans ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have hw := wave_jet_le_envelope (k := κ) (v := (minorantH : ℝ)) (t := minorantAtom (j.val : ℤ))
    (n := (m.val : ℝ)) hκ (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ) hQne
  unfold jetCorrection at hw
  have h1eq : ‖(minorantQN (m.val % 36) : ℂ)⁻¹ * -(waveLambda κ (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * ((m.val : ℝ) : ℂ)))‖ =
      ‖waveLambda κ (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val)‖ / minorantQN (m.val % 36) := by
    rw [norm_mul, norm_inv, norm_neg, Complex.norm_real, Real.norm_of_nonneg hQpos.le, inv_mul_eq_div]
    simp only [Complex.ofReal_natCast]
  have h2eq : ‖(minorantQN (m.val % 36) : ℂ)⁻¹ *
      ((minorantDN (m.val % 36) : ℂ) *
        (waveLambda κ (minorantAtom (j.val : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * ((m.val : ℝ) : ℂ))) -
      waveLambda κ (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * ((m.val : ℝ) : ℂ)) *
        (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ))))‖ =
      ‖(minorantDN (m.val % 36) : ℂ) *
        (waveLambda κ (minorantAtom (j.val : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val)) -
      waveLambda κ (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val) *
        (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)))‖ / minorantQN (m.val % 36) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hQpos.le, inv_mul_eq_div]
    simp only [Complex.ofReal_natCast]
  rw [h1eq, h2eq] at hw
  have hrev : ‖waveLambda κ (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val) *
        (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ))) -
      (minorantDN (m.val % 36) : ℂ) *
        (waveLambda κ (minorantAtom (j.val : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val))‖ =
      ‖(minorantDN (m.val % 36) : ℂ) *
        (waveLambda κ (minorantAtom (j.val : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val)) -
      waveLambda κ (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val) *
        (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)))‖ :=
    norm_sub_rev _ _
  rw [hrev]
  have hmul := mul_le_mul_of_nonneg_left hw (norm_nonneg (col j))
  calc _ = ‖col j‖ * (‖waveLambda κ (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val)‖ / minorantQN (m.val % 36) +
      ‖(minorantDN (m.val % 36) : ℂ) *
        (waveLambda κ (minorantAtom (j.val : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val)) -
      waveLambda κ (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * m.val) *
        (I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j.val : ℤ)))‖ / minorantQN (m.val % 36)) := by ring
    _ ≤ ‖col j‖ * jetEnvelope κ (minorantH : ℝ) (m.val : ℝ) (minorantAtom (j.val : ℤ))
          (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ) := hmul
    _ = _ := mul_comm _ _

private lemma tailJetRowSum_summable (κ : ℝ) (hκ : κ = (minorantHH : ℝ) ∨ κ = (minorantH : ℝ)) (j : Fin 16) :
    Summable (fun m : minorantTail =>
      jetEnvelope κ (minorantH : ℝ) (m.val : ℝ) (minorantAtom (j.val : ℤ))
        (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ)) := by
  rcases hκ with rfl | rfl
  · exact (jetRow_tail_holds hLarge hSmall hLarge_holds hSmall_holds tailJet_ready_Hh j.val j.isLt).1
  · exact (jetRow_tail_holds hSmall hSmall hSmall_holds hSmall_holds tailJet_ready_hh j.val j.isLt).1

private lemma colTailJet_summable_and_bound {κ : ℝ} (hκ : κ = (minorantHH : ℝ) ∨ κ = (minorantH : ℝ))
    (col : Fin 16 → ℂ) :
    Summable (fun m : minorantTail => |colTailJetFun κ col (m, false)| + |colTailJetFun κ col (m, true)|) ∧
    (∑' m : minorantTail, (|colTailJetFun κ col (m, false)| + |colTailJetFun κ col (m, true)|)) ≤
      ∑ j : Fin 16, tailJetRowSum κ (minorantH : ℝ) j.val * ‖col j‖ := by
  have hκpos : 0 < κ := by rcases hκ with rfl | rfl <;> norm_num [minorantHH, minorantH]
  have hsum_j (j : Fin 16) : Summable (fun m : minorantTail =>
      jetEnvelope κ (minorantH : ℝ) (m.val : ℝ) (minorantAtom (j.val : ℤ))
        (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ) * ‖col j‖) :=
    (tailJetRowSum_summable κ hκ j).mul_right ‖col j‖
  have hmaj : Summable (fun m : minorantTail => ∑ j : Fin 16,
      jetEnvelope κ (minorantH : ℝ) (m.val : ℝ) (minorantAtom (j.val : ℤ))
        (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ) * ‖col j‖) :=
    summable_sum fun j _ => hsum_j j
  have hsum : Summable (fun m : minorantTail =>
      |colTailJetFun κ col (m, false)| + |colTailJetFun κ col (m, true)|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (colTailJetFun_norm_le hκpos col) hmaj
  refine ⟨hsum, ?_⟩
  calc ∑' m : minorantTail, (|colTailJetFun κ col (m, false)| + |colTailJetFun κ col (m, true)|)
      ≤ ∑' m : minorantTail, ∑ j : Fin 16,
          jetEnvelope κ (minorantH : ℝ) (m.val : ℝ) (minorantAtom (j.val : ℤ))
            (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ) * ‖col j‖ :=
        hsum.tsum_le_tsum (colTailJetFun_norm_le hκpos col) hmaj
    _ = ∑ j : Fin 16, ∑' m : minorantTail,
          jetEnvelope κ (minorantH : ℝ) (m.val : ℝ) (minorantAtom (j.val : ℤ))
            (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ) * ‖col j‖ :=
        Summable.tsum_finsetSum fun j _ => hsum_j j
    _ = ∑ j : Fin 16, tailJetRowSum κ (minorantH : ℝ) j.val * ‖col j‖ := by
        refine Finset.sum_congr rfl fun j _ => by rw [tsum_mul_right]; rfl

/-- Tail jet of the `idx`-th finite column (`idx : Fin 22`). -/
def realLColTailJet (idx : Fin 22) : TailJets :=
  tailJetsOfFun (colTailJetFun (minorantHH : ℝ) (realLCol idx))
    (colTailJet_summable_and_bound (Or.inl rfl) (realLCol idx)).1

lemma realLColTailJet_norm_lt (idx : Fin 22) : ‖realLColTailJet idx‖ < 7 / 10 ^ 15 := by
  rw [realLColTailJet, norm_tailJetsOfFun]
  exact lt_of_le_of_lt (colTailJet_summable_and_bound (Or.inl rfl) (realLCol idx)).2 (psiTM_bound idx)

private def realC_oppLinear : FiniteJets →ₗ[ℝ] TailJets where
  toFun u := ∑ k : Fin 20, finiteJetsToVec u k • realLColTailJet ⟨k.val + 2, by omega⟩
  map_add' u₁ u₂ := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by
      change (u₁ (finiteJetOrder k) + u₂ (finiteJetOrder k)) • _ = _
      rw [add_smul]; rfl
  map_smul' r u := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => by
      change (r * u (finiteJetOrder k)) • _ = _
      rw [mul_smul]; rfl

private lemma realC_oppLinear_bound (u : FiniteJets) :
    ‖realC_oppLinear u‖ ≤ (7 / 10 ^ 15 : ℝ) * ‖u‖ := by
  have hnorm_u : ‖u‖ = ∑ k : Fin 20, |finiteJetsToVec u k| := by
    have h := norm_finiteJetsOfVec (finiteJetsToVec u)
    rwa [finiteJets_roundtrip] at h
  rw [hnorm_u, Finset.mul_sum]
  unfold realC_oppLinear; dsimp only
  refine (norm_sum_le (Finset.univ : Finset (Fin 20))
    (fun k : Fin 20 => finiteJetsToVec u k • realLColTailJet ⟨k.val + 2, by omega⟩)).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (realLColTailJet_norm_lt ⟨k.val + 2, by omega⟩).le (abs_nonneg _)

def realC_opp : FiniteJets →L[ℝ] TailJets :=
  realC_oppLinear.mkContinuous (7 / 10 ^ 15) realC_oppLinear_bound

lemma realC_opp_norm_le : ‖realC_opp‖ ≤ 7 / 10 ^ 15 :=
  realC_oppLinear.mkContinuous_norm_le (by norm_num) realC_oppLinear_bound

def realC_opp_c0 : TailJets :=
  (minorantC0 : ℝ) • realLColTailJet ⟨0, by decide⟩

lemma realC_opp_c0_norm_le : ‖realC_opp_c0‖ ≤ |(minorantC0 : ℝ)| * (7 / 10 ^ 15) := by
  rw [realC_opp_c0, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (realLColTailJet_norm_lt ⟨0, by decide⟩).le (abs_nonneg _)

def realC_v : TailJets :=
  tailJetsOfFun (colTailJetFun (minorantH : ℝ) realVCol)
    (colTailJet_summable_and_bound (Or.inr rfl) realVCol).1

lemma realC_v_norm_lt : ‖realC_v‖ < 127 / 10 ^ 9 := by
  rw [realC_v, norm_tailJetsOfFun]
  exact lt_of_le_of_lt (colTailJet_summable_and_bound (Or.inr rfl) realVCol).2 psiTV_bound

/-! ### 9. Opposite-side tail-to-tail operator `realD` (`‖realD‖ ≤ schurDelta = 3 / 10^8`) -/

private def realD_fun (w : TailJets) (x : minorantTail × Bool) : ℝ :=
  let r := x.1.val % 36
  let p := slotJetPair w (minorantH : ℝ) (x.1.val : ℝ) (minorantQN r) (minorantDN r)
  if x.2 then p.2 else p.1

private lemma realD_summable_and_bound (w : TailJets) :
    Summable (fun m : minorantTail => |realD_fun w (m, false)| + |realD_fun w (m, true)|) ∧
    (∑' m : minorantTail, (|realD_fun w (m, false)| + |realD_fun w (m, true)|)) ≤
      (23 / 10 ^ 9 : ℝ) * ‖w‖ := by
  let f : minorantTail → minorantTail → ℝ := fun m src =>
    |w (src, false)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
      (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j src.val t‖) *
        jetEnvelope (minorantH : ℝ) (minorantH : ℝ) (m.val : ℝ) (minorantAtom j)
          (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ)) +
    |w (src, true)| * (∑ j ∈ Finset.Icc (1 : ℤ) 15,
      (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j src.val t‖) *
        jetEnvelope (minorantH : ℝ) (minorantH : ℝ) (m.val : ℝ) (minorantAtom j)
          (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ))
  have hf_nn (m src : minorantTail) : 0 ≤ f m src := by
    refine add_nonneg (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j hj => ?_))
      (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j hj => ?_))
    · have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
      have hEnv : 0 ≤ jetEnvelope (minorantH : ℝ) (minorantH : ℝ) (m.val : ℝ) (minorantAtom j)
          (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ) := by
        unfold jetEnvelope
        exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (add_nonneg (add_nonneg (by norm_num) (norm_nonneg _)) (waveDamp_nonneg waveDamp_hh_coef _)))
          (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      exact mul_nonneg (intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _) hEnv
    · have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
      have hEnv : 0 ≤ jetEnvelope (minorantH : ℝ) (minorantH : ℝ) (m.val : ℝ) (minorantAtom j)
          (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ) := by
        unfold jetEnvelope
        exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (add_nonneg (add_nonneg (by norm_num) (norm_nonneg _)) (waveDamp_nonneg waveDamp_hh_coef _)))
          (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      exact mul_nonneg (intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _) hEnv
  have hrow_sum (src : minorantTail) :
      Summable (fun m : minorantTail => f m src) ∧
      ∑' m : minorantTail, f m src ≤ (23 / 10 ^ 9 : ℝ) * (|w (src, false)| + |w (src, true)|) := by
    have hj_sum (j : ℤ) (hj : j ∈ Finset.Icc (1 : ℤ) 15) :
        Summable (fun m : minorantTail =>
          jetEnvelope (minorantH : ℝ) (minorantH : ℝ) (m.val : ℝ) (minorantAtom j)
            (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ)) := by
      have ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      have hj_eq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
      have hjlt : j.toNat < 16 := by omega
      simpa only [hj_eq] using tailJetRowSum_summable (minorantH : ℝ) (Or.inr rfl) ⟨j.toNat, hjlt⟩
    have hC_sum : Summable (fun m : minorantTail => |w (src, false)| * ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j src.val t‖) *
          jetEnvelope (minorantH : ℝ) (minorantH : ℝ) (m.val : ℝ) (minorantAtom j)
            (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ)) :=
      (summable_sum fun j hj => (hj_sum j hj).mul_left _).mul_left _
    have hD_sum : Summable (fun m : minorantTail => |w (src, true)| * ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j src.val t‖) *
          jetEnvelope (minorantH : ℝ) (minorantH : ℝ) (m.val : ℝ) (minorantAtom j)
            (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ)) :=
      (summable_sum fun j hj => (hj_sum j hj).mul_left _).mul_left _
    refine ⟨hC_sum.add hD_sum, ?_⟩
    rw [hC_sum.tsum_add hD_sum, tsum_mul_left, tsum_mul_left,
      Summable.tsum_finsetSum (fun j hj => (hj_sum j hj).mul_left _),
      Summable.tsum_finsetSum (fun j hj => (hj_sum j hj).mul_left _)]
    have hC_le : ∑ j ∈ Finset.Icc (1 : ℤ) 15, ∑' m : minorantTail,
        (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j src.val t‖) *
          jetEnvelope (minorantH : ℝ) (minorantH : ℝ) (m.val : ℝ) (minorantAtom j)
            (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ) ≤ 23 / 10 ^ 9 := by
      refine (Finset.sum_le_sum fun j hj => ?_).trans psiTW_bound.1.le
      rw [tsum_mul_left]
      have ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
      have hj_eq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
      have hts : ∑' m : minorantTail,
          jetEnvelope (minorantH : ℝ) (minorantH : ℝ) (m.val : ℝ) (minorantAtom j)
            (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ) =
          tailJetRowSum (minorantH : ℝ) (minorantH : ℝ) j.toNat := by
        unfold tailJetRowSum; simp only [hj_eq]
      rw [hts, mul_comm]
      have hts_nn : 0 ≤ tailJetRowSum (minorantH : ℝ) (minorantH : ℝ) j.toNat := by
        unfold tailJetRowSum
        refine tsum_nonneg fun m => ?_
        unfold jetEnvelope
        exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (add_nonneg (add_nonneg (by norm_num) (norm_nonneg _)) (waveDamp_nonneg waveDamp_hh_coef _)))
          (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (tailDensityC_variation j src.val) hts_nn
    have hD_le : ∑ j ∈ Finset.Icc (1 : ℤ) 15, ∑' m : minorantTail,
        (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j src.val t‖) *
          jetEnvelope (minorantH : ℝ) (minorantH : ℝ) (m.val : ℝ) (minorantAtom j)
            (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ) ≤ 23 / 10 ^ 9 := by
      refine (Finset.sum_le_sum fun j hj => ?_).trans psiTW_bound.2.le
      rw [tsum_mul_left]
      have ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
      have hj_eq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
      have hts : ∑' m : minorantTail,
          jetEnvelope (minorantH : ℝ) (minorantH : ℝ) (m.val : ℝ) (minorantAtom j)
            (minorantQN (m.val % 36) : ℂ) (minorantDN (m.val % 36) : ℂ) =
          tailJetRowSum (minorantH : ℝ) (minorantH : ℝ) j.toNat := by
        unfold tailJetRowSum; simp only [hj_eq]
      rw [hts, mul_comm]
      have hts_nn : 0 ≤ tailJetRowSum (minorantH : ℝ) (minorantH : ℝ) j.toNat := by
        unfold tailJetRowSum
        refine tsum_nonneg fun m => ?_
        unfold jetEnvelope
        exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (add_nonneg (add_nonneg (by norm_num) (norm_nonneg _)) (waveDamp_nonneg waveDamp_hh_coef _)))
          (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (tailDensityD_variation j src.val) hts_nn
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hC_le (abs_nonneg (w (src, false))))
      (mul_le_mul_of_nonneg_left hD_le (abs_nonneg (w (src, true))))
    linarith
  have hprod_sum : Summable (fun p : minorantTail × minorantTail => f p.2 p.1) := by
    refine (summable_prod_of_nonneg (fun p => hf_nn p.2 p.1)).mpr ⟨fun src => (hrow_sum src).1, ?_⟩
    exact Summable.of_nonneg_of_le (fun src => tsum_nonneg fun m => hf_nn m src)
      (fun src => (hrow_sum src).2)
      (((summable_lp_tail_factor w false).add (summable_lp_tail_factor w true)).mul_left _)
  have hprod_swap : Summable (fun p : minorantTail × minorantTail => f p.1 p.2) :=
    (Equiv.prodComm minorantTail minorantTail).summable_iff.mp hprod_sum
  have houter : Summable (fun m : minorantTail => ∑' src : minorantTail, f m src) :=
    (summable_prod_of_nonneg (fun p => hf_nn p.1 p.2)).mp hprod_swap |>.2
  have hpt (m : minorantTail) :
      |realD_fun w (m, false)| + |realD_fun w (m, true)| ≤ ∑' src : minorantTail, f m src := by
    have hm1 : (1 : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast m.property.1.1
    have hQpos : 0 < minorantQN (m.val % 36) := minorantQN_pos_of_res m.property.1.2
    exact slotJetPair_norm_le w (Or.inl rfl) hm1 hQpos
  have hD_sum : Summable (fun m : minorantTail => |realD_fun w (m, false)| + |realD_fun w (m, true)|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt houter
  refine ⟨hD_sum, ?_⟩
  calc ∑' m : minorantTail, (|realD_fun w (m, false)| + |realD_fun w (m, true)|)
      ≤ ∑' m : minorantTail, ∑' src : minorantTail, f m src := hD_sum.tsum_le_tsum hpt houter
    _ = ∑' src : minorantTail, ∑' m : minorantTail, f m src := by
        rw [← hprod_swap.tsum_prod' (fun m => (summable_prod_of_nonneg (fun p => hf_nn p.1 p.2)).mp hprod_swap |>.1 m),
          ← hprod_sum.tsum_prod' (fun src => (hrow_sum src).1)]
        exact (Equiv.prodComm minorantTail minorantTail).tsum_eq (fun p : minorantTail × minorantTail => f p.2 p.1)
    _ ≤ ∑' src : minorantTail, (23 / 10 ^ 9 : ℝ) * (|w (src, false)| + |w (src, true)|) := by
        refine ((summable_prod_of_nonneg (fun p => hf_nn p.2 p.1)).mp hprod_sum).2.tsum_le_tsum
          (fun src => (hrow_sum src).2)
          (((summable_lp_tail_factor w false).add (summable_lp_tail_factor w true)).mul_left _)
    _ = (23 / 10 ^ 9 : ℝ) * ‖w‖ := by rw [tsum_mul_left, tailJets_norm_eq]

private def realDLinear : TailJets →ₗ[ℝ] TailJets where
  toFun w := tailJetsOfFun (realD_fun w) (realD_summable_and_bound w).1
  map_add' w₁ w₂ := by
    apply lp.ext; funext ⟨m, b⟩
    change realD_fun (w₁ + w₂) (m, b) = realD_fun w₁ (m, b) + realD_fun w₂ (m, b)
    unfold realD_fun; dsimp only
    rw [slotJetPair_add]; cases b <;> rfl
  map_smul' r w := by
    apply lp.ext; funext ⟨m, b⟩
    change realD_fun (r • w) (m, b) = r * realD_fun w (m, b)
    unfold realD_fun; dsimp only
    rw [slotJetPair_smul]; cases b <;> rfl

def realD : TailJets →L[ℝ] TailJets :=
  realDLinear.mkContinuous (23 / 10 ^ 9) (fun w => by
    change ‖tailJetsOfFun (realD_fun w) (realD_summable_and_bound w).1‖ ≤ _
    rw [norm_tailJetsOfFun]
    exact (realD_summable_and_bound w).2)

lemma realD_norm_le : ‖realD‖ ≤ schurDelta :=
  (realDLinear.mkContinuous_norm_le (by norm_num) _).trans (by norm_num [schurDelta])

/-! ### 10. Omitted forcings `real_r`, `real_s`, and `trueJetBlocks` -/

def real_r {α : ℝ} (hα : 1 ≤ α) : FiniteJets :=
  let z := minorantZ α hα
  ⟨fun ⟨n, b⟩ =>
    if n.val ∈ omFNodes then
      let fac := (minorantQN 1 / minorantQN n.val) *
        Real.exp (Real.pi * (minorantEta : ℝ) * n.val + (1 - (n.val : ℝ)) / z)
      if b then fac * (z * (Real.pi * (minorantEta : ℝ) - minorantDN n.val) - 1)
      else fac * z
    else 0, Memℓp.all _⟩

lemma real_r_norm_le {α : ℝ} (hα : 1 ≤ α) : ‖real_r hα‖ ≤ finiteResidual := by
  set z := minorantZ α hα
  have hz0 : 0 < z := minorantZ_pos hα
  have hzZ : z ≤ SignCertificate.Z := (SignCertificate.gaussian_z_lt hα).le
  have hQ1 : 0 < minorantQN 1 := minorantQN_one_pos
  have hnorm : ‖real_r hα‖ = ∑ n : minorantNodes, (|real_r hα (n, false)| + |real_r hα (n, true)|) := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, Real.norm_eq_abs, tsum_fintype]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ => by simp [Fintype.sum_bool, add_comm]
  rw [hnorm]
  have hle : ∑ n : minorantNodes, (|real_r hα (n, false)| + |real_r hα (n, true)|) ≤
      ∑ n ∈ omFNodes.toFinset,
        (minorantQN 1 / minorantQN n) *
          (1 + z + z * |Real.pi * (minorantEta : ℝ) - minorantDN n|) *
          Real.exp (Real.pi * (minorantEta : ℝ) * n + (1 - (n : ℝ)) / z) := by
    have hsub : omFNodes.toFinset ⊆ minorantNodes := by decide
    have hsum_att : ∑ n : minorantNodes, (|real_r hα (n, false)| + |real_r hα (n, true)|) =
        ∑ x ∈ minorantNodes.attach, (|real_r hα (x, false)| + |real_r hα (x, true)|) := rfl
    rw [hsum_att]
    calc ∑ x ∈ minorantNodes.attach, (|real_r hα (x, false)| + |real_r hα (x, true)|)
        ≤ ∑ x ∈ minorantNodes.attach, (if x.val ∈ omFNodes.toFinset then
            (minorantQN 1 / minorantQN x.val) *
              (1 + z + z * |Real.pi * (minorantEta : ℝ) - minorantDN x.val|) *
              Real.exp (Real.pi * (minorantEta : ℝ) * x.val + (1 - (x.val : ℝ)) / z) else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hom : x.val ∈ omFNodes
          · have hom' : x.val ∈ omFNodes.toFinset := List.mem_toFinset.mpr hom
            rw [if_pos hom']
            have hres : x.val ∈ shellResidues := (by decide : ∀ k ∈ minorantNodes, k ∈ shellResidues) x.val x.property
            have hQx : 0 < minorantQN x.val := minorantQN_pos_of_res hres
            have hfac_nn : 0 ≤ (minorantQN 1 / minorantQN x.val) *
                Real.exp (Real.pi * (minorantEta : ℝ) * x.val + (1 - (x.val : ℝ)) / z) := by positivity
            set fac := (minorantQN 1 / minorantQN x.val) *
                Real.exp (Real.pi * (minorantEta : ℝ) * x.val + (1 - (x.val : ℝ)) / z)
            change |if x.val ∈ omFNodes then _ else 0| + |if x.val ∈ omFNodes then _ else 0| ≤ _
            rw [if_pos hom, if_pos hom, if_neg Bool.false_ne_true, if_pos rfl]
            change |fac * z| + |fac * (z * (Real.pi * (minorantEta : ℝ) - minorantDN x.val) - 1)| ≤ _
            rw [abs_mul fac z, abs_mul fac _, abs_of_nonneg hfac_nn, abs_of_pos hz0, ← mul_add]
            have htri : z + |z * (Real.pi * (minorantEta : ℝ) - minorantDN x.val) - 1| ≤
                1 + z + z * |Real.pi * (minorantEta : ℝ) - minorantDN x.val| := by
              have h1 := abs_sub (z * (Real.pi * (minorantEta : ℝ) - minorantDN x.val)) 1
              rw [abs_mul, abs_of_pos hz0, abs_one] at h1; linarith
            calc _ ≤ _ := mul_le_mul_of_nonneg_left htri hfac_nn
              _ = _ := by ring
          · have hom' : x.val ∉ omFNodes.toFinset := fun h => hom (List.mem_toFinset.mp h)
            rw [if_neg hom']
            change |if x.val ∈ omFNodes then _ else 0| + |if x.val ∈ omFNodes then _ else 0| ≤ 0
            simp [hom]
      _ = ∑ x ∈ minorantNodes, (if x ∈ omFNodes.toFinset then
            (minorantQN 1 / minorantQN x) *
              (1 + z + z * |Real.pi * (minorantEta : ℝ) - minorantDN x|) *
              Real.exp (Real.pi * (minorantEta : ℝ) * x + (1 - (x : ℝ)) / z) else 0) :=
          Finset.sum_attach minorantNodes (fun x => if x ∈ omFNodes.toFinset then
            (minorantQN 1 / minorantQN x) *
              (1 + z + z * |Real.pi * (minorantEta : ℝ) - minorantDN x|) *
              Real.exp (Real.pi * (minorantEta : ℝ) * x + (1 - (x : ℝ)) / z) else 0)
      _ = ∑ n ∈ omFNodes.toFinset,
            (minorantQN 1 / minorantQN n) *
              (1 + z + z * |Real.pi * (minorantEta : ℝ) - minorantDN n|) *
              Real.exp (Real.pi * (minorantEta : ℝ) * n + (1 - (n : ℝ)) / z) := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
  exact (hle.trans (omF_bound hz0 hzZ).le).trans (by norm_num [finiteResidual])

private def real_omT_fun (z : ℝ) (x : minorantTail × Bool) : ℝ :=
  let r := x.1.val % 36
  let fac := (minorantQN 1 / minorantQN r) * Real.exp ((1 - (x.1.val : ℝ)) / z)
  if x.2 then fac * (-1 - z * minorantDN r) else fac * z

private lemma real_omT_summable_and_bound {z : ℝ} (hz0 : 0 < z) (hzZ : z ≤ SignCertificate.Z) :
    Summable (fun m : minorantTail => |real_omT_fun z (m, false)| + |real_omT_fun z (m, true)|) ∧
    (∑' m : minorantTail, (|real_omT_fun z (m, false)| + |real_omT_fun z (m, true)|)) < 92 / 10 ^ 30 := by
  have hQ1 : 0 < minorantQN 1 := minorantQN_one_pos
  have hom := omT_bound hz0 hzZ
  have hpt (m : minorantTail) :
      |real_omT_fun z (m, false)| + |real_omT_fun z (m, true)| ≤
        (minorantQN 1 / minorantQN (m.val % 36)) *
          (1 + z + z * |minorantDN (m.val % 36)|) *
          Real.exp ((1 - (m.val : ℝ)) / z) := by
    have hQm : 0 < minorantQN (m.val % 36) := minorantQN_pos_of_res m.property.1.2
    have hfac_nn : 0 ≤ (minorantQN 1 / minorantQN (m.val % 36)) * Real.exp ((1 - (m.val : ℝ)) / z) := by positivity
    unfold real_omT_fun
    simp only [Bool.false_eq_true, ↓reduceIte, abs_mul, abs_of_nonneg hfac_nn, abs_of_pos hz0]
    rw [← mul_add]
    have htri : z + |-1 - z * minorantDN (m.val % 36)| ≤ 1 + z + z * |minorantDN (m.val % 36)| := by
      have h1 := abs_sub (-1 : ℝ) (z * minorantDN (m.val % 36))
      rw [abs_neg, abs_one, abs_mul, abs_of_pos hz0] at h1; linarith
    calc _ ≤ _ := mul_le_mul_of_nonneg_left htri hfac_nn
      _ = _ := by ring
  have hsum : Summable (fun m : minorantTail => |real_omT_fun z (m, false)| + |real_omT_fun z (m, true)|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt hom.1
  exact ⟨hsum, lt_of_le_of_lt (hsum.tsum_le_tsum hpt hom.1) hom.2⟩

def real_omT {α : ℝ} (hα : 1 ≤ α) : TailJets :=
  tailJetsOfFun (real_omT_fun (minorantZ α hα))
    (real_omT_summable_and_bound (minorantZ_pos hα) (SignCertificate.gaussian_z_lt hα).le).1

lemma real_omT_norm_lt {α : ℝ} (hα : 1 ≤ α) : ‖real_omT hα‖ < 92 / 10 ^ 30 := by
  rw [real_omT, norm_tailJetsOfFun]
  exact (real_omT_summable_and_bound (minorantZ_pos hα) (SignCertificate.gaussian_z_lt hα).le).2

def real_s {α : ℝ} (hα : 1 ≤ α) (plus : Bool) : TailJets :=
  if plus then
    real_omT hα - (realA_own (compA1 hα + compA2 hα) + (2 : ℝ) • realA_own_c0 +
      realC_opp (compA1 hα + compA2 hα) + (2 : ℝ) • realC_opp_c0)
  else
    real_omT hα - (realA_own (compA1 hα - compA2 hα) - realC_opp (compA1 hα - compA2 hα) +
      ((12 : ℝ) / 1000) • realC_v)

lemma real_s_norm_le {α : ℝ} (hα : 1 ≤ α) (plus : Bool) : ‖real_s hα plus‖ ≤ tailResidual plus := by
  have hom : ‖real_omT hα‖ < 1 / 10 ^ 26 := (real_omT_norm_lt hα).trans (by norm_num)
  have hown := ownSide_factor_small
  have hA1 := norm_compA1_add_c0_lt hα
  have hA2 := norm_compA2_add_c0_lt hα
  have hcomb : ‖realA_own‖ + ‖realC_opp‖ ≤ schurBeta := by
    have h1 := realA_own_norm_le
    have h2 := realC_opp_norm_le
    unfold schurBeta; linarith
  have hc0_comb : ‖realA_own_c0‖ + ‖realC_opp_c0‖ ≤ |(minorantC0 : ℝ)| * schurBeta := by
    have h1 := realA_own_c0_norm_le
    have h2 := realC_opp_c0_norm_le
    have hfac : (1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1) + 7 / 10 ^ 15 ≤ schurBeta := by
      unfold schurBeta; linarith
    have hc0_nn : 0 ≤ |(minorantC0 : ℝ)| := abs_nonneg _
    nlinarith
  cases plus
  · -- plus = false
    simp only [real_s, tailResidual, Bool.false_eq_true, ↓reduceIte]
    have h1 : ‖real_omT hα - (realA_own (compA1 hα - compA2 hα) - realC_opp (compA1 hα - compA2 hα) +
        ((12 : ℝ) / 1000) • realC_v)‖ ≤
        ‖real_omT hα‖ + ‖realA_own (compA1 hα - compA2 hα)‖ + ‖realC_opp (compA1 hα - compA2 hα)‖ +
        (12 / 1000 : ℝ) * ‖realC_v‖ := by
      have ha := norm_sub_le (real_omT hα) (realA_own (compA1 hα - compA2 hα) - realC_opp (compA1 hα - compA2 hα) +
        ((12 : ℝ) / 1000) • realC_v)
      have hb := norm_add_le (realA_own (compA1 hα - compA2 hα) - realC_opp (compA1 hα - compA2 hα))
        (((12 : ℝ) / 1000) • realC_v)
      have hc := norm_sub_le (realA_own (compA1 hα - compA2 hα)) (realC_opp (compA1 hα - compA2 hα))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 12 / 1000)] at hb
      linarith
    have hdiff : ‖compA1 hα - compA2 hα‖ ≤ 6 := by
      have h := norm_sub_le (compA1 hα) (compA2 hα)
      have hc0 : 0 ≤ |(minorantC0 : ℝ)| := abs_nonneg _
      linarith
    have hAC : ‖realA_own (compA1 hα - compA2 hα)‖ + ‖realC_opp (compA1 hα - compA2 hα)‖ ≤ 6 * schurBeta := by
      have hA := realA_own.le_opNorm (compA1 hα - compA2 hα)
      have hC := realC_opp.le_opNorm (compA1 hα - compA2 hα)
      have hnn : 0 ≤ ‖compA1 hα - compA2 hα‖ := norm_nonneg _
      have hs_nn : 0 ≤ schurBeta := by norm_num [schurBeta]
      nlinarith
    have hv : (12 / 1000 : ℝ) * ‖realC_v‖ ≤ (12 / 1000) * (13 / 10 ^ 8) := by
      have := realC_v_norm_lt; linarith
    linarith
  · -- plus = true
    simp only [real_s, tailResidual, ↓reduceIte, add_zero]
    have h1 : ‖real_omT hα - (realA_own (compA1 hα + compA2 hα) + (2 : ℝ) • realA_own_c0 +
        realC_opp (compA1 hα + compA2 hα) + (2 : ℝ) • realC_opp_c0)‖ ≤
        ‖real_omT hα‖ + ‖realA_own (compA1 hα + compA2 hα)‖ + ‖realC_opp (compA1 hα + compA2 hα)‖ +
        2 * (‖realA_own_c0‖ + ‖realC_opp_c0‖) := by
      have ha := norm_sub_le (real_omT hα) (realA_own (compA1 hα + compA2 hα) + (2 : ℝ) • realA_own_c0 +
        realC_opp (compA1 hα + compA2 hα) + (2 : ℝ) • realC_opp_c0)
      have hb := norm_add_le (realA_own (compA1 hα + compA2 hα) + (2 : ℝ) • realA_own_c0 +
        realC_opp (compA1 hα + compA2 hα)) ((2 : ℝ) • realC_opp_c0)
      have hc := norm_add_le (realA_own (compA1 hα + compA2 hα) + (2 : ℝ) • realA_own_c0)
        (realC_opp (compA1 hα + compA2 hα))
      have hd := norm_add_le (realA_own (compA1 hα + compA2 hα)) ((2 : ℝ) • realA_own_c0)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb hd
      linarith
    have hsum_le : ‖compA1 hα + compA2 hα‖ + 2 * |(minorantC0 : ℝ)| ≤ 6 := by
      have h := norm_add_le (compA1 hα) (compA2 hα); linarith
    have hAC : ‖realA_own (compA1 hα + compA2 hα)‖ + ‖realC_opp (compA1 hα + compA2 hα)‖ +
        2 * (‖realA_own_c0‖ + ‖realC_opp_c0‖) ≤ 6 * schurBeta := by
      have hA := realA_own.le_opNorm (compA1 hα + compA2 hα)
      have hC := realC_opp.le_opNorm (compA1 hα + compA2 hα)
      have hnn : 0 ≤ ‖compA1 hα + compA2 hα‖ := norm_nonneg _
      have hs_nn : 0 ≤ schurBeta := by norm_num [schurBeta]
      nlinarith
    linarith

/-- The true signed Schur block system for `α ≥ 1` and branch `plus ∈ {true, false}`. -/
def trueJetBlocks {α : ℝ} (hα : 1 ≤ α) (plus : Bool) : JetBlocks where
  L := realL plus
  B := if plus then realB else -realB
  C := if plus then -(realA_own + realC_opp) else -(realA_own - realC_opp)
  D := if plus then -realD else realD
  r := real_r hα
  s := real_s hα plus

theorem trueJetBlocks_bounds {α : ℝ} (hα : 1 ≤ α) (plus : Bool) :
    (trueJetBlocks hα plus).Bounds plus where
  finite_inv := realL_norm_le plus
  finite_tail := by
    change ‖if plus then realB else -realB‖ ≤ schurB
    cases plus <;> simp [realB_norm_le]
  tail_finite := by
    change ‖if plus then -(realA_own + realC_opp) else -(realA_own - realC_opp)‖ ≤ schurBeta
    have hown := ownSide_factor_small
    have h1 := realA_own_norm_le
    have h2 := realC_opp_norm_le
    cases plus
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_neg]
      exact (norm_sub_le realA_own realC_opp).trans (by unfold schurBeta; linarith)
    · simp only [↓reduceIte, norm_neg]
      exact (norm_add_le realA_own realC_opp).trans (by unfold schurBeta; linarith)
  tail_self := by
    change ‖if plus then -realD else realD‖ ≤ schurDelta
    cases plus <;> simp [realD_norm_le]
  finite_rhs := real_r_norm_le hα
  tail_rhs := real_s_norm_le hα plus

/-! ### 11. Pointwise evaluation lemmas for `SchurEquiv` -/

lemma realB_apply (w : TailJets) (n : minorantNodes) (b : Bool) :
    realB w (n, b) =
      let p := slotJetPair w (minorantHH : ℝ) (n.val : ℝ) (minorantQN n.val) (minorantDN n.val)
      if b then -p.2 else -p.1 := rfl

lemma realA_own_apply (u : FiniteJets) (m : minorantTail) (b : Bool) :
    realA_own u (m, b) =
      let r := m.val % 36
      let e := Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val)
      if h : r ∈ minorantNodes then
        if b then e * (u (⟨r, h⟩, true) - Real.pi * (minorantEta : ℝ) * u (⟨r, h⟩, false))
        else e * u (⟨r, h⟩, false)
      else 0 := rfl

lemma realA_own_c0_apply (m : minorantTail) (b : Bool) :
    realA_own_c0 (m, b) =
      let e := Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val)
      if m.val % 36 = 0 then
        if b then e * (-(Real.pi * (minorantEta : ℝ) * (minorantC0 : ℝ)))
        else e * (minorantC0 : ℝ)
      else 0 := by
  change realA_own_c0_fun (m, b) = _
  unfold realA_own_c0_fun; dsimp only
  split_ifs <;> ring

lemma realC_opp_apply (u : FiniteJets) (m : minorantTail) (b : Bool) :
    realC_opp u (m, b) =
      ∑ k : Fin 20, finiteJetsToVec u k * colTailJetFun (minorantHH : ℝ) (realLCol ⟨k.val + 2, by omega⟩) (m, b) := by
  change (∑ k : Fin 20, finiteJetsToVec u k • realLColTailJet ⟨k.val + 2, by omega⟩) (m, b) = _
  rw [lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change finiteJetsToVec u k * colTailJetFun (minorantHH : ℝ) (realLCol ⟨k.val + 2, by omega⟩) (m, b) = _
  rfl

lemma realC_opp_c0_apply (m : minorantTail) (b : Bool) :
    realC_opp_c0 (m, b) =
      (minorantC0 : ℝ) * colTailJetFun (minorantHH : ℝ) (realLCol ⟨0, by decide⟩) (m, b) := rfl

lemma realC_v_apply (m : minorantTail) (b : Bool) :
    realC_v (m, b) = colTailJetFun (minorantH : ℝ) realVCol (m, b) := rfl

lemma realD_apply (w : TailJets) (m : minorantTail) (b : Bool) :
    realD w (m, b) =
      let r := m.val % 36
      let p := slotJetPair w (minorantH : ℝ) (m.val : ℝ) (minorantQN r) (minorantDN r)
      if b then p.2 else p.1 := rfl

lemma real_r_apply {α : ℝ} (hα : 1 ≤ α) (n : minorantNodes) (b : Bool) :
    real_r hα (n, b) =
      if n.val ∈ omFNodes then
        let z := minorantZ α hα
        let fac := (minorantQN 1 / minorantQN n.val) *
          Real.exp (Real.pi * (minorantEta : ℝ) * n.val + (1 - (n.val : ℝ)) / z)
        if b then fac * (z * (Real.pi * (minorantEta : ℝ) - minorantDN n.val) - 1)
        else fac * z
      else 0 := rfl

lemma real_omT_apply {α : ℝ} (hα : 1 ≤ α) (m : minorantTail) (b : Bool) :
    real_omT hα (m, b) =
      let z := minorantZ α hα
      let r := m.val % 36
      let fac := (minorantQN 1 / minorantQN r) * Real.exp ((1 - (m.val : ℝ)) / z)
      if b then fac * (-1 - z * minorantDN r) else fac * z := rfl

end Hyperu.Minorant

