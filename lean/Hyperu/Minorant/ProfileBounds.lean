module

public import Hyperu.Minorant.SchurEquiv
public import Hyperu.Minorant.AccuracyBudget

@[expose] public section

/-!
# Profile accuracy, comparator identification, and curvature bounds

Proves `profileAccuracy_of_residuals`: for every `α ≥ 1` and signed residuals `v w`
satisfying the Schur error bounds `‖(1/2) • (v.1 + ε • w.1)‖ < 1 / 10^5` and
`‖(1/2) • (v.2 + ε • w.2)‖ < 3 / 10^9`, the restored coefficient pair
`p = restoreNodes (compA1 hα) (compA2 hα) v w` satisfies `ProfileAccuracy hα p`.
-/

open Complex (I)
open Finset Filter Set
open scoped BigOperators lp ENNReal intervalIntegral Matrix Topology

noncomputable section
namespace Hyperu.Minorant

/-! ### 1. Total variation bounds `≤ 120` on `Icc 1 15` -/

private def varC_sum_le_120_check : Bool :=
  decide (((List.range 15).map fun k => (wColC.getD (k + 1) (Enclosure.ofInt 0)).hi).sum ≤ 120 * scale)

private def varD_sum_le_120_check : Bool :=
  decide (((List.range 15).map fun k => (wColD.getD (k + 1) (Enclosure.ofInt 0)).hi).sum ≤ 120 * scale)

private lemma varC_sum_check_ok : varC_sum_le_120_check = true := by decide +kernel
private lemma varD_sum_check_ok : varD_sum_le_120_check = true := by decide +kernel

private lemma list_range15_sum_eq_Icc (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15, f j.toNat =
      ∑ k ∈ Finset.range 15, f (k + 1) := by
  have h1 : Finset.Icc (1 : ℤ) 15 = (Finset.range 15).image (fun k : ℕ => (k + 1 : ℤ)) := by decide
  rw [h1, Finset.sum_image (fun a _ b _ h => by omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ((k + 1 : ℤ)).toNat = k + 1 := by omega
  rw [this]

private lemma sum_range_eq_list_range_sum (n : ℕ) (g : ℕ → ℤ) :
    (∑ k ∈ Finset.range n, (g k : ℝ)) = ((((List.range n).map g).sum : ℤ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Int.cast_add, ih]

private lemma variationC_sum_le_120 :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationC j ≤ 120 := by
  have hle : ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationC j ≤
      ∑ j ∈ Finset.Icc (1 : ℤ) 15, ((wColC.getD j.toNat (Enclosure.ofInt 0)).hi : ℝ) / (scale : ℝ) :=
    Finset.sum_le_sum fun j hj => (wColC_holds_Icc hj).2
  refine hle.trans ?_
  rw [← Finset.sum_div, list_range15_sum_eq_Icc (fun n => ((wColC.getD n (Enclosure.ofInt 0)).hi : ℝ))]
  have hchk : (((List.range 15).map fun k => (wColC.getD (k + 1) (Enclosure.ofInt 0)).hi).sum : ℤ) ≤
      120 * scale := by
    have := varC_sum_check_ok
    unfold varC_sum_le_120_check at this
    simpa [decide_eq_true_eq] using this
  rw [sum_range_eq_list_range_sum 15 (fun k => (wColC.getD (k + 1) (Enclosure.ofInt 0)).hi)]
  have hs : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast scale_pos
  rw [div_le_iff₀ hs]
  exact_mod_cast hchk

private lemma variationD_sum_le_120 :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationD j ≤ 120 := by
  have hle : ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationD j ≤
      ∑ j ∈ Finset.Icc (1 : ℤ) 15, ((wColD.getD j.toNat (Enclosure.ofInt 0)).hi : ℝ) / (scale : ℝ) :=
    Finset.sum_le_sum fun j hj => (wColD_holds_Icc hj).2
  refine hle.trans ?_
  rw [← Finset.sum_div, list_range15_sum_eq_Icc (fun n => ((wColD.getD n (Enclosure.ofInt 0)).hi : ℝ))]
  have hchk : (((List.range 15).map fun k => (wColD.getD (k + 1) (Enclosure.ofInt 0)).hi).sum : ℤ) ≤
      120 * scale := by
    have := varD_sum_check_ok
    unfold varD_sum_le_120_check at this
    simpa [decide_eq_true_eq] using this
  rw [sum_range_eq_list_range_sum 15 (fun k => (wColD.getD (k + 1) (Enclosure.ofInt 0)).hi)]
  have hs : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast scale_pos
  rw [div_le_iff₀ hs]
  exact_mod_cast hchk

/-! ### 2. Smooth `profileNoP` representation and its derivatives -/

/-- Smooth extension on all `ℝ` of `Jᵢ p - Cᵢ * minorantP`, parameterized by
own-side `(c₀, u₁, w₁)` and opposite-side `(c₀_opp, u₂, w₂, C_opp)`. -/
def profileNoP (c₀ : ℝ) (u₁ : FiniteJets) (w₁ : TailJets)
    (c₀_opp : ℝ) (u₂ : FiniteJets) (w₂ : TailJets) (C_opp : ℝ) (s : ℝ) : ℝ :=
  (∑ j : Fin 16, ((c₀ : ℂ) * realLCol ⟨0, by decide⟩ j *
    Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) +
  (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u₁ k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
    Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) +
  (∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
    slotDensity (jetsToNodes 0 w₁) j t * Complex.exp (I * Real.pi * t * s)).re) +
  (∑ j : Fin 16, ((c₀_opp : ℂ) * realLCol ⟨0, by decide⟩ j *
    waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
    Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) +
  (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u₂ k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
    waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
    Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) +
  (∑ j : Fin 16, ((C_opp : ℂ) * realVCol j *
    waveLambda minorantH (minorantAtom (j.val : ℤ)) *
    Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ)) * s)).re) +
  (∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
    slotDensity (jetsToNodes 0 w₂) j t * waveLambda minorantH t *
    Complex.exp (I * Real.pi * waveZeta minorantH minorantH t * s)).re)

/-- `d`-th `s`-derivative of `profileNoP`. -/
def profileNoPDeriv (d : ℕ) (c₀ : ℝ) (u₁ : FiniteJets) (w₁ : TailJets)
    (c₀_opp : ℝ) (u₂ : FiniteJets) (w₂ : TailJets) (C_opp : ℝ) (s : ℝ) : ℝ :=
  (∑ j : Fin 16, ((c₀ : ℂ) * realLCol ⟨0, by decide⟩ j *
    (I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) ^ d *
    Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) +
  (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u₁ k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
    (I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) ^ d *
    Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) +
  (∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
    slotDensity (jetsToNodes 0 w₁) j t * (I * Real.pi * t) ^ d * Complex.exp (I * Real.pi * t * s)).re) +
  (∑ j : Fin 16, ((c₀_opp : ℂ) * realLCol ⟨0, by decide⟩ j *
    waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
    (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) ^ d *
    Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) +
  (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u₂ k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
    waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
    (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) ^ d *
    Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) +
  (∑ j : Fin 16, ((C_opp : ℂ) * realVCol j *
    waveLambda minorantH (minorantAtom (j.val : ℤ)) *
    (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ))) ^ d *
    Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ)) * s)).re) +
  (∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
    slotDensity (jetsToNodes 0 w₂) j t * waveLambda minorantH t *
    (I * Real.pi * waveZeta minorantH minorantH t) ^ d *
    Complex.exp (I * Real.pi * waveZeta minorantH minorantH t * s)).re)

lemma profileNoPDeriv_zero (c₀ : ℝ) (u₁ : FiniteJets) (w₁ : TailJets)
    (c₀_opp : ℝ) (u₂ : FiniteJets) (w₂ : TailJets) (C_opp : ℝ) (s : ℝ) :
    profileNoPDeriv 0 c₀ u₁ w₁ c₀_opp u₂ w₂ C_opp s =
      profileNoP c₀ u₁ w₁ c₀_opp u₂ w₂ C_opp s := by
  simp [profileNoPDeriv, profileNoP]

private lemma cont_waveLambda_h : Continuous (waveLambda minorantH) := by
  have hk : (0 : ℝ) < minorantH := by norm_num [minorantH]
  have hden : ∀ t : ℝ, ((minorantH : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := fun t h => by
    have h' : (minorantH : ℝ) ^ 2 + t ^ 2 = 0 := by exact_mod_cast h
    nlinarith [sq_pos_of_ne_zero hk.ne', sq_nonneg t]
  unfold waveLambda
  exact (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).div
    (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.pow 2)))
    (fun t => mul_ne_zero (by exact_mod_cast triB_ne_zero) (hden t))

private lemma cont_waveZeta_hh : Continuous (waveZeta minorantH minorantH) := by
  have hk : (0 : ℝ) < minorantH := by norm_num [minorantH]
  have hdenR : ∀ t : ℝ, (minorantH : ℝ) ^ 2 + t ^ 2 ≠ 0 := fun t => by
    nlinarith [sq_pos_of_ne_zero hk.ne', sq_nonneg t]
  have hX : Continuous (waveX minorantH) := by
    unfold waveX; exact continuous_const.div (by fun_prop) hdenR
  unfold waveZeta
  exact ((Complex.continuous_ofReal.neg).mul (Complex.continuous_ofReal.comp hX)).add
    (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp hX)).sub continuous_const))

lemma profileNoPDeriv_hasDerivAt (d : ℕ) (c₀ : ℝ) (u₁ : FiniteJets) (w₁ : TailJets)
    (c₀_opp : ℝ) (u₂ : FiniteJets) (w₂ : TailJets) (C_opp : ℝ) (s : ℝ) :
    HasDerivAt (profileNoPDeriv d c₀ u₁ w₁ c₀_opp u₂ w₂ C_opp)
      (profileNoPDeriv (d + 1) c₀ u₁ w₁ c₀_opp u₂ w₂ C_opp s) s := by
  have hexp_d (a w : ℂ) : HasDerivAt (fun r : ℝ => (a * Complex.exp (w * r)).re)
      (a * w * Complex.exp (w * s)).re s := by
    have h1 : HasDerivAt (fun r : ℝ => w * (r : ℂ)) w s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul w
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (h1.cexp.const_mul a)).congr_deriv (by
      simp only [Complex.reCLM_apply]; congr 1; ring)
  unfold profileNoPDeriv
  have h1 : HasDerivAt (fun (r : ℝ) => ∑ j : Fin 16, ((c₀ : ℂ) * realLCol ⟨0, by decide⟩ j *
      (I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) ^ d *
      Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * r)).re)
      (∑ j : Fin 16, ((c₀ : ℂ) * realLCol ⟨0, by decide⟩ j *
      (I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) ^ (d + 1) *
      Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) s := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    convert hexp_d _ _ using 2; rw [pow_succ]; ring
  have h2 : HasDerivAt (fun (r : ℝ) => ∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u₁ k : ℂ) *
      realLCol ⟨k.val + 2, by omega⟩ j *
      (I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) ^ d *
      Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * r)).re)
      (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u₁ k : ℂ) *
      realLCol ⟨k.val + 2, by omega⟩ j *
      (I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) ^ (d + 1) *
      Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) s := by
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun j _ => ?_
    convert hexp_d _ _ using 2; rw [pow_succ]; ring
  have h3 : HasDerivAt (fun (r : ℝ) => ∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
      slotDensity (jetsToNodes 0 w₁) j t * (I * Real.pi * t) ^ d * Complex.exp (I * Real.pi * t * r)).re)
      (∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
      slotDensity (jetsToNodes 0 w₁) j t * (I * Real.pi * t) ^ (d + 1) * Complex.exp (I * Real.pi * t * s)).re) s := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
    have hg : Continuous fun t : ℝ => slotDensity (jetsToNodes 0 w₁) j t * (I * Real.pi * t) ^ d :=
      (slotDensity_continuous (jetsToNodes 0 w₁) j).mul (by fun_prop)
    have hw : Continuous fun t : ℝ => I * Real.pi * (t : ℂ) := by fun_prop
    have h := intervalIntegral_wave_hasDerivAt_re _ hg _ hw _ _ hab s
    convert h using 2
    refine intervalIntegral.integral_congr fun t _ => by rw [pow_succ]; ring
  have h4 : HasDerivAt (fun (r : ℝ) => ∑ j : Fin 16, ((c₀_opp : ℂ) * realLCol ⟨0, by decide⟩ j *
      waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
      (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) ^ d *
      Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * r)).re)
      (∑ j : Fin 16, ((c₀_opp : ℂ) * realLCol ⟨0, by decide⟩ j *
      waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
      (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) ^ (d + 1) *
      Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) s := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    convert hexp_d _ _ using 2; rw [pow_succ]; ring
  have h5 : HasDerivAt (fun (r : ℝ) => ∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u₂ k : ℂ) *
      realLCol ⟨k.val + 2, by omega⟩ j * waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
      (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) ^ d *
      Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * r)).re)
      (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u₂ k : ℂ) *
      realLCol ⟨k.val + 2, by omega⟩ j * waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
      (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) ^ (d + 1) *
      Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) s := by
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun j _ => ?_
    convert hexp_d _ _ using 2; rw [pow_succ]; ring
  have h6 : HasDerivAt (fun (r : ℝ) => ∑ j : Fin 16, ((C_opp : ℂ) * realVCol j *
      waveLambda minorantH (minorantAtom (j.val : ℤ)) *
      (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ))) ^ d *
      Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ)) * r)).re)
      (∑ j : Fin 16, ((C_opp : ℂ) * realVCol j *
      waveLambda minorantH (minorantAtom (j.val : ℤ)) *
      (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ))) ^ (d + 1) *
      Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ)) * s)).re) s := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    convert hexp_d _ _ using 2; rw [pow_succ]; ring
  have h7 : HasDerivAt (fun (r : ℝ) => ∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
      slotDensity (jetsToNodes 0 w₂) j t * waveLambda minorantH t *
      (I * Real.pi * waveZeta minorantH minorantH t) ^ d *
      Complex.exp (I * Real.pi * waveZeta minorantH minorantH t * r)).re)
      (∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
      slotDensity (jetsToNodes 0 w₂) j t * waveLambda minorantH t *
      (I * Real.pi * waveZeta minorantH minorantH t) ^ (d + 1) *
      Complex.exp (I * Real.pi * waveZeta minorantH minorantH t * s)).re) s := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
    have hg : Continuous fun t : ℝ => slotDensity (jetsToNodes 0 w₂) j t * waveLambda minorantH t *
        (I * Real.pi * waveZeta minorantH minorantH t) ^ d :=
      ((slotDensity_continuous (jetsToNodes 0 w₂) j).mul cont_waveLambda_h).mul
        ((continuous_const.mul cont_waveZeta_hh).pow d)
    have hw : Continuous fun t : ℝ => I * Real.pi * waveZeta minorantH minorantH t :=
      continuous_const.mul cont_waveZeta_hh
    have h := intervalIntegral_wave_hasDerivAt_re _ hg _ hw _ _ hab s
    convert h using 2
    refine intervalIntegral.integral_congr fun t _ => by rw [pow_succ]; ring
  exact (((((h1.fun_add h2).fun_add h3).fun_add h4).fun_add h5).fun_add h6).fun_add h7

lemma profileNoPDeriv_continuous (d : ℕ) (c₀ : ℝ) (u₁ : FiniteJets) (w₁ : TailJets)
    (c₀_opp : ℝ) (u₂ : FiniteJets) (w₂ : TailJets) (C_opp : ℝ) :
    Continuous (profileNoPDeriv d c₀ u₁ w₁ c₀_opp u₂ w₂ C_opp) :=
  continuous_iff_continuousAt.mpr fun s =>
    (profileNoPDeriv_hasDerivAt d c₀ u₁ w₁ c₀_opp u₂ w₂ C_opp s).continuousAt

lemma profileNoP_iteratedDeriv_two (c₀ : ℝ) (u₁ : FiniteJets) (w₁ : TailJets)
    (c₀_opp : ℝ) (u₂ : FiniteJets) (w₂ : TailJets) (C_opp : ℝ) (s : ℝ) :
    iteratedDeriv 2 (profileNoP c₀ u₁ w₁ c₀_opp u₂ w₂ C_opp) s =
      profileNoPDeriv 2 c₀ u₁ w₁ c₀_opp u₂ w₂ C_opp s := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (profileNoP c₀ u₁ w₁ c₀_opp u₂ w₂ C_opp) =
      profileNoPDeriv 1 c₀ u₁ w₁ c₀_opp u₂ w₂ C_opp := by
    funext r
    have h := profileNoPDeriv_hasDerivAt 0 c₀ u₁ w₁ c₀_opp u₂ w₂ C_opp r
    simp only [show profileNoPDeriv 0 c₀ u₁ w₁ c₀_opp u₂ w₂ C_opp =
      profileNoP c₀ u₁ w₁ c₀_opp u₂ w₂ C_opp from funext (profileNoPDeriv_zero _ _ _ _ _ _ _),
      zero_add] at h
    exact h.deriv
  rw [hd1]
  exact (profileNoPDeriv_hasDerivAt 1 c₀ u₁ w₁ c₀_opp u₂ w₂ C_opp s).deriv

/-! ### 3. Connecting `J1`, `J2`, `compWaveSum1`, `compWaveSum2`, `lowerDefect`, `upperDefect` to `profileNoP` -/

private lemma weightedFiniteProfile_eq_sum (u : FiniteJets) (w : TailJets) (s : ℝ) :
    weightedFiniteProfile (jetsToNodes u w) s =
      (∑ j : Fin 16, (((minorantC0 : ℝ) : ℂ) * realLCol ⟨0, by decide⟩ j *
        Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) +
      (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) := by
  rw [weightedFiniteProfile_eq]
  unfold finiteProfile
  rw [mul_add, Finset.mul_sum]
  have hmul_re (r : ℝ) (z : ℂ) : r * z.re = ((r : ℂ) * z).re := by simp [Complex.mul_re]
  have hexp_mul (t : ℝ) :
      ((Real.exp (-(Real.pi * (minorantEta : ℝ)) * s) : ℝ) : ℂ) * Complex.exp (I * Real.pi * t * s) =
      Complex.exp ((I * Real.pi * t - Real.pi * (minorantEta : ℝ)) * s) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h0res : (0 : ℕ) ∈ shellResidues := by decide
  have hc0 : Real.exp (-(Real.pi * (minorantEta : ℝ)) * s) *
      finiteProfileColumn 0 (minorantC0 : ℝ) 0 s =
      ∑ j : Fin 16, (((minorantC0 : ℝ) : ℂ) * realLCol ⟨0, by decide⟩ j *
        Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re := by
    rw [finiteProfileColumn_spectral h0res, Complex.re_sum, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range _ 16]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hmul_re]
    have h0col : realLCol ⟨0, by decide⟩ j = columnCsc (j.val : ℤ) 0 := by unfold realLCol; simp [lNodes]
    rw [h0col]; simp only [Complex.ofReal_zero, zero_mul, add_zero, Nat.cast_zero]
    rw [show ((Real.exp (-(Real.pi * (minorantEta : ℝ)) * s) : ℝ) : ℂ) *
        (((minorantC0 : ℝ) : ℂ) * columnCsc (j.val : ℤ) 0 * Complex.exp (I * Real.pi * minorantAtom (j.val : ℤ) * s)) =
        (((minorantC0 : ℝ) : ℂ) * columnCsc (j.val : ℤ) 0) *
          (((Real.exp (-(Real.pi * (minorantEta : ℝ)) * s) : ℝ) : ℂ) *
            Complex.exp (I * Real.pi * minorantAtom (j.val : ℤ) * s)) by ring,
      hexp_mul]
  have hfin : ∑ n : minorantNodes, Real.exp (-(Real.pi * (minorantEta : ℝ)) * s) *
      finiteProfileColumn n.val ((jetsToNodes u w).c n) ((jetsToNodes u w).d n) s =
      ∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re := by
    have hsplit (n : minorantNodes) :
        Real.exp (-(Real.pi * (minorantEta : ℝ)) * s) *
          finiteProfileColumn n.val ((jetsToNodes u w).c n) ((jetsToNodes u w).d n) s =
        u (n, false) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val + 2, by omega⟩ j *
          Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) +
        u (n, true) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val + 3, by omega⟩ j *
          Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) := by
      have hn_res : n.val ∈ shellResidues := (by decide : ∀ k ∈ minorantNodes, k ∈ shellResidues) n.val n.property
      rw [finiteProfileColumn_spectral hn_res, Complex.re_sum, Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range _ 16, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hn_eq : fNodeAt ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n) = n.val := by
        simpa using (minorantNodes_orderIso_val ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n)).symm
      set idx := ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val
      have hln : lNodes.getD (idx + 1) 0 = n.val := by
        have h1 : lNodes = 0 :: fNodes := rfl
        rw [h1, List.getD_cons_succ]
        have hlt : idx < fNodes.length := by
          have : idx < 10 := ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).isLt
          have hlen : fNodes.length = 10 := by decide
          omega
        rw [List.getD_eq_getElem _ _ hlt, ← List.getD_eq_getElem _ 1 hlt]
        exact hn_eq
      have hcol_c : realLCol ⟨2 * idx + 2, by omega⟩ j = columnCsc (j.val : ℤ) n.val := by
        dsimp only [realLCol]; rw [if_pos (by omega), show (2 * idx + 2) / 2 = idx + 1 by omega, hln]
      have hcol_d : realLCol ⟨2 * idx + 3, by omega⟩ j = columnCot (j.val : ℤ) n.val := by
        dsimp only [realLCol]; rw [if_neg (by omega), show (2 * idx + 3) / 2 = idx + 1 by omega, hln]
      rw [hcol_c, hcol_d, hmul_re, hmul_re, hmul_re, ← Complex.add_re]
      congr 1
      simp only [jetsToNodes]
      rw [← hexp_mul]; ring
    simp_rw [hsplit]
    have hsum20 := (Equiv.sum_comp (finProdFinEquiv (m := 10) (n := 2)) (fun k : Fin 20 =>
      finiteJetsToVec u k * ∑ j : Fin 16, (realLCol ⟨k.val + 2, by omega⟩ j *
        Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re)).symm
    have h10 : ∑ p : Fin 10 × Fin 2, finiteJetsToVec u (finProdFinEquiv p) *
        ∑ j : Fin 16, (realLCol ⟨(finProdFinEquiv p).val + 2, by omega⟩ j *
          Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re =
        ∑ n : minorantNodes,
          (u (n, false) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val + 2, by omega⟩ j *
            Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) +
           u (n, true) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val + 3, by omega⟩ j *
            Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re)) := by
      rw [Fintype.sum_prod_type, ← (minorantNodes.orderIsoOfFin minorantNodes_card).toEquiv.sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.sum_univ_two]
      simp only [RelIso.coe_fn_toEquiv, OrderIso.symm_apply_apply]
      have h0 : (finProdFinEquiv (a, (0 : Fin 2))).val = 2 * a.val := by simp [finProdFinEquiv]
      have h1 : (finProdFinEquiv (a, (1 : Fin 2))).val = 2 * a.val + 1 := by simp [finProdFinEquiv]; omega
      have hf0 : finiteJetsToVec u (finProdFinEquiv (a, (0 : Fin 2))) =
          u ((minorantNodes.orderIsoOfFin minorantNodes_card) a, false) := by
        simp [finiteJetsToVec, finiteJetOrder, finTwoEquiv]
      have hf1 : finiteJetsToVec u (finProdFinEquiv (a, (1 : Fin 2))) =
          u ((minorantNodes.orderIsoOfFin minorantNodes_card) a, true) := by
        simp [finiteJetsToVec, finiteJetOrder, finTwoEquiv]
      rw [hf0, hf1]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun j _ => by congr 3; ext; dsimp; omega
      · congr 1; refine Finset.sum_congr rfl fun j _ => by congr 3; ext; dsimp; omega
    rw [← h10, ← hsum20]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [hmul_re]; congr 1; ring
  rw [hc0, hfin]

private lemma fourierSpectral_eq_sum (u : FiniteJets) (w : TailJets) (C s : ℝ) :
    fourierSpectral (jetsToNodes u w) C minorantH s =
      (∑ j : Fin 16, (((minorantC0 : ℝ) : ℂ) * realLCol ⟨0, by decide⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) +
      (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) +
      (∑ j : Fin 16, ((C : ℂ) * realVCol j *
        waveLambda minorantH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ)) * s)).re) +
      (∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantH t * s)).re) := by
  unfold fourierSpectral
  have hmul_re (r : ℝ) (z : ℂ) : r * z.re = ((r : ℂ) * z).re := by simp [Complex.mul_re]
  have h1 : (∑ j ∈ Finset.range 16, ((minorantC0 : ℂ) * columnCsc (j : ℤ) 0) *
      waveLambda minorantHH (minorantAtom (j : ℤ)) *
      Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j : ℤ)) * s)).re =
      ∑ j : Fin 16, (((minorantC0 : ℝ) : ℂ) * realLCol ⟨0, by decide⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re := by
    rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range _ 16]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0col : realLCol ⟨0, by decide⟩ j = columnCsc (j.val : ℤ) 0 := by unfold realLCol; simp [lNodes]
    rw [h0col]; simp only [Complex.ofReal_ratCast]
  have h3 : (∑ j ∈ Finset.range 16, ((C : ℂ) * foldWeight (j : ℤ) * minorantPCoeff (j : ℤ)) *
      waveLambda minorantH (minorantAtom (j : ℤ)) *
      Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j : ℤ)) * s)).re =
      ∑ j : Fin 16, ((C : ℂ) * realVCol j *
        waveLambda minorantH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ)) * s)).re := by
    rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range _ 16]
    refine Finset.sum_congr rfl fun j _ => by unfold realVCol; congr 1; ring
  have h2 : ∑ n : minorantNodes, (∑ j ∈ Finset.range 16,
      (((jetsToNodes u w).c n : ℂ) * columnCsc (j : ℤ) n + ((jetsToNodes u w).d n : ℂ) * columnCot (j : ℤ) n) *
        waveLambda minorantHH (minorantAtom (j : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j : ℤ)) * s)).re =
      ∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re := by
    have hsplit (n : minorantNodes) :
        (∑ j ∈ Finset.range 16,
          (((jetsToNodes u w).c n : ℂ) * columnCsc (j : ℤ) n + ((jetsToNodes u w).d n : ℂ) * columnCot (j : ℤ) n) *
            waveLambda minorantHH (minorantAtom (j : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j : ℤ)) * s)).re =
        u (n, false) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val + 2, by omega⟩ j *
            waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) +
        u (n, true) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val + 3, by omega⟩ j *
            waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) := by
      rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range _ 16, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hn_eq : fNodeAt ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n) = n.val := by
        simpa using (minorantNodes_orderIso_val ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n)).symm
      set idx := ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val
      have hln : lNodes.getD (idx + 1) 0 = n.val := by
        have h1 : lNodes = 0 :: fNodes := rfl
        rw [h1, List.getD_cons_succ]
        have hlt : idx < fNodes.length := by
          have : idx < 10 := ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).isLt
          have hlen : fNodes.length = 10 := by decide
          omega
        rw [List.getD_eq_getElem _ _ hlt, ← List.getD_eq_getElem _ 1 hlt]
        exact hn_eq
      have hcol_c : realLCol ⟨2 * idx + 2, by omega⟩ j = columnCsc (j.val : ℤ) n.val := by
        dsimp only [realLCol]; rw [if_pos (by omega), show (2 * idx + 2) / 2 = idx + 1 by omega, hln]
      have hcol_d : realLCol ⟨2 * idx + 3, by omega⟩ j = columnCot (j.val : ℤ) n.val := by
        dsimp only [realLCol]; rw [if_neg (by omega), show (2 * idx + 3) / 2 = idx + 1 by omega, hln]
      rw [hcol_c, hcol_d, hmul_re, hmul_re, ← Complex.add_re]
      congr 1; simp only [jetsToNodes]; ring
    simp_rw [hsplit]
    have hsum20 := (Equiv.sum_comp (finProdFinEquiv (m := 10) (n := 2)) (fun k : Fin 20 =>
      finiteJetsToVec u k * ∑ j : Fin 16, (realLCol ⟨k.val + 2, by omega⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re)).symm
    have h10 : ∑ p : Fin 10 × Fin 2, finiteJetsToVec u (finProdFinEquiv p) *
        ∑ j : Fin 16, (realLCol ⟨(finProdFinEquiv p).val + 2, by omega⟩ j *
          waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re =
        ∑ n : minorantNodes,
          (u (n, false) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val + 2, by omega⟩ j *
            waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) +
           u (n, true) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val + 3, by omega⟩ j *
            waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re)) := by
      rw [Fintype.sum_prod_type, ← (minorantNodes.orderIsoOfFin minorantNodes_card).toEquiv.sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.sum_univ_two]
      simp only [RelIso.coe_fn_toEquiv, OrderIso.symm_apply_apply]
      have h0 : (finProdFinEquiv (a, (0 : Fin 2))).val = 2 * a.val := by simp [finProdFinEquiv]
      have h1 : (finProdFinEquiv (a, (1 : Fin 2))).val = 2 * a.val + 1 := by simp [finProdFinEquiv]; omega
      have hf0 : finiteJetsToVec u (finProdFinEquiv (a, (0 : Fin 2))) =
          u ((minorantNodes.orderIsoOfFin minorantNodes_card) a, false) := by
        simp [finiteJetsToVec, finiteJetOrder, finTwoEquiv]
      have hf1 : finiteJetsToVec u (finProdFinEquiv (a, (1 : Fin 2))) =
          u ((minorantNodes.orderIsoOfFin minorantNodes_card) a, true) := by
        simp [finiteJetsToVec, finiteJetOrder, finTwoEquiv]
      rw [hf0, hf1]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun j _ => by congr 4; ext; dsimp; omega
      · congr 1; refine Finset.sum_congr rfl fun j _ => by congr 4; ext; dsimp; omega
    rw [← h10, ← hsum20]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [hmul_re]; congr 1; ring
  have h4 : ∀ j ∈ Finset.Icc (1 : ℤ) 15,
      (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes u w) j t * waveLambda minorantH t *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantH t * s)).re =
      (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes 0 w) j t * waveLambda minorantH t *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantH t * s)).re := fun _ _ => rfl
  rw [h1, h2, h3, Finset.sum_congr rfl h4]

lemma J1_eq_minorantP_add_profileNoP (u₁ u₂ : FiniteJets) (w₁ w₂ : TailJets) {s : ℝ} (hs : 0 ≤ s) :
    J1 (jetsToNodes u₁ w₁, jetsToNodes u₂ w₂) s =
      (minorantC1 : ℝ) * minorantP s +
      profileNoP (minorantC0 : ℝ) u₁ w₁ (minorantC0 : ℝ) u₂ w₂ (minorantC2 : ℝ) s := by
  rw [J1_eq_sum _ hs, weightedFiniteProfile_eq_sum, fourierSpectral_eq_sum]
  unfold tailProfile profileNoP
  have hslot : ∀ j ∈ Finset.Icc (1 : ℤ) 15,
      slotProfile (jetsToNodes u₁ w₁) j s =
        (∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity (jetsToNodes 0 w₁) j t * Complex.exp (I * Real.pi * t * s)).re := fun j _ =>
    slotProfile_eq_integral (jetsToNodes u₁ w₁) j s
  rw [Finset.sum_congr rfl hslot]
  ring

lemma J2_eq_minorantP_add_profileNoP (u₁ u₂ : FiniteJets) (w₁ w₂ : TailJets) {s : ℝ} (hs : 0 ≤ s) :
    J2 (jetsToNodes u₁ w₁, jetsToNodes u₂ w₂) s =
      (minorantC2 : ℝ) * minorantP s +
      profileNoP (minorantC0 : ℝ) u₂ w₂ (minorantC0 : ℝ) u₁ w₁ (minorantC1 : ℝ) s := by
  rw [J2_eq_sum _ hs, weightedFiniteProfile_eq_sum, fourierSpectral_eq_sum]
  unfold tailProfile profileNoP
  have hslot : ∀ j ∈ Finset.Icc (1 : ℤ) 15,
      slotProfile (jetsToNodes u₂ w₂) j s =
        (∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity (jetsToNodes 0 w₂) j t * Complex.exp (I * Real.pi * t * s)).re := fun j _ =>
    slotProfile_eq_integral (jetsToNodes u₂ w₂) j s
  rw [Finset.sum_congr rfl hslot]
  ring

private lemma slotDensity_zero_tail (j : ℤ) (t : ℝ) :
    slotDensity (jetsToNodes 0 0) j t = 0 := by
  have h := slotDensity_hasSum (jetsToNodes 0 0) j t
  have hzero : ∀ n : minorantTail,
      (((jetsToNodes 0 0).a n : ℂ) * tailDensityC j n.val t +
       ((jetsToNodes 0 0).b n : ℂ) * tailDensityD j n.val t) = 0 := fun n => by
    change ((0 : ℝ) : ℂ) * _ + ((0 : ℝ) : ℂ) * _ = 0; simp
  have h0 : HasSum (fun n : minorantTail =>
      (((jetsToNodes 0 0).a n : ℂ) * tailDensityC j n.val t +
       ((jetsToNodes 0 0).b n : ℂ) * tailDensityD j n.val t)) 0 := by
    simp_rw [hzero]; exact hasSum_zero
  exact h.unique h0

private lemma compS1M_eq {α : ℝ} (hα : 1 ≤ α) (j : Fin 16) :
    compS1M (SignCertificate.gaussianParameters hα) j =
      ((minorantC0 : ℝ) : ℂ) * realLCol ⟨0, by decide⟩ j +
      ∑ k : Fin 20, (finiteJetsToVec (compA1 hα) k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j := by
  set e := SignCertificate.gaussianParameters hα
  unfold compS1M realSa1M
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : ∑ c : Fin 8, realLCol ⟨0, by decide⟩ j * (realA1 (0 : Fin 22).castSucc c : ℂ) * (e.coord c : ℂ) =
      ((minorantC0 : ℝ) : ℂ) * realLCol ⟨0, by decide⟩ j := by
    rw [Finset.sum_eq_single (1 : Fin 8)]
    · simp [realA1, realGamma1, SignCertificate.Parameters.coord]; ring
    · intro c _ hc; have : c.val ≠ 1 := fun h => hc (Fin.ext h); simp [realA1, realGamma1, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : ∑ c : Fin 8, realLCol ⟨1, by decide⟩ j * (realA1 (Fin.succ (0 : Fin 21)).castSucc c : ℂ) * (e.coord c : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [realA1, realGamma1]
  have h2 : ∑ k : Fin 20, ∑ c : Fin 8, realLCol k.succ.succ j * (realA1 k.succ.succ.castSucc c : ℂ) * (e.coord c : ℂ) =
      ∑ k : Fin 20, (finiteJetsToVec (compA1 hα) k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_eq : k.succ.succ = ⟨k.val + 2, by omega⟩ := Fin.ext (by simp)
    have hk_eq2 : k.succ.succ.castSucc = ⟨k.val + 2, by omega⟩ := Fin.ext (by simp)
    rw [hk_eq2, hk_eq]
    have hcoeff : finiteJetsToVec (compA1 hα) k = ∑ c : Fin 8, realA1 ⟨k.val + 2, by omega⟩ c * e.coord c := by
      unfold compA1
      rw [finiteJets_vec_roundtrip]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only [realA1]
      rw [dif_neg (by omega), dif_pos (by omega)]
      simp [e]
    rw [hcoeff, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => by push_cast; ring
  change (∑ c : Fin 8, realLCol ⟨0, by decide⟩ j * (realA1 (0 : Fin 22).castSucc c : ℂ) * (e.coord c : ℂ)) +
    ((∑ c : Fin 8, realLCol ⟨1, by decide⟩ j * (realA1 (Fin.succ (0 : Fin 21)).castSucc c : ℂ) * (e.coord c : ℂ)) +
      ∑ k : Fin 20, ∑ c : Fin 8, realLCol k.succ.succ j * (realA1 k.succ.succ.castSucc c : ℂ) * (e.coord c : ℂ)) = _
  rw [h0, h1, h2, zero_add]

private lemma compS2M_eq {α : ℝ} (hα : 1 ≤ α) (j : Fin 16) :
    compS2M (SignCertificate.gaussianParameters hα) j =
      ((minorantC0 : ℝ) : ℂ) * realLCol ⟨0, by decide⟩ j +
      ∑ k : Fin 20, (finiteJetsToVec (compA2 hα) k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j := by
  set e := SignCertificate.gaussianParameters hα
  unfold compS2M realSa2M
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : ∑ c : Fin 8, realLCol ⟨0, by decide⟩ j * (realA2 (0 : Fin 22).castSucc c : ℂ) * (e.coord c : ℂ) =
      ((minorantC0 : ℝ) : ℂ) * realLCol ⟨0, by decide⟩ j := by
    rw [Finset.sum_eq_single (1 : Fin 8)]
    · simp [realA2, realGamma2, SignCertificate.Parameters.coord]; ring
    · intro c _ hc; have : c.val ≠ 1 := fun h => hc (Fin.ext h); simp [realA2, realGamma2, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : ∑ c : Fin 8, realLCol ⟨1, by decide⟩ j * (realA2 (Fin.succ (0 : Fin 21)).castSucc c : ℂ) * (e.coord c : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [realA2, realGamma2]
  have h2 : ∑ k : Fin 20, ∑ c : Fin 8, realLCol k.succ.succ j * (realA2 k.succ.succ.castSucc c : ℂ) * (e.coord c : ℂ) =
      ∑ k : Fin 20, (finiteJetsToVec (compA2 hα) k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_eq : k.succ.succ = ⟨k.val + 2, by omega⟩ := Fin.ext (by simp)
    have hk_eq2 : k.succ.succ.castSucc = ⟨k.val + 2, by omega⟩ := Fin.ext (by simp)
    rw [hk_eq2, hk_eq]
    have hcoeff : finiteJetsToVec (compA2 hα) k = ∑ c : Fin 8, realA2 ⟨k.val + 2, by omega⟩ c * e.coord c := by
      unfold compA2
      rw [finiteJets_vec_roundtrip]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only [realA2]
      rw [dif_neg (by omega), dif_pos (by omega)]
      simp [e]
    rw [hcoeff, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => by push_cast; ring
  change (∑ c : Fin 8, realLCol ⟨0, by decide⟩ j * (realA2 (0 : Fin 22).castSucc c : ℂ) * (e.coord c : ℂ)) +
    ((∑ c : Fin 8, realLCol ⟨1, by decide⟩ j * (realA2 (Fin.succ (0 : Fin 21)).castSucc c : ℂ) * (e.coord c : ℂ)) +
      ∑ k : Fin 20, ∑ c : Fin 8, realLCol k.succ.succ j * (realA2 k.succ.succ.castSucc c : ℂ) * (e.coord c : ℂ)) = _
  rw [h0, h1, h2, zero_add]

private lemma compS1V_eq {α : ℝ} (hα : 1 ≤ α) (j : Fin 16) :
    compS1V (SignCertificate.gaussianParameters hα) j = ((minorantC1 : ℝ) : ℂ) * realVCol j := by
  unfold compS1V realSa1V
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · simp [realA1, realGamma1, SignCertificate.Parameters.coord]; ring
  · intro c _ hc; have : c.val ≠ 1 := fun h => hc (Fin.ext h); simp [realA1, realGamma1, this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma compS2V_eq {α : ℝ} (hα : 1 ≤ α) (j : Fin 16) :
    compS2V (SignCertificate.gaussianParameters hα) j = ((minorantC2 : ℝ) : ℂ) * realVCol j := by
  unfold compS2V realSa2V
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · simp [realA2, realGamma2, SignCertificate.Parameters.coord]; ring
  · intro c _ hc; have : c.val ≠ 1 := fun h => hc (Fin.ext h); simp [realA2, realGamma2, this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma realWaveWa_HH_eq (j : Fin 16) :
    realWaveWa (minorantHH : ℝ) j = I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ) := by
  apply Complex.ext
  · simp only [realWaveWa, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_sub]
    unfold minorantHH minorantH minorantEta; push_cast; ring
  · simp only [realWaveWa, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, one_mul, add_zero, sub_zero]
    ring

private lemma realWaveWa_h_eq (j : Fin 16) :
    realWaveWa (minorantH : ℝ) j = I * Real.pi * minorantAtom (j.val : ℤ) := by
  apply Complex.ext
  · simp [realWaveWa]
  · simp [realWaveWa]

lemma compWaveSum1_eq_J1 {α : ℝ} (hα : 1 ≤ α) (s : ℝ) :
    compWaveSum1 (SignCertificate.gaussianParameters hα) s =
      (minorantC1 : ℝ) * minorantP s +
      profileNoP (minorantC0 : ℝ) (compA1 hα) 0 (minorantC0 : ℝ) (compA2 hα) 0 (minorantC2 : ℝ) s := by
  unfold compWaveSum1 profileNoP
  simp_rw [slotDensity_zero_tail, zero_mul, intervalIntegral.integral_zero, Complex.zero_re,
    Finset.sum_const_zero, add_zero]
  simp only [Finset.sum_add_distrib]
  have hP : (minorantC1 : ℝ) * minorantP s =
      ∑ j : Fin 16, waveReal (compS1V (SignCertificate.gaussianParameters hα) j)
        (realWaveWa (minorantH : ℝ) j) s := by
    rw [minorantP_folded_spectral, Complex.re_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range _ 16]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [compS1V_eq, realWaveWa_h_eq]
    unfold waveReal realVCol
    have hmul_re (r : ℝ) (z : ℂ) : r * z.re = ((r : ℂ) * z).re := by simp [Complex.mul_re]
    rw [hmul_re]; congr 1; ring
  have h1 : ∑ j : Fin 16, waveReal (compS1M (SignCertificate.gaussianParameters hα) j)
      (realWaveWa (minorantHH : ℝ) j) s =
      (∑ j : Fin 16, (((minorantC0 : ℝ) : ℂ) * realLCol ⟨0, by decide⟩ j *
        Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) +
      (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec (compA1 hα) k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 20))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [compS1M_eq, realWaveWa_HH_eq]
    unfold waveReal
    rw [add_mul, Complex.add_re, Finset.sum_mul, Complex.re_sum]
  have h2 : ∑ j : Fin 16, waveReal (compS2M (SignCertificate.gaussianParameters hα) j *
      realWaveLam (minorantHH : ℝ) j) (realWaveWb (minorantHH : ℝ) j) s =
      (∑ j : Fin 16, (((minorantC0 : ℝ) : ℂ) * realLCol ⟨0, by decide⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) +
      (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec (compA2 hα) k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 20))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [compS2M_eq]
    unfold waveReal realWaveLam realWaveWb
    rw [add_mul, add_mul, Complex.add_re, Finset.sum_mul, Finset.sum_mul, Complex.re_sum]
  have h4 : ∑ j : Fin 16, waveReal (compS2V (SignCertificate.gaussianParameters hα) j *
      realWaveLam (minorantH : ℝ) j) (realWaveWb (minorantH : ℝ) j) s =
      ∑ j : Fin 16, (((minorantC2 : ℝ) : ℂ) * realVCol j *
        waveLambda minorantH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ)) * s)).re := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [compS2V_eq]; rfl
  rw [hP, h1, h2, h4]; ring

lemma compWaveSum2_eq_J2 {α : ℝ} (hα : 1 ≤ α) (s : ℝ) :
    compWaveSum2 (SignCertificate.gaussianParameters hα) s =
      (minorantC2 : ℝ) * minorantP s +
      profileNoP (minorantC0 : ℝ) (compA2 hα) 0 (minorantC0 : ℝ) (compA1 hα) 0 (minorantC1 : ℝ) s := by
  unfold compWaveSum2 profileNoP
  simp_rw [slotDensity_zero_tail, zero_mul, intervalIntegral.integral_zero, Complex.zero_re,
    Finset.sum_const_zero, add_zero]
  simp only [Finset.sum_add_distrib]
  have hP : (minorantC2 : ℝ) * minorantP s =
      ∑ j : Fin 16, waveReal (compS2V (SignCertificate.gaussianParameters hα) j)
        (realWaveWa (minorantH : ℝ) j) s := by
    rw [minorantP_folded_spectral, Complex.re_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range _ 16]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [compS2V_eq, realWaveWa_h_eq]
    unfold waveReal realVCol
    have hmul_re (r : ℝ) (z : ℂ) : r * z.re = ((r : ℂ) * z).re := by simp [Complex.mul_re]
    rw [hmul_re]; congr 1; ring
  have h1 : ∑ j : Fin 16, waveReal (compS2M (SignCertificate.gaussianParameters hα) j)
      (realWaveWa (minorantHH : ℝ) j) s =
      (∑ j : Fin 16, (((minorantC0 : ℝ) : ℂ) * realLCol ⟨0, by decide⟩ j *
        Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) +
      (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec (compA2 hα) k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 20))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [compS2M_eq, realWaveWa_HH_eq]
    unfold waveReal
    rw [add_mul, Complex.add_re, Finset.sum_mul, Complex.re_sum]
  have h2 : ∑ j : Fin 16, waveReal (compS1M (SignCertificate.gaussianParameters hα) j *
      realWaveLam (minorantHH : ℝ) j) (realWaveWb (minorantHH : ℝ) j) s =
      (∑ j : Fin 16, (((minorantC0 : ℝ) : ℂ) * realLCol ⟨0, by decide⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) +
      (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec (compA1 hα) k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 20))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [compS1M_eq]
    unfold waveReal realWaveLam realWaveWb
    rw [add_mul, add_mul, Complex.add_re, Finset.sum_mul, Finset.sum_mul, Complex.re_sum]
  have h4 : ∑ j : Fin 16, waveReal (compS1V (SignCertificate.gaussianParameters hα) j *
      realWaveLam (minorantH : ℝ) j) (realWaveWb (minorantH : ℝ) j) s =
      ∑ j : Fin 16, (((minorantC1 : ℝ) : ℂ) * realVCol j *
        waveLambda minorantH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ)) * s)).re := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [compS1V_eq]; rfl
  rw [hP, h1, h2, h4]; ring

lemma J1_sub_compWaveSum1_eq {α : ℝ} (hα : 1 ≤ α) (v w : FiniteJets × TailJets) {s : ℝ} (hs : 0 ≤ s) :
    J1 (restoreNodes (compA1 hα) (compA2 hα) v w) s - compWaveSum1 (SignCertificate.gaussianParameters hα) s =
      profileNoP 0 ((1 / 2 : ℝ) • (v.1 + w.1)) ((1 / 2 : ℝ) • (v.2 + w.2))
                 0 ((1 / 2 : ℝ) • (v.1 - w.1)) ((1 / 2 : ℝ) • (v.2 - w.2)) 0 s := by
  rw [restoreNodes, J1_eq_minorantP_add_profileNoP _ _ _ _ hs, compWaveSum1_eq_J1 hα s]
  unfold profileNoP
  simp only [slotDensity_zero_tail, zero_mul, intervalIntegral.integral_zero, Complex.zero_re,
    Finset.sum_const_zero, Complex.ofReal_zero, add_zero, zero_add]
  have hdiff (a b : FiniteJets) (f : Fin 20 → Fin 16 → ℂ) :
      (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec (a + b) k : ℂ) * f k j).re) -
      (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec a k : ℂ) * f k j).re) =
      ∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec b k : ℂ) * f k j).re := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.sub_re]
    congr 1
    have hadd : finiteJetsToVec (a + b) k = finiteJetsToVec a k + finiteJetsToVec b k := rfl
    rw [hadd]; push_cast; ring
  have h1 := hdiff (compA1 hα) ((1 / 2 : ℝ) • (v.1 + w.1)) (fun k j =>
    realLCol ⟨k.val + 2, by omega⟩ j *
      Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s))
  have h2 := hdiff (compA2 hα) ((1 / 2 : ℝ) • (v.1 - w.1)) (fun k j =>
    realLCol ⟨k.val + 2, by omega⟩ j * waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
      Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s))
  simp_rw [← mul_assoc] at h1 h2
  linarith

lemma J2_sub_compWaveSum2_eq {α : ℝ} (hα : 1 ≤ α) (v w : FiniteJets × TailJets) {s : ℝ} (hs : 0 ≤ s) :
    J2 (restoreNodes (compA1 hα) (compA2 hα) v w) s - compWaveSum2 (SignCertificate.gaussianParameters hα) s =
      profileNoP 0 ((1 / 2 : ℝ) • (v.1 - w.1)) ((1 / 2 : ℝ) • (v.2 - w.2))
                 0 ((1 / 2 : ℝ) • (v.1 + w.1)) ((1 / 2 : ℝ) • (v.2 + w.2)) 0 s := by
  rw [restoreNodes, J2_eq_minorantP_add_profileNoP _ _ _ _ hs, compWaveSum2_eq_J2 hα s]
  unfold profileNoP
  simp only [slotDensity_zero_tail, zero_mul, intervalIntegral.integral_zero, Complex.zero_re,
    Finset.sum_const_zero, Complex.ofReal_zero, add_zero, zero_add]
  have hdiff (a b : FiniteJets) (f : Fin 20 → Fin 16 → ℂ) :
      (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec (a + b) k : ℂ) * f k j).re) -
      (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec a k : ℂ) * f k j).re) =
      ∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec b k : ℂ) * f k j).re := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.sub_re]
    congr 1
    have hadd : finiteJetsToVec (a + b) k = finiteJetsToVec a k + finiteJetsToVec b k := rfl
    rw [hadd]; push_cast; ring
  have h1 := hdiff (compA2 hα) ((1 / 2 : ℝ) • (v.1 - w.1)) (fun k j =>
    realLCol ⟨k.val + 2, by omega⟩ j *
      Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s))
  have h2 := hdiff (compA1 hα) ((1 / 2 : ℝ) • (v.1 + w.1)) (fun k j =>
    realLCol ⟨k.val + 2, by omega⟩ j * waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
      Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s))
  simp_rw [← mul_assoc] at h1 h2
  linarith

/-! ### 4. Uniform second-derivative bound for `profileNoPDeriv 2` -/

private lemma norm_waveLambda_eq {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    ‖waveLambda κ t‖ = Real.sqrt (waveX κ t) := by
  unfold waveLambda waveX
  have hden : 0 < κ ^ 2 + t ^ 2 := by positivity
  rw [norm_div, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    one_mul, zero_add]
  have hnorm_den : ‖(triB : ℂ) * ((κ : ℂ) ^ 2 + (t : ℂ) ^ 2)‖ = triB * (κ ^ 2 + t ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg triB_pos.le]
    have hcast : ((κ : ℂ) ^ 2 + (t : ℂ) ^ 2) = ((κ ^ 2 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hden.le]
  rw [hnorm_den, show κ * κ + t * t = κ ^ 2 + t ^ 2 by ring]
  have hB : (minorantB : ℝ) = 1 / triB ^ 2 := by
    have htb := triB_sq
    have hBval : (minorantB : ℝ) = 4 / 3 := by norm_num [minorantB]
    rw [hBval]; field_simp [triB_ne_zero]; linarith
  rw [hB, div_div, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
    Real.sqrt_mul (sq_nonneg triB), Real.sqrt_sq triB_pos.le]
  have hsqrt_pos : 0 < Real.sqrt (κ ^ 2 + t ^ 2) := Real.sqrt_pos.mpr hden
  field_simp [triB_ne_zero, hsqrt_pos.ne']
  rw [Real.sq_sqrt hden.le]

private lemma slotIntegral_norm_le_120 (w : TailJets) (g : ℝ → ℂ) (hg : Continuous g)
    (M : ℝ) (hM : 0 ≤ M) (hgM : ∀ t ∈ Set.Icc (0 : ℝ) (5 / 6), ‖g t‖ ≤ M) :
    |∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
      slotDensity (jetsToNodes 0 w) j t * g t).re| ≤ 120 * M * ‖w‖ := by
  have hslot (j : ℤ) (hj : j ∈ Finset.Icc (1 : ℤ) 15) :
      |(∫ t in minorantAtom (j - 1)..minorantAtom j, slotDensity (jetsToNodes 0 w) j t * g t).re| ≤
        ∑' m : minorantTail,
          (|w (m, false)| * variationC j + |w (m, true)| * variationD j) * M := by
    have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
    have hj_mem := Finset.mem_Icc.mp hj
    have hsub_Icc : ∀ t ∈ Set.Icc (minorantAtom (j - 1)) (minorantAtom j), t ∈ Set.Icc (0 : ℝ) (5 / 6) := by
      intro t ht
      constructor
      · refine le_trans ?_ ht.1
        unfold minorantAtom
        have : (0 : ℝ) ≤ ((j - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ j - 1)
        exact div_nonneg this (by norm_num)
      · refine ht.2.trans ?_
        unfold minorantAtom
        have : (j : ℝ) ≤ 15 := by exact_mod_cast hj_mem.2
        linarith
    have hs := slotIntegral_hasSum_tail (jetsToNodes 0 w) j g hg
    have hterm (m : minorantTail) :
        ‖∫ t in minorantAtom (j - 1)..minorantAtom j,
          (((jetsToNodes 0 w).a m : ℂ) * tailDensityC j m.val t +
           ((jetsToNodes 0 w).b m : ℂ) * tailDensityD j m.val t) * g t‖ ≤
        (|w (m, false)| * variationC j + |w (m, true)| * variationD j) * M := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm hab (μ := MeasureTheory.volume)
        (f := fun t => (((jetsToNodes 0 w).a m : ℂ) * tailDensityC j m.val t +
          ((jetsToNodes 0 w).b m : ℂ) * tailDensityD j m.val t) * g t)
      have h2 : ∫ t in minorantAtom (j - 1)..minorantAtom j,
          ‖(((jetsToNodes 0 w).a m : ℂ) * tailDensityC j m.val t +
            ((jetsToNodes 0 w).b m : ℂ) * tailDensityD j m.val t) * g t‖ ≤
          ∫ t in minorantAtom (j - 1)..minorantAtom j,
            (|w (m, false)| * ‖tailDensityC j m.val t‖ + |w (m, true)| * ‖tailDensityD j m.val t‖) * M := by
        have hcL : Continuous fun t => ‖(((jetsToNodes 0 w).a m : ℂ) * tailDensityC j m.val t +
            ((jetsToNodes 0 w).b m : ℂ) * tailDensityD j m.val t) * g t‖ := by
          have hC := tailDensityC_continuous j m.val
          have hD : Continuous (tailDensityD j m.val) := by unfold tailDensityD; fun_prop
          fun_prop
        have hcR : Continuous fun t =>
            (|w (m, false)| * ‖tailDensityC j m.val t‖ + |w (m, true)| * ‖tailDensityD j m.val t‖) * M := by
          have hC := tailDensityC_continuous j m.val
          have hD : Continuous (tailDensityD j m.val) := by unfold tailDensityD; fun_prop
          fun_prop
        refine intervalIntegral.integral_mono_on hab (hcL.intervalIntegrable _ _) (hcR.intervalIntegrable _ _) fun t ht => ?_
        rw [norm_mul]
        have htri : ‖((jetsToNodes 0 w).a m : ℂ) * tailDensityC j m.val t +
            ((jetsToNodes 0 w).b m : ℂ) * tailDensityD j m.val t‖ ≤
            |w (m, false)| * ‖tailDensityC j m.val t‖ + |w (m, true)| * ‖tailDensityD j m.val t‖ := by
          have h := norm_add_le (((jetsToNodes 0 w).a m : ℂ) * tailDensityC j m.val t)
            (((jetsToNodes 0 w).b m : ℂ) * tailDensityD j m.val t)
          simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, jetsToNodes] using h
        exact mul_le_mul htri (hgM t (hsub_Icc t ht)) (norm_nonneg _)
          (add_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
      have h3 : ∫ t in minorantAtom (j - 1)..minorantAtom j,
          (|w (m, false)| * ‖tailDensityC j m.val t‖ + |w (m, true)| * ‖tailDensityD j m.val t‖) * M ≤
          (|w (m, false)| * variationC j + |w (m, true)| * variationD j) * M := by
        rw [intervalIntegral.integral_mul_const]
        refine mul_le_mul_of_nonneg_right ?_ hM
        have hiC : IntervalIntegrable (fun t => |w (m, false)| * ‖tailDensityC j m.val t‖)
            MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) :=
          (continuous_const.mul (tailDensityC_continuous j m.val).norm).intervalIntegrable _ _
        have hiD : IntervalIntegrable (fun t => |w (m, true)| * ‖tailDensityD j m.val t‖)
            MeasureTheory.volume (minorantAtom (j - 1)) (minorantAtom j) :=
          (continuous_const.mul (by unfold tailDensityD; fun_prop : Continuous (tailDensityD j m.val)).norm).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hiC hiD, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (tailDensityC_variation j m.val) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (tailDensityD_variation j m.val) (abs_nonneg _))
      exact (h1.trans h2).trans h3
    have hRsum : Summable fun m : minorantTail => (|w (m, false)| * variationC j + |w (m, true)| * variationD j) * M :=
      (((summable_lp_tail_factor w false).mul_right (variationC j)).add
        ((summable_lp_tail_factor w true).mul_right (variationD j))).mul_right M
    have hLsum : Summable fun m : minorantTail =>
        ‖∫ t in minorantAtom (j - 1)..minorantAtom j,
          (((jetsToNodes 0 w).a m : ℂ) * tailDensityC j m.val t +
           ((jetsToNodes 0 w).b m : ℂ) * tailDensityD j m.val t) * g t‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hRsum
    rw [← hs.tsum_eq]
    exact ((Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm hLsum)).trans
      (hLsum.tsum_le_tsum hterm hRsum)
  have hsum_j : ∀ j ∈ Finset.Icc (1 : ℤ) 15,
      Summable fun m : minorantTail => (|w (m, false)| * variationC j + |w (m, true)| * variationD j) * M := fun j _ =>
    (((summable_lp_tail_factor w false).mul_right (variationC j)).add
      ((summable_lp_tail_factor w true).mul_right (variationD j))).mul_right M
  calc |∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity (jetsToNodes 0 w) j t * g t).re|
      ≤ ∑ j ∈ Finset.Icc (1 : ℤ) 15, |(∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity (jetsToNodes 0 w) j t * g t).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc (1 : ℤ) 15, ∑' m : minorantTail,
          (|w (m, false)| * variationC j + |w (m, true)| * variationD j) * M := Finset.sum_le_sum hslot
    _ = ∑' m : minorantTail, ∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (|w (m, false)| * variationC j + |w (m, true)| * variationD j) * M :=
        (Summable.tsum_finsetSum hsum_j).symm
    _ ≤ ∑' m : minorantTail, (|w (m, false)| + |w (m, true)|) * (120 * M) := by
        refine (summable_sum hsum_j).tsum_le_tsum (fun m => ?_)
          (((summable_lp_tail_factor w false).add (summable_lp_tail_factor w true)).mul_right _)
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 : |w (m, false)| * ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationC j ≤ |w (m, false)| * 120 :=
          mul_le_mul_of_nonneg_left variationC_sum_le_120 (abs_nonneg _)
        have h2 : |w (m, true)| * ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationD j ≤ |w (m, true)| * 120 :=
          mul_le_mul_of_nonneg_left variationD_sum_le_120 (abs_nonneg _)
        nlinarith
    _ = 120 * M * ‖w‖ := by rw [tsum_mul_right, tailJets_norm_eq]; ring

/-- Master uniform curvature bound: for any anchor `i : Fin 5` and any `s ≥ curvAnchor i`,
`|profileNoPDeriv 2 ... s| ≤ 2 * (M_f * finiteCurv i + M_t * tailCurv i + M_c * constCurv i)`. -/
theorem abs_profileNoPDeriv_two_le (i : Fin 5) {s : ℝ} (hs : curvAnchor i ≤ s)
    (c₀ : ℝ) (u₁ : FiniteJets) (w₁ : TailJets)
    (c₀_opp : ℝ) (u₂ : FiniteJets) (w₂ : TailJets) (C_opp : ℝ)
    {Mf Mt Mc : ℝ} (hMf1 : |c₀| + ‖u₁‖ ≤ Mf) (hMf2 : |c₀_opp| + ‖u₂‖ ≤ Mf)
    (hMt1 : ‖w₁‖ ≤ Mt) (hMt2 : ‖w₂‖ ≤ Mt) (hMc : |C_opp| ≤ Mc) :
    |profileNoPDeriv 2 c₀ u₁ w₁ c₀_opp u₂ w₂ C_opp s| ≤
      2 * (Mf * SignCertificate.finiteCurv i.val +
           Mt * SignCertificate.tailCurv i.val +
           Mc * SignCertificate.constCurv i.val) := by
  have hMf_nn : 0 ≤ Mf := le_trans (add_nonneg (abs_nonneg _) (norm_nonneg _)) hMf1
  have hMt_nn : 0 ≤ Mt := le_trans (norm_nonneg _) hMt1
  have hMc_nn : 0 ≤ Mc := le_trans (abs_nonneg _) hMc
  -- Define the max finite-column sums A_max and B_max
  let sumA (idx : Fin 22) : ℝ := ∑ j : Fin 16,
    (Real.pi * Real.sqrt (minorantAtom (j.val : ℤ) ^ 2 + ((minorantHH : ℝ) - minorantH) ^ 2)) ^ 2 *
      Real.exp (-(Real.pi * ((minorantHH : ℝ) - minorantH) * curvAnchor i)) * ‖realLCol idx j‖
  let sumB (idx : Fin 22) : ℝ := ∑ j : Fin 16,
    (waveDamp (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ))) ^ 2 *
      Real.sqrt (waveX (minorantHH : ℝ) (minorantAtom (j.val : ℤ))) *
      Real.exp (-(waveE (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * curvAnchor i)) *
      ‖realLCol idx j‖
  have hA_ex : ∃ idxA : Fin 22, ∀ idx : Fin 22, sumA idx ≤ sumA idxA := by
    obtain ⟨idxA, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 22)) sumA Finset.univ_nonempty
    exact ⟨idxA, fun idx => hmax idx (Finset.mem_univ idx)⟩
  have hB_ex : ∃ idxB : Fin 22, ∀ idx : Fin 22, sumB idx ≤ sumB idxB := by
    obtain ⟨idxB, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 22)) sumB Finset.univ_nonempty
    exact ⟨idxB, fun idx => hmax idx (Finset.mem_univ idx)⟩
  obtain ⟨idxA, hidxA⟩ := hA_ex
  obtain ⟨idxB, hidxB⟩ := hB_ex
  have hAB_le : sumA idxA + sumB idxB ≤ 2 * SignCertificate.finiteCurv i.val := by
    have h := valL_bound_pair i idxA idxB; linarith
  -- Helper: bound one own-side finite column
  have hown_col (c : ℝ) (idx : Fin 22) :
      |∑ j : Fin 16, ((c : ℂ) * realLCol idx j *
        (I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) ^ 2 *
        Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re| ≤
      |c| * sumA idx := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hnorm_w : ‖I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)‖ =
        Real.pi * Real.sqrt (minorantAtom (j.val : ℤ) ^ 2 + ((minorantHH : ℝ) - minorantH) ^ 2) := by
      have heq : I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ) =
          realWaveWa (minorantHH : ℝ) j := (realWaveWa_HH_eq j).symm
      rw [heq, norm_realWaveWa]; congr 2; ring
    have hre_exp : ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s).re =
        -(Real.pi * ((minorantHH : ℝ) - minorantH) * s) := by
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_sub]
      unfold minorantHH minorantH minorantEta; push_cast; ring
    have hexp_le : Real.exp (-(Real.pi * ((minorantHH : ℝ) - minorantH) * s)) ≤
        Real.exp (-(Real.pi * ((minorantHH : ℝ) - minorantH) * curvAnchor i)) := by
      apply Real.exp_le_exp.mpr
      have hpos : 0 < Real.pi * ((minorantHH : ℝ) - minorantH) := by
        unfold minorantHH minorantH; positivity
      nlinarith
    rw [hnorm_w, hre_exp]
    have hmul := mul_le_mul_of_nonneg_left hexp_le
      (mul_nonneg (mul_nonneg (abs_nonneg c) (norm_nonneg (realLCol idx j)))
        (sq_nonneg (Real.pi * Real.sqrt (minorantAtom (j.val : ℤ) ^ 2 + ((minorantHH : ℝ) - minorantH) ^ 2))))
    linarith
  -- Helper: bound one opposite-side finite column
  have hopp_col (c : ℝ) (idx : Fin 22) :
      |∑ j : Fin 16, ((c : ℂ) * realLCol idx j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) ^ 2 *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re| ≤
      |c| * sumB idx := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_waveLambda_eq (by norm_num [minorantHH] : (0 : ℝ) < minorantHH),
      wave_phase_curvature (by norm_num [minorantHH] : (minorantHH : ℝ) ≠ 0),
      wave_phase_norm]
    have hE_pos : 0 < waveE (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)) := by
      unfold waveE
      have hj0 : 0 ≤ minorantAtom (j.val : ℤ) := by unfold minorantAtom; positivity
      have hj56 : minorantAtom (j.val : ℤ) ≤ 5 / 6 := by
        unfold minorantAtom
        have : ((j.val : ℤ) : ℝ) ≤ 15 := by exact_mod_cast (Nat.lt_succ_iff.mp j.isLt)
        linarith
      exact mul_pos Real.pi_pos (lt_of_lt_of_le wave_endpoint_Hh
        (wave_damping_lower (by norm_num [minorantHH] : (0 : ℝ) < minorantHH) hj0 hj56))
    have hexp_le : Real.exp (-waveE (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * s) ≤
        Real.exp (-(waveE (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * curvAnchor i)) := by
      apply Real.exp_le_exp.mpr; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hexp_le
      (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg c) (norm_nonneg (realLCol idx j)))
        (Real.sqrt_nonneg (waveX (minorantHH : ℝ) (minorantAtom (j.val : ℤ)))))
        (sq_nonneg (waveDamp (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)))))
    linarith
  -- Bound the 7 pieces of profileNoPDeriv 2
  have h12 : |(∑ j : Fin 16, ((c₀ : ℂ) * realLCol ⟨0, by decide⟩ j *
        (I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) ^ 2 *
        Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re) +
      (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u₁ k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        (I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) ^ 2 *
        Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re)| ≤
      Mf * sumA idxA := by
    have hnorm_u1 : ‖u₁‖ = ∑ k : Fin 20, |finiteJetsToVec u₁ k| := by
      have h := norm_finiteJetsOfVec (finiteJetsToVec u₁); rwa [finiteJets_roundtrip] at h
    have hA_nn : 0 ≤ sumA idxA := Finset.sum_nonneg fun j _ => by positivity
    have h1 := (hown_col c₀ ⟨0, by decide⟩).trans (mul_le_mul_of_nonneg_left (hidxA ⟨0, by decide⟩) (abs_nonneg _))
    have h2 : |∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u₁ k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        (I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) ^ 2 *
        Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re| ≤
        ‖u₁‖ * sumA idxA := by
      rw [hnorm_u1, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      exact (hown_col (finiteJetsToVec u₁ k) ⟨k.val + 2, by omega⟩).trans
        (mul_le_mul_of_nonneg_left (hidxA ⟨k.val + 2, by omega⟩) (abs_nonneg _))
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (|c₀| + ‖u₁‖) * sumA idxA := by linarith
      _ ≤ Mf * sumA idxA := mul_le_mul_of_nonneg_right hMf1 hA_nn
  have h45 : |(∑ j : Fin 16, ((c₀_opp : ℂ) * realLCol ⟨0, by decide⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) ^ 2 *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re) +
      (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u₂ k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) ^ 2 *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re)| ≤
      Mf * sumB idxB := by
    have hnorm_u2 : ‖u₂‖ = ∑ k : Fin 20, |finiteJetsToVec u₂ k| := by
      have h := norm_finiteJetsOfVec (finiteJetsToVec u₂); rwa [finiteJets_roundtrip] at h
    have hB_nn : 0 ≤ sumB idxB := Finset.sum_nonneg fun j _ => by positivity
    have h4 := (hopp_col c₀_opp ⟨0, by decide⟩).trans (mul_le_mul_of_nonneg_left (hidxB ⟨0, by decide⟩) (abs_nonneg _))
    have h5 : |∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u₂ k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) ^ 2 *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re| ≤
        ‖u₂‖ * sumB idxB := by
      rw [hnorm_u2, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      exact (hopp_col (finiteJetsToVec u₂ k) ⟨k.val + 2, by omega⟩).trans
        (mul_le_mul_of_nonneg_left (hidxB ⟨k.val + 2, by omega⟩) (abs_nonneg _))
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (|c₀_opp| + ‖u₂‖) * sumB idxB := by linarith
      _ ≤ Mf * sumB idxB := mul_le_mul_of_nonneg_right hMf2 hB_nn
  have h6 : |∑ j : Fin 16, ((C_opp : ℂ) * realVCol j *
      waveLambda minorantH (minorantAtom (j.val : ℤ)) *
      (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ))) ^ 2 *
      Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ)) * s)).re| ≤
      2 * Mc * SignCertificate.constCurv i.val := by
    have hC_sum : |∑ j : Fin 16, ((C_opp : ℂ) * realVCol j *
        waveLambda minorantH (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ))) ^ 2 *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ)) * s)).re| ≤
        |C_opp| * ∑ j : Fin 16,
          (waveDamp (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ))) ^ 2 *
            Real.sqrt (waveX (minorantH : ℝ) (minorantAtom (j.val : ℤ))) *
            Real.exp (-(waveE (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * curvAnchor i)) *
            ‖foldWeight (j.val : ℤ) * minorantPCoeff (j.val : ℤ)‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        norm_waveLambda_eq minorantH_pos,
        wave_phase_curvature minorantH_pos.ne', wave_phase_norm]
      have hE_pos : 0 < waveE (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)) := by
        unfold waveE
        have hj0 : 0 ≤ minorantAtom (j.val : ℤ) := by unfold minorantAtom; positivity
        have hj56 : minorantAtom (j.val : ℤ) ≤ 5 / 6 := by
          unfold minorantAtom
          have : ((j.val : ℤ) : ℝ) ≤ 15 := by exact_mod_cast (Nat.lt_succ_iff.mp j.isLt)
          linarith
        exact mul_pos Real.pi_pos (lt_of_lt_of_le wave_endpoint_hh (wave_damping_lower minorantH_pos hj0 hj56))
      have hexp_le : Real.exp (-waveE (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * s) ≤
          Real.exp (-(waveE (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * curvAnchor i)) := by
        apply Real.exp_le_exp.mpr; nlinarith
      have hmul := mul_le_mul_of_nonneg_left hexp_le
        (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg C_opp) (norm_nonneg (realVCol j)))
          (Real.sqrt_nonneg (waveX (minorantH : ℝ) (minorantAtom (j.val : ℤ)))))
          (sq_nonneg (waveDamp (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)))))
      unfold realVCol at hmul ⊢
      linarith
    have hvalC := valC_bound i
    have hsum_nn : 0 ≤ ∑ j : Fin 16,
        (waveDamp (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ))) ^ 2 *
          Real.sqrt (waveX (minorantH : ℝ) (minorantAtom (j.val : ℤ))) *
          Real.exp (-(waveE (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * curvAnchor i)) *
          ‖foldWeight (j.val : ℤ) * minorantPCoeff (j.val : ℤ)‖ :=
      Finset.sum_nonneg fun j _ => by positivity
    nlinarith
  -- Bound the two tail integrals (pieces 3 and 7)
  have h3 : |∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
      slotDensity (jetsToNodes 0 w₁) j t * (I * Real.pi * t) ^ 2 * Complex.exp (I * Real.pi * t * s)).re| ≤
      120 * (Real.pi * (5 / 6 : ℝ)) ^ 2 * Mt := by
    have hg : Continuous fun t : ℝ => (I * Real.pi * (t : ℂ)) ^ 2 * Complex.exp (I * Real.pi * t * s) := by fun_prop
    have hbd := slotIntegral_norm_le_120 w₁ _ hg ((Real.pi * (5 / 6 : ℝ)) ^ 2) (by positivity) (fun t ht => by
      rw [norm_mul, norm_pow, Complex.norm_exp]
      have hre : (I * Real.pi * (t : ℂ) * s).re = 0 := by simp [Complex.mul_re]
      rw [hre, Real.exp_zero, mul_one]
      have hnw : ‖I * Real.pi * (t : ℂ)‖ = Real.pi * t := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg ht.1]
      rw [hnw]
      exact pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le ht.1)
        (mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le) 2)
    have hcongr : ∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes 0 w₁) j t * (I * Real.pi * t) ^ 2 * Complex.exp (I * Real.pi * t * s)).re =
        ∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes 0 w₁) j t * ((I * Real.pi * t) ^ 2 * Complex.exp (I * Real.pi * t * s))).re :=
      Finset.sum_congr rfl fun j _ => congrArg Complex.re (intervalIntegral.integral_congr fun t _ => by ring)
    rw [hcongr]
    exact hbd.trans (mul_le_mul_of_nonneg_left hMt1 (by positivity))
  -- For piece 7, pick the maximizer t2 ∈ [0, 5/6] of the continuous tail kernel
  let kerT (t : ℝ) : ℝ :=
    (waveDamp (minorantH : ℝ) (minorantH : ℝ) t) ^ 2 * Real.sqrt (waveX (minorantH : ℝ) t) *
      Real.exp (-(waveE (minorantH : ℝ) (minorantH : ℝ) t * curvAnchor i))
  have hkerT_cont : Continuous kerT := by
    have hk : (0 : ℝ) < minorantH := minorantH_pos
    have hdenR : ∀ t : ℝ, (minorantH : ℝ) ^ 2 + t ^ 2 ≠ 0 := fun t => by positivity
    have hX : Continuous (waveX minorantH) := by unfold waveX; exact continuous_const.div (by fun_prop) hdenR
    unfold kerT waveDamp waveE
    fun_prop
  obtain ⟨t2, ht2_mem, ht2_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by norm_num, by norm_num⟩ : (Set.Icc (0 : ℝ) (5 / 6)).Nonempty) hkerT_cont.continuousOn
  have h7 : |∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
      slotDensity (jetsToNodes 0 w₂) j t * waveLambda minorantH t *
      (I * Real.pi * waveZeta minorantH minorantH t) ^ 2 *
      Complex.exp (I * Real.pi * waveZeta minorantH minorantH t * s)).re| ≤
      120 * kerT t2 * Mt := by
    have hg : Continuous fun t : ℝ => waveLambda minorantH t *
        (I * Real.pi * waveZeta minorantH minorantH t) ^ 2 *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantH t * s) :=
      (cont_waveLambda_h.mul ((continuous_const.mul cont_waveZeta_hh).pow 2)).mul
        ((continuous_const.mul cont_waveZeta_hh |>.mul continuous_const).cexp)
    have hbd := slotIntegral_norm_le_120 w₂ _ hg (kerT t2) (by unfold kerT; positivity) (fun t ht => by
      rw [norm_mul, norm_mul, norm_pow, norm_waveLambda_eq minorantH_pos,
        wave_phase_curvature minorantH_pos.ne', wave_phase_norm]
      have hE_pos : 0 < waveE (minorantH : ℝ) (minorantH : ℝ) t := by
        unfold waveE
        exact mul_pos Real.pi_pos (lt_of_lt_of_le wave_endpoint_hh (wave_damping_lower minorantH_pos ht.1 ht.2))
      have hexp_le : Real.exp (-waveE (minorantH : ℝ) (minorantH : ℝ) t * s) ≤
          Real.exp (-(waveE (minorantH : ℝ) (minorantH : ℝ) t * curvAnchor i)) := by
        apply Real.exp_le_exp.mpr; nlinarith
      have hle : Real.sqrt (waveX minorantH t) * (waveDamp minorantH minorantH t) ^ 2 *
          Real.exp (-waveE minorantH minorantH t * s) ≤ kerT t := by
        unfold kerT
        have h1 := mul_le_mul_of_nonneg_left hexp_le
          (mul_nonneg (sq_nonneg (waveDamp (minorantH : ℝ) (minorantH : ℝ) t)) (Real.sqrt_nonneg (waveX (minorantH : ℝ) t)))
        have h2 : Real.sqrt (waveX (minorantH : ℝ) t) * (waveDamp (minorantH : ℝ) (minorantH : ℝ) t) ^ 2 *
            Real.exp (-waveE (minorantH : ℝ) (minorantH : ℝ) t * s) =
            (waveDamp (minorantH : ℝ) (minorantH : ℝ) t) ^ 2 * Real.sqrt (waveX (minorantH : ℝ) t) *
            Real.exp (-waveE (minorantH : ℝ) (minorantH : ℝ) t * s) := by ring
        linarith
      exact hle.trans (ht2_max ht))
    have hcongr : ∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes 0 w₂) j t * waveLambda minorantH t *
        (I * Real.pi * waveZeta minorantH minorantH t) ^ 2 *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantH t * s)).re =
        ∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes 0 w₂) j t * (waveLambda minorantH t *
        (I * Real.pi * waveZeta minorantH minorantH t) ^ 2 *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantH t * s))).re :=
      Finset.sum_congr rfl fun j _ => congrArg Complex.re (intervalIntegral.integral_congr fun t _ => by ring)
    rw [hcongr]
    exact hbd.trans (mul_le_mul_of_nonneg_left hMt2 (by unfold kerT; positivity))
  have hT_le : 120 * ((Real.pi * (5 / 6 : ℝ)) ^ 2 + kerT t2) ≤ 2 * SignCertificate.tailCurv i.val := by
    have h := valT_bound_pair i (by norm_num) le_rfl ht2_mem.1 ht2_mem.2
    linarith
  -- Combine all 7 pieces via triangle inequality
  unfold profileNoPDeriv
  set S1 := ∑ j : Fin 16, ((c₀ : ℂ) * realLCol ⟨0, by decide⟩ j *
    (I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) ^ 2 *
    Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re
  set S2 := ∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u₁ k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
    (I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) ^ 2 *
    Complex.exp ((I * Real.pi * minorantAtom (j.val : ℤ) - Real.pi * (minorantEta : ℝ)) * s)).re
  set S3 := ∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
    slotDensity (jetsToNodes 0 w₁) j t * (I * Real.pi * t) ^ 2 * Complex.exp (I * Real.pi * t * s)).re
  set S4 := ∑ j : Fin 16, ((c₀_opp : ℂ) * realLCol ⟨0, by decide⟩ j *
    waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
    (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) ^ 2 *
    Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re
  set S5 := ∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u₂ k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
    waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
    (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) ^ 2 *
    Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * s)).re
  set S6 := ∑ j : Fin 16, ((C_opp : ℂ) * realVCol j *
    waveLambda minorantH (minorantAtom (j.val : ℤ)) *
    (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ))) ^ 2 *
    Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ)) * s)).re
  set S7 := ∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
    slotDensity (jetsToNodes 0 w₂) j t * waveLambda minorantH t *
    (I * Real.pi * waveZeta minorantH minorantH t) ^ 2 *
    Complex.exp (I * Real.pi * waveZeta minorantH minorantH t * s)).re
  have htri : |S1 + S2 + S3 + S4 + S5 + S6 + S7| ≤ |S1 + S2| + |S4 + S5| + |S3| + |S7| + |S6| := by
    have : S1 + S2 + S3 + S4 + S5 + S6 + S7 = (S1 + S2) + (S4 + S5) + S3 + S7 + S6 := by ring
    rw [this]
    have t1 := abs_add_le ((S1 + S2) + (S4 + S5) + S3 + S7) S6
    have t2 := abs_add_le ((S1 + S2) + (S4 + S5) + S3) S7
    have t3 := abs_add_le ((S1 + S2) + (S4 + S5)) S3
    have t4 := abs_add_le (S1 + S2) (S4 + S5)
    linarith
  nlinarith

/-! ### 5. Cell lower-endpoint check and main `ProfileAccuracy` theorem -/

private def cellAnchorCheck (m : ℕ) (Y : Enclosure) : Bool :=
  let step := SignCertificate.cellStep m Y
  let s0 : ℤ := if step = 0 then 0 else if step = 1 then scale else 2 * scale
  decide (0 < m ∧ s0 ≤ (m : ℤ) * scale ∧ s0 ≤ (m : ℤ) * scale + Y.lo)

private lemma cellAnchorCheck_all : cells.all (fun r => cellAnchorCheck r.1 r.2) = true := by decide

private lemma cell_segment_ge_anchor {m : ℕ} {Y : Enclosure} (hrow : (m, Y) ∈ cells)
    {y t τ : ℝ} (hy : Y.holds y) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    0 < (m : ℝ) ∧
    0 ≤ (m : ℝ) + y * t ∧
    curvAnchor ⟨SignCertificate.cellStep m Y, by unfold SignCertificate.cellStep; split_ifs <;> omega⟩ ≤
      (m : ℝ) + τ * (y * t) := by
  have hchk := List.all_eq_true.mp cellAnchorCheck_all (m, Y) hrow
  simp only [cellAnchorCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hm_pos, hm_ge, hmY_ge⟩ := hchk
  have hs : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast scale_pos
  have hanc : curvAnchor ⟨SignCertificate.cellStep m Y, by unfold SignCertificate.cellStep; split_ifs <;> omega⟩ =
      ((if SignCertificate.cellStep m Y = 0 then (0 : ℤ)
        else if SignCertificate.cellStep m Y = 1 then scale else 2 * scale : ℤ) : ℝ) / (scale : ℝ) := by
    unfold SignCertificate.cellStep
    split_ifs <;> simp [curvAnchor, div_self hs.ne'] <;> field_simp [hs.ne']
  have hm_ge' : curvAnchor ⟨SignCertificate.cellStep m Y, by unfold SignCertificate.cellStep; split_ifs <;> omega⟩ ≤ (m : ℝ) := by
    rw [hanc, div_le_iff₀ hs]; exact_mod_cast hm_ge
  have hmY_ge' : curvAnchor ⟨SignCertificate.cellStep m Y, by unfold SignCertificate.cellStep; split_ifs <;> omega⟩ ≤ (m : ℝ) + y := by
    rw [hanc]
    have h1 : ((if SignCertificate.cellStep m Y = 0 then (0 : ℤ)
        else if SignCertificate.cellStep m Y = 1 then scale else 2 * scale : ℤ) : ℝ) / (scale : ℝ) ≤
        (m : ℝ) + (Y.lo : ℝ) / (scale : ℝ) := by
      rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
      exact_mod_cast hmY_ge
    linarith [hy.1]
  have hanc_nn : 0 ≤ curvAnchor ⟨SignCertificate.cellStep m Y, by unfold SignCertificate.cellStep; split_ifs <;> omega⟩ := by
    unfold SignCertificate.cellStep; split_ifs <;> simp [curvAnchor]
  have hconv (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      curvAnchor ⟨SignCertificate.cellStep m Y, by unfold SignCertificate.cellStep; split_ifs <;> omega⟩ ≤
        (m : ℝ) + u * y := by
    have h1 := mul_le_mul_of_nonneg_left hm_ge' (sub_nonneg.mpr hu.2)
    have h2 := mul_le_mul_of_nonneg_left hmY_ge' hu.1
    linarith
  have hτt : τ * t ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hτ.1 ht.1, by nlinarith [hτ.1, hτ.2, ht.1, ht.2]⟩
  refine ⟨by exact_mod_cast hm_pos, ?_, ?_⟩
  · have := hconv t ht; linarith
  · have := hconv (τ * t) hτt; linarith

theorem profileAccuracy_of_residuals {α : ℝ} (hα : 1 ≤ α) (v w : FiniteJets × TailJets)
    (hres : ∀ ε : ℝ, |ε| = 1 →
      ‖(1 / 2 : ℝ) • (v.1 + ε • w.1)‖ < 1 / 10 ^ 5 ∧
      ‖(1 / 2 : ℝ) • (v.2 + ε • w.2)‖ < 3 / 10 ^ 9) :
    ProfileAccuracy hα (restoreNodes (compA1 hα) (compA2 hα) v w) := by
  set p := restoreNodes (compA1 hα) (compA2 hα) v w
  set e := SignCertificate.gaussianParameters hα
  set δu₁ : FiniteJets := (1 / 2 : ℝ) • (v.1 + w.1)
  set δu₂ : FiniteJets := (1 / 2 : ℝ) • (v.1 - w.1)
  set δw₁ : TailJets := (1 / 2 : ℝ) • (v.2 + w.2)
  set δw₂ : TailJets := (1 / 2 : ℝ) • (v.2 - w.2)
  have hε1 := hres 1 (by norm_num)
  have hεm1 := hres (-1) (by norm_num)
  have hδu1 : ‖δu₁‖ < 1 / 10 ^ 5 := by simpa [δu₁] using hε1.1
  have hδw1 : ‖δw₁‖ < 3 / 10 ^ 9 := by simpa [δw₁] using hε1.2
  have hδu2 : ‖δu₂‖ < 1 / 10 ^ 5 := by simpa [δu₂, sub_eq_add_neg] using hεm1.1
  have hδw2 : ‖δw₂‖ < 3 / 10 ^ 9 := by simpa [δw₂, sub_eq_add_neg] using hεm1.2
  refine ProfileAccuracy.of_envelopes ?_ ?_
  · -- Finite cells
    intro m Y hrow y hy t ht hv
    refine ⟨compWaveJetPoly1 e m (y * t), compWaveJetPoly2 e m (y * t),
            jetQuot (compWaveSum1 e) m (m + y * t), jetQuot (compWaveSum2 e) m (m + y * t),
            cellPolynomials_holds hα hrow hy t, ?_, ?_,
            trem_bound_one e hrow hy ht hv, trem_bound_two e hrow hy ht hv⟩
    · -- Side 1 perturbation bound
      let step : Fin 5 := ⟨SignCertificate.cellStep m Y, by unfold SignCertificate.cellStep; split_ifs <;> omega⟩
      have hseg (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) := cell_segment_ge_anchor hrow hy ht hτ
      have hm_pos : (0 : ℝ) < (m : ℝ) := (hseg 0 ⟨le_rfl, zero_le_one⟩).1
      have hmy_nn : 0 ≤ (m : ℝ) + y * t := (hseg 0 ⟨le_rfl, zero_le_one⟩).2.1
      let g := profileNoP 0 δu₁ δw₁ 0 δu₂ δw₂ 0
      have hdiff_eq : ∀ s, 0 ≤ s → J1 p s - compWaveSum1 e s = g s := fun s hs =>
        J1_sub_compWaveSum1_eq hα v w hs
      have hJq_eq : jetQuot (J1 p) m (m + y * t) - jetQuot (compWaveSum1 e) m (m + y * t) =
          jetQuot g m (m + y * t) := by
        have hderiv_eq : deriv (J1 p) m - deriv (compWaveSum1 e) m = deriv g m := by
          have heq : (fun s => J1 p s - compWaveSum1 e s) =ᶠ[𝓝 (m : ℝ)] g := by
            filter_upwards [Ioi_mem_nhds hm_pos] with s hs; exact hdiff_eq s hs.le
          have hdg : HasDerivAt g (profileNoPDeriv 1 0 δu₁ δw₁ 0 δu₂ δw₂ 0 m) m := by
            have h := profileNoPDeriv_hasDerivAt 0 0 δu₁ δw₁ 0 δu₂ δw₂ 0 m
            simpa only [show profileNoPDeriv 0 0 δu₁ δw₁ 0 δu₂ δw₂ 0 = g from
              funext (profileNoPDeriv_zero _ _ _ _ _ _ _), zero_add] using h
          have hdc : DifferentiableAt ℝ (compWaveSum1 e) m := by
            unfold compWaveSum1 waveReal; fun_prop
          have hdj : DifferentiableAt ℝ (J1 p) m := (J1_smoothAt p hm_pos).differentiableAt (by decide)
          rw [← deriv_fun_sub hdj hdc, heq.deriv_eq]
        unfold jetQuot
        rw [← sub_div, ← hderiv_eq, ← hdiff_eq (m + y * t) hmy_nn, ← hdiff_eq m hm_pos.le]
        congr 1; ring
      rw [hJq_eq]
      have hdel := jetQuot_eq_deletedJet
        (f := g) (g := profileNoPDeriv 1 0 δu₁ δw₁ 0 δu₂ δw₂ 0)
        (k := profileNoPDeriv 2 0 δu₁ δw₁ 0 δu₂ δw₂ 0) (m := (m : ℝ))
        (fun x => by
          have h := profileNoPDeriv_hasDerivAt 0 0 δu₁ δw₁ 0 δu₂ δw₂ 0 x
          simpa only [show profileNoPDeriv 0 0 δu₁ δw₁ 0 δu₂ δw₂ 0 = g from
            funext (profileNoPDeriv_zero _ _ _ _ _ _ _), zero_add] using h)
        (fun x => profileNoPDeriv_hasDerivAt 1 0 δu₁ δw₁ 0 δu₂ δw₂ 0 x)
        (profileNoPDeriv_continuous 2 0 δu₁ δw₁ 0 δu₂ δw₂ 0) hv
      rw [hdel]
      refine abs_deletedJet_le (profileNoPDeriv_continuous 2 0 δu₁ δw₁ 0 δu₂ δw₂ 0) fun τ hτ => ?_
      have hbd := abs_profileNoPDeriv_two_le step (hseg τ hτ).2.2 0 δu₁ δw₁ 0 δu₂ δw₂ 0
        (Mf := 1 / 10 ^ 5) (Mt := 3 / 10 ^ 9) (Mc := 0)
        (by simpa using hδu1.le) (by simpa using hδu2.le) hδw1.le hδw2.le (by norm_num)
      refine hbd.trans_eq ?_
      unfold SignCertificate.nodeBudget; dsimp only [step]; ring
    · -- Side 2 perturbation bound
      let step : Fin 5 := ⟨SignCertificate.cellStep m Y, by unfold SignCertificate.cellStep; split_ifs <;> omega⟩
      have hseg (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) := cell_segment_ge_anchor hrow hy ht hτ
      have hm_pos : (0 : ℝ) < (m : ℝ) := (hseg 0 ⟨le_rfl, zero_le_one⟩).1
      have hmy_nn : 0 ≤ (m : ℝ) + y * t := (hseg 0 ⟨le_rfl, zero_le_one⟩).2.1
      let g := profileNoP 0 δu₂ δw₂ 0 δu₁ δw₁ 0
      have hdiff_eq : ∀ s, 0 ≤ s → J2 p s - compWaveSum2 e s = g s := fun s hs =>
        J2_sub_compWaveSum2_eq hα v w hs
      have hJq_eq : jetQuot (J2 p) m (m + y * t) - jetQuot (compWaveSum2 e) m (m + y * t) =
          jetQuot g m (m + y * t) := by
        have hderiv_eq : deriv (J2 p) m - deriv (compWaveSum2 e) m = deriv g m := by
          have heq : (fun s => J2 p s - compWaveSum2 e s) =ᶠ[𝓝 (m : ℝ)] g := by
            filter_upwards [Ioi_mem_nhds hm_pos] with s hs; exact hdiff_eq s hs.le
          have hdc : DifferentiableAt ℝ (compWaveSum2 e) m := by
            unfold compWaveSum2 waveReal; fun_prop
          have hdj : DifferentiableAt ℝ (J2 p) m := (J2_smoothAt p hm_pos).differentiableAt (by decide)
          rw [← deriv_fun_sub hdj hdc, heq.deriv_eq]
        unfold jetQuot
        rw [← sub_div, ← hderiv_eq, ← hdiff_eq (m + y * t) hmy_nn, ← hdiff_eq m hm_pos.le]
        congr 1; ring
      rw [hJq_eq]
      have hdel := jetQuot_eq_deletedJet
        (f := g) (g := profileNoPDeriv 1 0 δu₂ δw₂ 0 δu₁ δw₁ 0)
        (k := profileNoPDeriv 2 0 δu₂ δw₂ 0 δu₁ δw₁ 0) (m := (m : ℝ))
        (fun x => by
          have h := profileNoPDeriv_hasDerivAt 0 0 δu₂ δw₂ 0 δu₁ δw₁ 0 x
          simpa only [show profileNoPDeriv 0 0 δu₂ δw₂ 0 δu₁ δw₁ 0 = g from
            funext (profileNoPDeriv_zero _ _ _ _ _ _ _), zero_add] using h)
        (fun x => profileNoPDeriv_hasDerivAt 1 0 δu₂ δw₂ 0 δu₁ δw₁ 0 x)
        (profileNoPDeriv_continuous 2 0 δu₂ δw₂ 0 δu₁ δw₁ 0) hv
      rw [hdel]
      refine abs_deletedJet_le (profileNoPDeriv_continuous 2 0 δu₂ δw₂ 0 δu₁ δw₁ 0) fun τ hτ => ?_
      have hbd := abs_profileNoPDeriv_two_le step (hseg τ hτ).2.2 0 δu₂ δw₂ 0 δu₁ δw₁ 0
        (Mf := 1 / 10 ^ 5) (Mt := 3 / 10 ^ 9) (Mc := 0)
        (by simpa using hδu2.le) (by simpa using hδu1.le) hδw2.le hδw1.le (by norm_num)
      refine hbd.trans_eq ?_
      unfold SignCertificate.nodeBudget; dsimp only [step]; ring
  · -- Exterior regions i ∈ {3, 4}
    intro i hi s hs t ht
    have hi5 : i < 5 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; omega
    let iFin : Fin 5 := ⟨i, hi5⟩
    have hs_eq : curvAnchor iFin = s := by
      have hi34 : i = 3 ∨ i = 4 := by simpa using hi
      rcases hi34 with rfl | rfl
      · have hlo : (14.5 : ℝ) ≤ s := by
          have := hs.1; norm_num [SignCertificate.threshold, sPts, Enclosure.ofRat, scale] at this; linarith
        have hhi : s ≤ 14.5 := by
          have := hs.2; norm_num [SignCertificate.threshold, sPts, Enclosure.ofRat, scale] at this; linarith
        simp [curvAnchor, iFin]; linarith
      · have hlo : (23 : ℝ) ≤ s := by
          have := hs.1; norm_num [SignCertificate.threshold, sPts, Enclosure.ofInt, scale] at this; linarith
        have hhi : s ≤ 23 := by
          have := hs.2; norm_num [SignCertificate.threshold, sPts, Enclosure.ofInt, scale] at this; linarith
        simp [curvAnchor, iFin]; linarith
    have ht_ge : curvAnchor iFin ≤ t := hs_eq.symm ▸ ht
    have ht_pos : 0 < t := by
      have : 0 < curvAnchor iFin := by
        have hi34 : i = 3 ∨ i = 4 := by simpa using hi
        rcases hi34 with rfl | rfl <;> norm_num [curvAnchor, iFin]
      linarith
    set u₁ : FiniteJets := compA1 hα + δu₁
    set u₂ : FiniteJets := compA2 hα + δu₂
    have hu1_bd : |(minorantC0 : ℝ)| + ‖u₁‖ ≤ 3.01 := by
      have h1 := norm_compA1_add_c0_lt hα
      have h2 := norm_add_le (compA1 hα) δu₁
      linarith
    have hu2_bd : |(minorantC0 : ℝ)| + ‖u₂‖ ≤ 3.01 := by
      have h1 := norm_compA2_add_c0_lt hα
      have h2 := norm_add_le (compA2 hα) δu₂
      linarith
    have hC1_bd : |(minorantC1 : ℝ)| ≤ 0.006 := by unfold minorantC1; norm_num
    have hC2_bd : |(minorantC2 : ℝ)| ≤ 0.006 := by unfold minorantC2; norm_num
    constructor
    · -- lowerDefect p z
      have heq : lowerDefect p (minorantZ α hα) =ᶠ[𝓝 t]
          (fun r => minorantGz (minorantZ α hα) r -
            profileNoP (minorantC0 : ℝ) u₁ δw₁ (minorantC0 : ℝ) u₂ δw₂ (minorantC2 : ℝ) r) := by
        filter_upwards [Ioi_mem_nhds ht_pos] with r hr
        unfold lowerDefect
        change minorantGz (minorantZ α hα) r - J1 (jetsToNodes u₁ δw₁, jetsToNodes u₂ δw₂) r -
          (3 / 500 : ℝ) * minorantP r = _
        rw [J1_eq_minorantP_add_profileNoP u₁ u₂ δw₁ δw₂ hr.le]
        have hC1 : (minorantC1 : ℝ) = -(3 / 500 : ℝ) := by unfold minorantC1; norm_num
        rw [hC1]; ring
      rw [heq.iteratedDeriv_eq 2]
      have hz0 : 0 < minorantZ α hα := minorantZ_pos hα
      have hG2 : iteratedDeriv 2 (minorantGz (minorantZ α hα)) t =
          (minorantQN 1 / minorantZ α hα) * Real.exp ((1 - t) / minorantZ α hα) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hd1 : deriv (minorantGz (minorantZ α hα)) =
            fun r => -(minorantQN 1) * Real.exp ((1 - r) / minorantZ α hα) :=
          funext fun r => (minorantGz_hasDerivAt hz0.ne' r).deriv
        rw [hd1]
        have hd2 : HasDerivAt (fun r => -(minorantQN 1) * Real.exp ((1 - r) / minorantZ α hα))
            ((minorantQN 1 / minorantZ α hα) * Real.exp ((1 - t) / minorantZ α hα)) t := by
          have hlin : HasDerivAt (fun r : ℝ => (1 - r) / minorantZ α hα) (-1 / minorantZ α hα) t := by
            simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const (minorantZ α hα)
          exact (hlin.exp.const_mul (-(minorantQN 1))).congr_deriv (by field_simp [hz0.ne'])
        exact hd2.deriv
      have hG2_nn : 0 ≤ iteratedDeriv 2 (minorantGz (minorantZ α hα)) t := by
        rw [hG2]; positivity [minorantQN_one_pos]
      have hsub2 : iteratedDeriv 2 (fun r => minorantGz (minorantZ α hα) r -
          profileNoP (minorantC0 : ℝ) u₁ δw₁ (minorantC0 : ℝ) u₂ δw₂ (minorantC2 : ℝ) r) t =
          iteratedDeriv 2 (minorantGz (minorantZ α hα)) t -
          profileNoPDeriv 2 (minorantC0 : ℝ) u₁ δw₁ (minorantC0 : ℝ) u₂ δw₂ (minorantC2 : ℝ) t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hP_d (r : ℝ) : HasDerivAt (profileNoP (minorantC0 : ℝ) u₁ δw₁ (minorantC0 : ℝ) u₂ δw₂ (minorantC2 : ℝ))
            (profileNoPDeriv 1 (minorantC0 : ℝ) u₁ δw₁ (minorantC0 : ℝ) u₂ δw₂ (minorantC2 : ℝ) r) r := by
          have h := profileNoPDeriv_hasDerivAt 0 (minorantC0 : ℝ) u₁ δw₁ (minorantC0 : ℝ) u₂ δw₂ (minorantC2 : ℝ) r
          simpa only [show profileNoPDeriv 0 (minorantC0 : ℝ) u₁ δw₁ (minorantC0 : ℝ) u₂ δw₂ (minorantC2 : ℝ) =
            profileNoP (minorantC0 : ℝ) u₁ δw₁ (minorantC0 : ℝ) u₂ δw₂ (minorantC2 : ℝ) from
            funext (profileNoPDeriv_zero _ _ _ _ _ _ _), zero_add] using h
        have hd1 : deriv (fun r => minorantGz (minorantZ α hα) r -
            profileNoP (minorantC0 : ℝ) u₁ δw₁ (minorantC0 : ℝ) u₂ δw₂ (minorantC2 : ℝ) r) =
            fun r => -(minorantQN 1) * Real.exp ((1 - r) / minorantZ α hα) -
              profileNoPDeriv 1 (minorantC0 : ℝ) u₁ δw₁ (minorantC0 : ℝ) u₂ δw₂ (minorantC2 : ℝ) r :=
          funext fun r => ((minorantGz_hasDerivAt hz0.ne' r).sub (hP_d r)).deriv
        rw [hd1, hG2]
        have hdG2 : HasDerivAt (fun r => -(minorantQN 1) * Real.exp ((1 - r) / minorantZ α hα))
            ((minorantQN 1 / minorantZ α hα) * Real.exp ((1 - t) / minorantZ α hα)) t := by
          have hlin : HasDerivAt (fun r : ℝ => (1 - r) / minorantZ α hα) (-1 / minorantZ α hα) t := by
            simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const (minorantZ α hα)
          exact (hlin.exp.const_mul (-(minorantQN 1))).congr_deriv (by field_simp [hz0.ne'])
        exact (hdG2.sub (profileNoPDeriv_hasDerivAt 1 (minorantC0 : ℝ) u₁ δw₁ (minorantC0 : ℝ) u₂ δw₂ (minorantC2 : ℝ) t)).deriv
      rw [hsub2]
      have hbd := abs_profileNoPDeriv_two_le iFin ht_ge (minorantC0 : ℝ) u₁ δw₁ (minorantC0 : ℝ) u₂ δw₂ (minorantC2 : ℝ)
        hu1_bd hu2_bd hδw1.le hδw2.le hC2_bd
      have hle := (abs_le.mp hbd).2
      unfold SignCertificate.exteriorBudget
      dsimp only [iFin] at hle
      linarith
    · -- upperDefect p
      have heq : upperDefect p =ᶠ[𝓝 t]
          profileNoP (minorantC0 : ℝ) u₂ δw₂ (minorantC0 : ℝ) u₁ δw₁ (minorantC1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht_pos] with r hr
        unfold upperDefect
        change J2 (jetsToNodes u₁ δw₁, jetsToNodes u₂ δw₂) r - (3 / 500 : ℝ) * minorantP r = _
        rw [J2_eq_minorantP_add_profileNoP u₁ u₂ δw₁ δw₂ hr.le]
        have hC2 : (minorantC2 : ℝ) = (3 / 500 : ℝ) := by unfold minorantC2; norm_num
        rw [hC2]; ring
      rw [heq.iteratedDeriv_eq 2, profileNoP_iteratedDeriv_two]
      have hbd := abs_profileNoPDeriv_two_le iFin ht_ge (minorantC0 : ℝ) u₂ δw₂ (minorantC0 : ℝ) u₁ δw₁ (minorantC1 : ℝ)
        hu2_bd hu1_bd hδw2.le hδw1.le hC1_bd
      have hge := (abs_le.mp hbd).1
      unfold SignCertificate.exteriorBudget
      dsimp only [iFin] at hge
      linarith

end Hyperu.Minorant
