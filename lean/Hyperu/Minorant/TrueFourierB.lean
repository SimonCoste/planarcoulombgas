module

public import Hyperu.Minorant.FourierOperators
public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section

/-!
# Continuous Fourier opposite-side map from entry bounds.

Assembles the kernel `fourierBEntry` into finite-jet columns. The operator-norm
comparison against `psiFW/scale` and the continuous extension are the remaining
steps before replacing the majorant `fourierOppositeB`.
-/

open scoped lp ENNReal

namespace Hyperu.Minorant

abbrev FiniteE := fun _ : minorantNodes × Bool ↦ ℝ

/-- Finite-jet response of a unit cosine mass at one tail node. -/
noncomputable def fourierBColumnCsc (src : ℕ) : FiniteJets :=
  ∑ dst : minorantNodes × Bool,
    (columnCscJetRe src dst) • lp.single (E := FiniteE) (1 : ℝ≥0∞) dst (1 : ℝ)

/-- Finite-jet response of a unit cotangent mass at one tail node. -/
noncomputable def fourierBColumnCot (src : ℕ) : FiniteJets :=
  ∑ dst : minorantNodes × Bool,
    (columnCotJetRe src dst) • lp.single (E := FiniteE) (1 : ℝ≥0∞) dst (1 : ℝ)

/-- Finite-jet response of a unit mass at a general tail slot. -/
noncomputable def fourierBColumn (src : minorantTail × Bool) : FiniteJets :=
  if src.2 then fourierBColumnCot src.1.val else fourierBColumnCsc src.1.val

private lemma single_norm (dst : minorantNodes × Bool) :
    ‖lp.single (E := FiniteE) (1 : ℝ≥0∞) dst (1 : ℝ)‖ = 1 := by
  have hp : (0 : ℝ≥0∞) < 1 := by norm_num
  simp [lp.norm_single hp]

private lemma column_sum_apply (c : minorantNodes × Bool → ℝ) (dst : minorantNodes × Bool) :
    (∑ y : minorantNodes × Bool,
        c y • lp.single (E := FiniteE) (1 : ℝ≥0∞) y (1 : ℝ)) dst =
      c dst := by
  have hsum := lp.coeFn_sum
    (fun y : minorantNodes × Bool =>
      c y • lp.single (E := FiniteE) (1 : ℝ≥0∞) y (1 : ℝ))
    Finset.univ
  have happ : (∑ y : minorantNodes × Bool,
        c y • lp.single (E := FiniteE) (1 : ℝ≥0∞) y (1 : ℝ)) dst =
      ∑ y : minorantNodes × Bool,
        (c y • lp.single (E := FiniteE) (1 : ℝ≥0∞) y (1 : ℝ)) dst := by
    simpa using congrArg (fun f : _ → ℝ => f dst) hsum
  rw [happ]
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul, Pi.single_apply]
  have hterm : ∀ y, c y * (if dst = y then (1 : ℝ) else 0) =
      if y = dst then c y else 0 := by
    intro y
    by_cases hy : y = dst
    · subst hy; simp
    · have hy' : dst ≠ y := Ne.symm hy
      simp [hy, hy']
  simp_rw [hterm]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

theorem fourierBColumn_apply (src : minorantTail × Bool) (dst : minorantNodes × Bool) :
    fourierBColumn src dst = fourierBEntry src dst := by
  unfold fourierBColumn fourierBEntry fourierBColumnCsc fourierBColumnCot
  split_ifs <;> exact column_sum_apply _ _

/-- Uniform gain: node-level cosine pair masses (value+slope, no Bool doubling). -/
noncomputable def uniformBGain : ℝ :=
  ∑ n : minorantNodes, cscJetNodeBound n

/-- Uniform gain for cotangent columns (node-level pair masses). -/
noncomputable def uniformBGainCot : ℝ :=
  ∑ n : minorantNodes, cotJetNodeBound n

/-- Columnwise gain dominating both cosine and cotangent responses. -/
noncomputable def uniformBGainMax : ℝ :=
  max uniformBGain uniformBGainCot

theorem uniformBGain_nonneg : 0 ≤ uniformBGain := by
  unfold uniformBGain cscJetNodeBound
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (variationC_nonneg _) (by unfold nodeEndpointWeight; positivity)

theorem uniformBGainCot_nonneg : 0 ≤ uniformBGainCot := by
  unfold uniformBGainCot cotJetNodeBound
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (variationD_nonneg _) (by unfold nodeEndpointWeight; positivity)

theorem uniformBGainMax_nonneg : 0 ≤ uniformBGainMax :=
  le_trans uniformBGain_nonneg (le_max_left _ _)

theorem fourierBColumnCsc_norm_le (src : ℕ) :
    ‖fourierBColumnCsc src‖ ≤
      ∑ dst : minorantNodes × Bool, |columnCscJetRe src dst| := by
  unfold fourierBColumnCsc
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun dst _ => ?_
  rw [norm_smul, single_norm, mul_one, Real.norm_eq_abs]

theorem fourierBColumnCot_norm_le (src : ℕ) :
    ‖fourierBColumnCot src‖ ≤
      ∑ dst : minorantNodes × Bool, |columnCotJetRe src dst| := by
  unfold fourierBColumnCot
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun dst _ => ?_
  rw [norm_smul, single_norm, mul_one, Real.norm_eq_abs]

private lemma sum_pair_eq (f : minorantNodes × Bool → ℝ) :
    (∑ dst : minorantNodes × Bool, |f dst|) =
      ∑ n : minorantNodes, (|f (n, false)| + |f (n, true)|) := by
  classical
  -- ∑_{(n,b)} = ∑_n ∑_b
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp [Fintype.sum_bool, add_comm]

theorem fourierBColumnCsc_norm_le_gain (src : ℕ) :
    ‖fourierBColumnCsc src‖ ≤ uniformBGain := by
  refine (fourierBColumnCsc_norm_le src).trans ?_
  rw [sum_pair_eq]
  unfold uniformBGain
  refine Finset.sum_le_sum fun n _ => ?_
  refine (columnCscJetRe_pair_abs_le src n (nodeQ_ne_zero_finite n)).trans ?_
  unfold cscJetNodeBound
  refine Finset.sum_le_sum fun j hj => ?_
  have hj16 : j < 16 := by simpa [Finset.mem_range] using hj
  have hvar : ‖columnCsc (j : ℤ) src‖ ≤ variationC (j : ℤ) :=
    columnCsc_norm_le_variation (by
      refine Finset.mem_Icc.mpr ⟨by exact_mod_cast (Nat.zero_le j),
        by exact_mod_cast (Nat.le_pred_of_lt hj16)⟩) _
  exact mul_le_mul_of_nonneg_right hvar (by unfold nodeEndpointWeight; positivity)

theorem fourierBColumnCot_norm_le_gain (src : ℕ) :
    ‖fourierBColumnCot src‖ ≤ uniformBGainCot := by
  refine (fourierBColumnCot_norm_le src).trans ?_
  rw [sum_pair_eq]
  unfold uniformBGainCot
  refine Finset.sum_le_sum fun n _ => ?_
  refine (columnCotJetRe_pair_abs_le src n (nodeQ_ne_zero_finite n)).trans ?_
  unfold cotJetNodeBound
  refine Finset.sum_le_sum fun j hj => ?_
  have hj16 : j < 16 := by simpa [Finset.mem_range] using hj
  have hvar : ‖columnCot (j : ℤ) src‖ ≤ variationD (j : ℤ) :=
    columnCot_norm_le_variation (by
      refine Finset.mem_Icc.mpr ⟨by exact_mod_cast (Nat.zero_le j),
        by exact_mod_cast (Nat.le_pred_of_lt hj16)⟩) _
  exact mul_le_mul_of_nonneg_right hvar (by unfold nodeEndpointWeight; positivity)

theorem fourierBColumn_norm_le_gain (src : minorantTail × Bool) :
    ‖fourierBColumn src‖ ≤ uniformBGainMax := by
  unfold fourierBColumn
  split_ifs
  · exact (fourierBColumnCot_norm_le_gain _).trans (le_max_right _ _)
  · exact (fourierBColumnCsc_norm_le_gain _).trans (le_max_left _ _)

/-- Absolute entry bound, cosine or cotangent by the source slope bit. -/
theorem fourierBEntry_abs_le (src : minorantTail × Bool) (dst : minorantNodes × Bool) :
    |fourierBEntry src dst| ≤ max (cscJetEntryBound dst) (cotJetEntryBound dst) := by
  unfold fourierBEntry
  split_ifs
  · exact (columnCotJetRe_abs_le_variation src.1.val dst (nodeQ_ne_zero_finite dst.1)).trans
      (le_max_right _ _)
  · exact (columnCscJetRe_abs_le_variation src.1.val dst (nodeQ_ne_zero_finite dst.1)).trans
      (le_max_left _ _)

/-- Column mass of a Fourier B-column sits under the uniform gain. -/
theorem fourierBColumnMass_le_gain (src : minorantTail × Bool) :
    fourierBColumnMass src ≤ uniformBGainMax := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by norm_num
  have hmass : fourierBColumnMass src =
      ∑ dst : minorantNodes × Bool, |fourierBColumn src dst| := by
    unfold fourierBColumnMass
    refine Finset.sum_congr rfl fun dst _ => by rw [fourierBColumn_apply]
  have hℓ1 : ‖fourierBColumn src‖ =
      ∑ dst : minorantNodes × Bool, |fourierBColumn src dst| := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one, tsum_fintype] using
      (lp.norm_eq_tsum_rpow (E := FiniteE) (p := (1 : ℝ≥0∞)) hp
        (fourierBColumn src))
  rw [hmass, ← hℓ1]
  exact fourierBColumn_norm_le_gain src

end Hyperu.Minorant
