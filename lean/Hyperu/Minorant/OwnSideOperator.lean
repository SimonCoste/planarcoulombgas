module

public import Hyperu.Minorant.OwnSideMap
public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section

/-!
# Own-side replication operator on the jet spaces.

Each finite node `n` has a first-period copy `n + 36` in the tail. Summing
scaled `lp.single` maps over those copies yields an operator of norm at most
`ownSideGain`.
-/

open scoped lp ENNReal

namespace Hyperu.Minorant

private lemma node_le_21 (n : minorantNodes) : n.val ≤ 21 := by
  have hmax : ∀ k ∈ minorantNodes, k ≤ 21 := by decide
  exact hmax n.val n.property

private lemma node_lt_period (n : minorantNodes) : n.val < 36 :=
  Nat.lt_of_le_of_lt (node_le_21 n) (by decide)

lemma node_add_period_mem_tail (n : minorantNodes) :
    n.val + 36 ∈ minorantTail := by
  refine And.intro ?_ ?_
  · refine And.intro (Nat.succ_pos _) ?_
    have hmod : (n.val + 36) % 36 = n.val := by
      rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (node_lt_period n)]
    rw [hmod]
    exact minorantNodes_subset n.property
  · intro hfin
    have : n.val + 36 ≤ 21 := node_le_21 ⟨n.val + 36, hfin⟩
    omega

lemma ownSideGain_nonneg : 0 ≤ ownSideGain := by
  rw [ownSideGain_eq_factor]
  have hden : 0 < Real.exp (36 * Real.pi / 5) - 1 := by
    have : (1 : ℝ) < Real.exp (36 * Real.pi / 5) := by
      have hone : Real.exp 0 < Real.exp (36 * Real.pi / 5) :=
        (Real.exp_lt_exp).mpr (by nlinarith [Real.pi_gt_three])
      simpa using hone
    linarith
  positivity

/-- Index of the first-period copy of a finite jet slot. -/
noncomputable def ownSideTarget (n : minorantNodes) (b : Bool) : minorantTail × Bool :=
  (⟨n.val + 36, node_add_period_mem_tail n⟩, b)

abbrev TailE := fun _ : minorantTail × Bool ↦ ℝ

/-- Underlying linear map sending each finite slot to its first-period copy. -/
noncomputable def ownSideLinear : FiniteJets →ₗ[ℝ] TailJets where
  toFun u :=
    ∑ p : minorantNodes × Bool,
      lp.single (E := TailE) (1 : ℝ≥0∞) (ownSideTarget p.1 p.2) (ownSideGain * u p)
  map_add' u v := by
    have h : ∀ p, (u + v) p = u p + v p := fun p => by
      change (⇑(u + v)) p = ⇑u p + ⇑v p
      rw [lp.coeFn_add]; rfl
    simp_rw [h, mul_add, lp.single_add, Finset.sum_add_distrib]
  map_smul' c u := by
    have h : ∀ p, (c • u) p = c * u p := fun p => by
      change (⇑(c • u)) p = c * ⇑u p
      rw [lp.coeFn_smul]; rfl
    simp_rw [h, mul_left_comm ownSideGain c, ← smul_eq_mul (a := c), lp.single_smul,
      Finset.smul_sum]
    rfl

private theorem finiteJets_norm_eq_sum (u : FiniteJets) :
    ‖u‖ = ∑ p : minorantNodes × Bool, ‖u p‖ := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp]
  simp [tsum_fintype, Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one]

theorem ownSideLinear_norm_le (u : FiniteJets) :
    ‖ownSideLinear u‖ ≤ ownSideGain * ‖u‖ := by
  have hp : (0 : ℝ≥0∞) < 1 := by norm_num
  have htri :
      ‖∑ p : minorantNodes × Bool,
          lp.single (E := TailE) (1 : ℝ≥0∞) (ownSideTarget p.1 p.2) (ownSideGain * u p)‖ ≤
        ∑ p : minorantNodes × Bool,
          ‖lp.single (E := TailE) (1 : ℝ≥0∞) (ownSideTarget p.1 p.2) (ownSideGain * u p)‖ :=
    norm_sum_le _ _
  refine htri.trans ?_
  simp_rw [lp.norm_single hp, norm_mul, Real.norm_of_nonneg ownSideGain_nonneg]
  rw [← Finset.mul_sum, finiteJets_norm_eq_sum]

/-- The first-period own-side operator. -/
noncomputable def ownSideOperator : FiniteJets →L[ℝ] TailJets :=
  ownSideLinear.mkContinuous ownSideGain fun u => ownSideLinear_norm_le u

theorem ownSideOperator_apply (u : FiniteJets) :
    ownSideOperator u =
      ∑ p : minorantNodes × Bool,
        lp.single (E := TailE) (1 : ℝ≥0∞) (ownSideTarget p.1 p.2) (ownSideGain * u p) :=
  rfl

theorem ownSideOperator_norm_le : ‖ownSideOperator‖ ≤ ownSideGain :=
  LinearMap.mkContinuous_norm_le _ ownSideGain_nonneg _

/-- Own-side operator meets the analytic gain bound. -/
theorem ownSideOperator_admissible :
    ‖ownSideOperator‖ ≤ (1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1) :=
  ownSide_admissible_for_C ownSideOperator_norm_le

private lemma psiFW_hi_nonneg : 0 ≤ (psiFW.hi : ℝ) :=
  by exact_mod_cast (jetEnvSum_hi_nonneg fNodes hSmall hLarge wCols false)

private lemma psiTW_hi_nonneg : 0 ≤ (psiTW.hi : ℝ) :=
  by exact_mod_cast (jetEnvSum_hi_nonneg t0Nodes hSmall hSmall wCols true)

lemma zero_le_psiFW_scale :
    ‖(0 : TailJets →L[ℝ] FiniteJets)‖ ≤ (psiFW.hi : ℝ) / scale := by
  simpa [norm_zero] using div_nonneg psiFW_hi_nonneg (by exact_mod_cast scale_pos.le)

lemma zero_le_psiTW_scale :
    ‖(0 : TailJets →L[ℝ] TailJets)‖ ≤ (psiTW.hi : ℝ) / scale := by
  simpa [norm_zero] using div_nonneg psiTW_hi_nonneg (by exact_mod_cast scale_pos.le)

/-- Package the own-side operator as the `C` block with zero `B`/`D`. -/
noncomputable def ownSidePsiCoupling (plus : Bool) : SignedTailCoupling plus :=
  SignedTailCoupling.of_ownSide_and_psi plus 0 ownSideOperator 0
    zero_le_psiFW_scale ownSideOperator_norm_le zero_le_psiTW_scale

theorem ownSidePsiCoupling_bounds (plus : Bool) :
    (jetBlocksOfCoupling plus (ownSidePsiCoupling plus)).Bounds plus :=
  jetBlocks_of_ownSide_psi plus 0 ownSideOperator 0
    zero_le_psiFW_scale ownSideOperator_norm_le zero_le_psiTW_scale

end Hyperu.Minorant
