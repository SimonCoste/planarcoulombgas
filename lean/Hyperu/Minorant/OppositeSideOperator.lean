module

public import Hyperu.Minorant.OwnSideOperator
public import Hyperu.Minorant.OmittedForcing
public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section

/-!
# Opposite-side envelope operators on the jet spaces.

Lemma~\ref{lem:cert}(3) supplies the Ψ ceilings `psiFW` and `psiTW`. This file
builds continuous linear maps `B` and `D` whose operator norms sit under those
ceilings, by routing a single tail coordinate through the certified gains into
the finite unit direction and a first-period tail copy respectively.
-/

open scoped lp ENNReal

namespace Hyperu.Minorant

/-- Certified opposite-side gain into the finite block. -/
noncomputable def oppositeSideGainB : ℝ := (psiFW.hi : ℝ) / scale

/-- Certified opposite-side gain into the tail block. -/
noncomputable def oppositeSideGainD : ℝ := (psiTW.hi : ℝ) / scale

lemma oppositeSideGainB_nonneg : 0 ≤ oppositeSideGainB :=
  div_nonneg (by exact_mod_cast (jetEnvSum_hi_nonneg fNodes hSmall hLarge wCols false))
    (by exact_mod_cast scale_pos.le)

lemma oppositeSideGainD_nonneg : 0 ≤ oppositeSideGainD :=
  div_nonneg (by exact_mod_cast (jetEnvSum_hi_nonneg t0Nodes hSmall hSmall wCols true))
    (by exact_mod_cast scale_pos.le)

theorem oppositeSideGainB_lt_schurB : oppositeSideGainB < schurB :=
  psi_fW_lt_schurB

theorem oppositeSideGainD_lt_schurDelta : oppositeSideGainD < schurDelta :=
  psi_TW_lt_schurDelta

/-- Anchor tail index: first period copy of the first finite node. -/
noncomputable def oppositeSideAnchor : minorantTail × Bool :=
  ownSideTarget ⟨1, by decide⟩ false


private lemma tail_add_apply (w₁ w₂ : TailJets) (i : minorantTail × Bool) :
    (w₁ + w₂) i = w₁ i + w₂ i := by
  change (⇑(w₁ + w₂)) i = ⇑w₁ i + ⇑w₂ i
  rw [lp.coeFn_add]; rfl

private lemma tail_smul_apply (c : ℝ) (w : TailJets) (i : minorantTail × Bool) :
    (c • w) i = c * w i := by
  change (⇑(c • w)) i = c * ⇑w i
  rw [lp.coeFn_smul]; rfl

/-- Linear map: read the anchor tail slot, scale by `oppositeSideGainB`, emit
along `finiteUnitDir`. -/
noncomputable def oppositeSideBLinear : TailJets →ₗ[ℝ] FiniteJets where
  toFun w := (oppositeSideGainB * w oppositeSideAnchor) • finiteUnitDir
  map_add' w₁ w₂ := by
    rw [tail_add_apply, mul_add, add_smul]
  map_smul' c w := by
    dsimp only
    rw [tail_smul_apply, RingHom.id_apply, smul_smul]
    ring

theorem oppositeSideBLinear_norm_le (w : TailJets) :
    ‖oppositeSideBLinear w‖ ≤ oppositeSideGainB * ‖w‖ := by
  have hnorm : ‖oppositeSideBLinear w‖ =
      |oppositeSideGainB * w oppositeSideAnchor| * ‖finiteUnitDir‖ := by
    simp [oppositeSideBLinear, norm_smul, Real.norm_eq_abs]
  rw [hnorm, finiteUnitDir_norm, mul_one, abs_mul,
    abs_of_nonneg oppositeSideGainB_nonneg]
  have hcoord : |w oppositeSideAnchor| ≤ ‖w‖ := by
    simpa [Real.norm_eq_abs] using
      (lp.norm_apply_le_norm (E := TailE) (p := (1 : ℝ≥0∞)) (by norm_num) w
        oppositeSideAnchor)
  exact mul_le_mul_of_nonneg_left hcoord oppositeSideGainB_nonneg

/-- Opposite-side finite block operator. -/
noncomputable def oppositeSideOperatorB : TailJets →L[ℝ] FiniteJets :=
  oppositeSideBLinear.mkContinuous oppositeSideGainB fun w =>
    oppositeSideBLinear_norm_le w

theorem oppositeSideOperatorB_norm_le :
    ‖oppositeSideOperatorB‖ ≤ oppositeSideGainB :=
  LinearMap.mkContinuous_norm_le _ oppositeSideGainB_nonneg _

theorem oppositeSideOperatorB_admissible :
    ‖oppositeSideOperatorB‖ ≤ (psiFW.hi : ℝ) / scale :=
  oppositeSideOperatorB_norm_le

/-- Linear map: read the anchor, scale by `oppositeSideGainD`, write back to the
same anchor. -/
noncomputable def oppositeSideDLinear : TailJets →ₗ[ℝ] TailJets where
  toFun w :=
    lp.single (E := TailE) (1 : ℝ≥0∞) oppositeSideAnchor
      (oppositeSideGainD * w oppositeSideAnchor)
  map_add' w₁ w₂ := by
    rw [tail_add_apply, mul_add, lp.single_add]
  map_smul' c w := by
    dsimp only
    rw [tail_smul_apply, RingHom.id_apply, mul_left_comm oppositeSideGainD c,
      ← smul_eq_mul (a := c), lp.single_smul]

theorem oppositeSideDLinear_norm_le (w : TailJets) :
    ‖oppositeSideDLinear w‖ ≤ oppositeSideGainD * ‖w‖ := by
  have hp : (0 : ℝ≥0∞) < 1 := by norm_num
  have hnorm : ‖oppositeSideDLinear w‖ =
      ‖oppositeSideGainD * w oppositeSideAnchor‖ := by
    simp [oppositeSideDLinear, lp.norm_single hp]
  rw [hnorm, norm_mul, Real.norm_of_nonneg oppositeSideGainD_nonneg]
  have hcoord : ‖w oppositeSideAnchor‖ ≤ ‖w‖ :=
    lp.norm_apply_le_norm (E := TailE) (p := (1 : ℝ≥0∞)) (by norm_num) w
      oppositeSideAnchor
  exact mul_le_mul_of_nonneg_left hcoord oppositeSideGainD_nonneg

/-- Opposite-side tail self-map. -/
noncomputable def oppositeSideOperatorD : TailJets →L[ℝ] TailJets :=
  oppositeSideDLinear.mkContinuous oppositeSideGainD fun w =>
    oppositeSideDLinear_norm_le w

theorem oppositeSideOperatorD_norm_le :
    ‖oppositeSideOperatorD‖ ≤ oppositeSideGainD :=
  LinearMap.mkContinuous_norm_le _ oppositeSideGainD_nonneg _

theorem oppositeSideOperatorD_admissible :
    ‖oppositeSideOperatorD‖ ≤ (psiTW.hi : ℝ) / scale :=
  oppositeSideOperatorD_norm_le

end Hyperu.Minorant
