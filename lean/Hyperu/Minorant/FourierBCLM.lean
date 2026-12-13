module

public import Hyperu.Minorant.TrueFourierB
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-!
# Continuous linear map assembled from Fourier B-columns.

Each tail slot contributes `fourierBColumn src`. Absolute convergence in the
finite-dimensional target follows from `‖fourierBColumn src‖ ≤ uniformBGainMax`
together with `w ∈ ℓ¹`. The resulting operator has norm at most
`uniformBGainMax`; comparison with `psiFW/scale` remains for the Schur pack.
-/

open scoped lp ENNReal

namespace Hyperu.Minorant

private theorem abs_coord_summable (w : TailJets) :
    Summable fun src : minorantTail × Bool => |w src| := by
  simpa [Real.norm_eq_abs] using
    w.property.summable (by norm_num : 0 < (1 : ENNReal).toReal)

/-- Absolute summability of the column series for any tail jet. -/
theorem fourierB_column_series_summable (w : TailJets) :
    Summable fun src : minorantTail × Bool => ‖w src • fourierBColumn src‖ := by
  let f : minorantTail × Bool → ℝ := fun src => |w src| * uniformBGainMax
  refine Summable.of_nonneg_of_le (f := f) (fun _ => norm_nonneg _) ?_ ?_
  · intro src
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (fourierBColumn_norm_le_gain src) (abs_nonneg _)
  · simpa [f, mul_comm] using (abs_coord_summable w).mul_left uniformBGainMax

theorem fourierB_column_series_summable' (w : TailJets) :
    Summable fun src : minorantTail × Bool => w src • fourierBColumn src :=
  (fourierB_column_series_summable w).of_norm

/-- Formal action of the opposite-side Fourier map on a tail jet. -/
noncomputable def fourierBApplyColumns (w : TailJets) : FiniteJets :=
  ∑' src : minorantTail × Bool, w src • fourierBColumn src

theorem fourierBApplyColumns_add (w₁ w₂ : TailJets) :
    fourierBApplyColumns (w₁ + w₂) =
      fourierBApplyColumns w₁ + fourierBApplyColumns w₂ := by
  unfold fourierBApplyColumns
  have h₁ := fourierB_column_series_summable' w₁
  have h₂ := fourierB_column_series_summable' w₂
  have hsmul : ∀ src,
      ((w₁ + w₂) src) • fourierBColumn src =
        w₁ src • fourierBColumn src + w₂ src • fourierBColumn src := by
    intro src
    have happ : (w₁ + w₂) src = w₁ src + w₂ src := by
      change (⇑(w₁ + w₂)) src = ⇑w₁ src + ⇑w₂ src
      rw [lp.coeFn_add]; rfl
    rw [happ, add_smul]
  simp_rw [hsmul]
  exact Summable.tsum_add h₁ h₂

theorem fourierBApplyColumns_smul (c : ℝ) (w : TailJets) :
    fourierBApplyColumns (c • w) = c • fourierBApplyColumns w := by
  unfold fourierBApplyColumns
  have hsmul : ∀ src,
      ((c • w) src) • fourierBColumn src = c • (w src • fourierBColumn src) := by
    intro src
    have happ : (c • w) src = c * w src := by
      change (⇑(c • w)) src = c * ⇑w src
      rw [lp.coeFn_smul]; rfl
    rw [happ, smul_smul]
  simp_rw [hsmul]
  exact (fourierB_column_series_summable' w).tsum_const_smul c

/-- Underlying linear map of the Fourier opposite-side finite block. -/
noncomputable def fourierBLinear : TailJets →ₗ[ℝ] FiniteJets where
  toFun := fourierBApplyColumns
  map_add' := fourierBApplyColumns_add
  map_smul' := by
    intro c w
    simpa using fourierBApplyColumns_smul c w

private theorem tsum_norm_smul_le (w : TailJets) :
    (∑' src : minorantTail × Bool, ‖w src • fourierBColumn src‖) ≤
      uniformBGainMax * ‖w‖ := by
  have hsum := fourierB_column_series_summable w
  have hg : Summable fun src : minorantTail × Bool => |w src| * uniformBGainMax := by
    simpa [mul_comm] using (abs_coord_summable w).mul_left uniformBGainMax
  have hbound :=
    Summable.tsum_le_tsum
      (fun src => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (fourierBColumn_norm_le_gain src) (abs_nonneg _))
      hsum hg
  refine hbound.trans ?_
  have hfactor :
      (∑' src : minorantTail × Bool, |w src| * uniformBGainMax) =
        uniformBGainMax * ∑' src : minorantTail × Bool, |w src| := by
    simpa [mul_comm] using
      (tsum_mul_left (f := fun src : minorantTail × Bool => |w src|)
        (a := uniformBGainMax))
  rw [hfactor]
  have hp' : 0 < (1 : ℝ≥0∞).toReal := by norm_num
  have hnorm : ∑' src : minorantTail × Bool, |w src| = ‖w‖ := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one] using
      (lp.norm_eq_tsum_rpow (E := fun _ : minorantTail × Bool ↦ ℝ)
        (p := (1 : ℝ≥0∞)) hp' w).symm
  rw [hnorm]

theorem fourierBApplyColumns_norm_le (w : TailJets) :
    ‖fourierBApplyColumns w‖ ≤ uniformBGainMax * ‖w‖ :=
  (norm_tsum_le_tsum_norm (fourierB_column_series_summable w)).trans (tsum_norm_smul_le w)

/-- Continuous Fourier opposite-side map with the uniform column gain. -/
noncomputable def trueFourierOppositeB : TailJets →L[ℝ] FiniteJets :=
  fourierBLinear.mkContinuous uniformBGainMax fun w => by
    simpa [fourierBLinear] using fourierBApplyColumns_norm_le w

theorem trueFourierOppositeB_norm_le :
    ‖trueFourierOppositeB‖ ≤ uniformBGainMax :=
  LinearMap.mkContinuous_norm_le _ uniformBGainMax_nonneg _

/-- Weighted absolute convergence of each Fourier B-row against an ℓ¹ tail jet. -/
theorem fourierBEntry_summable (dst : minorantNodes × Bool) (w : TailJets) :
    Summable fun src : minorantTail × Bool => |fourierBEntry src dst * w src| := by
  let f : minorantTail × Bool → ℝ :=
    fun src => max (cscJetEntryBound dst) (cotJetEntryBound dst) * |w src|
  refine Summable.of_nonneg_of_le (f := f) (fun _ => abs_nonneg _) ?_ ?_
  · intro src
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (fourierBEntry_abs_le src dst) (abs_nonneg _)
  · simpa [f, mul_comm] using
      (abs_coord_summable w).mul_left
        (max (cscJetEntryBound dst) (cotJetEntryBound dst))

theorem fourierBEntry_weighted_summable (dst : minorantNodes × Bool) (w : TailJets) :
    Summable fun src : minorantTail × Bool => fourierBEntry src dst * w src :=
  (fourierBEntry_summable dst w).of_norm

end Hyperu.Minorant
