module

public import Hyperu.Minorant.FourierBCLM
public import Hyperu.Minorant.JetNodalBridge
public import Hyperu.Minorant.JetIdReduction
public import Hyperu.Minorant.FourierOperators
public import Hyperu.Minorant.UniformGainPsi

@[expose] public section

/-!
# Bridge from nodal jet formulae to `FourierJetIdentification`.

Records the remaining analytic obligations as named hypotheses, and shows that
they assemble into `FourierJetIdentification` and
`FourierColumnRealization`.

The preferred gain comparison for continuous-density columns is
`densityBGain ≤ psiFW/scale`, equivalent to `PsiFinite_le_psiFW` via
`densityBGain_eq_PsiFinite`. The discrete `uniformBGainMax` still carries the
`j = 0` atom and is compared separately.
-/

open scoped FourierTransform lp ENNReal intervalIntegral

namespace Hyperu.Minorant

/-- Weighted summability half of `FourierColumnRealization` (proved). -/
theorem FourierColumnRealization.weighted_holds :
    ∀ dst : minorantNodes × Bool, ∀ w : TailJets,
      Summable fun src : minorantTail × Bool => |fourierBEntry src dst * w src| :=
  fun dst w => fourierBEntry_summable dst w

/-- `FourierColumnRealization` from the Ψ gain comparison. -/
theorem FourierColumnRealization.of_gain
    (hgain : uniformBGainMax ≤ (psiFW.hi : ℝ) / scale) :
    FourierColumnRealization where
  B_weighted_summable := FourierColumnRealization.weighted_holds
  B_gain_le := hgain

/-- Discrete `Icc` cosine gain under Ψ, once it sits under the atom bracket. -/
theorem uniformBGainIcc_le_psiFW
    (hle : uniformBGainIcc ≤ densityBGain) (h : PsiFinite_le_psiFW) :
    uniformBGainIcc ≤ (psiFW.hi : ℝ) / scale :=
  hle.trans (densityBGain_le_psiFW h)

theorem uniformBGainCotIcc_le_psiFW
    (hle : uniformBGainCotIcc ≤ densityBGain) (h : PsiFinite_le_psiFW) :
    uniformBGainCotIcc ≤ (psiFW.hi : ℝ) / scale :=
  hle.trans (densityBGain_le_psiFW h)

/-- Once the uniform gain sits under Ψ, the true Fourier B is an admissible
opposite-side operator for the own-side envelope coupling. -/
theorem trueFourierOppositeB_admissible_of_gain
    (hgain : uniformBGainMax ≤ (psiFW.hi : ℝ) / scale) :
    ‖trueFourierOppositeB‖ ≤ (psiFW.hi : ℝ) / scale :=
  (trueFourierOppositeB_norm_le).trans hgain

/-- Preferred paper path: continuous-density columns with `W_0 = (0,0)`.
Each tail B-column mass sits under `densityBGain`. -/
def DensityColumnJetBound : Prop :=
  ∀ src : minorantTail × Bool, ‖fourierBColumn src‖ ≤ densityBGain

private theorem abs_coord_summable' (w : TailJets) :
    Summable fun src : minorantTail × Bool => |w src| := by
  simpa [Real.norm_eq_abs] using
    w.property.summable (by norm_num : 0 < (1 : ENNReal).toReal)

private theorem tsum_norm_smul_le_density (h : DensityColumnJetBound) (w : TailJets) :
    (∑' src : minorantTail × Bool, ‖w src • fourierBColumn src‖) ≤
      densityBGain * ‖w‖ := by
  have hsum := fourierB_column_series_summable w
  have hg : Summable fun src : minorantTail × Bool => |w src| * densityBGain := by
    simpa [mul_comm] using (abs_coord_summable' w).mul_left densityBGain
  have hbound :=
    Summable.tsum_le_tsum
      (fun src => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (h src) (abs_nonneg _))
      hsum hg
  refine hbound.trans ?_
  have hfactor :
      (∑' src : minorantTail × Bool, |w src| * densityBGain) =
        densityBGain * ∑' src : minorantTail × Bool, |w src| := by
    simpa [mul_comm] using
      (tsum_mul_left (f := fun src : minorantTail × Bool => |w src|)
        (a := densityBGain))
  rw [hfactor]
  have hp' : 0 < (1 : ENNReal).toReal := by norm_num
  have hnorm : ∑' src : minorantTail × Bool, |w src| = ‖w‖ := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one] using
      (lp.norm_eq_tsum_rpow (E := fun _ : minorantTail × Bool ↦ ℝ)
        (p := (1 : ENNReal)) hp' w).symm
  rw [hnorm]

theorem fourierBApplyColumns_norm_le_density (h : DensityColumnJetBound) (w : TailJets) :
    ‖fourierBApplyColumns w‖ ≤ densityBGain * ‖w‖ :=
  (norm_tsum_le_tsum_norm (fourierB_column_series_summable w)).trans
    (tsum_norm_smul_le_density h w)

/-- Op-norm of the true Fourier B under the continuous-density column bound. -/
theorem trueFourierOppositeB_norm_le_density (h : DensityColumnJetBound) :
    ‖trueFourierOppositeB‖ ≤ densityBGain :=
  ContinuousLinearMap.opNorm_le_bound _ densityBGain_nonneg fun w => by
    simpa [trueFourierOppositeB, fourierBLinear] using
      fourierBApplyColumns_norm_le_density h w

/-- Continuous-density admissibility: `densityBGain ≤ psiFW/scale`. -/
theorem trueFourierOppositeB_admissible_of_density
    (hcol : DensityColumnJetBound) (hpsi : PsiFinite_le_psiFW) :
    ‖trueFourierOppositeB‖ ≤ (psiFW.hi : ℝ) / scale :=
  (trueFourierOppositeB_norm_le_density hcol).trans (densityBGain_le_psiFW hpsi)

/-- Atom-level `(h,H)` gain under `psiFW` (exact certificate counterpart). -/
theorem trueFourierOppositeB_admissible_of_atom
    (hcol : DensityColumnJetBound)
    (hatom : AtomPsi_le_psiFW) :
    ‖trueFourierOppositeB‖ ≤ (psiFW.hi : ℝ) / scale :=
  (trueFourierOppositeB_norm_le_density hcol).trans
    (by simpa [atomBGain] using atomBGain_le_psiFW hatom)

/-- Node-pair mass of a cosine Fourier column under continuous densities. -/
noncomputable def densityColumnMassC (src : ℕ) : ℝ :=
  ∑ n : minorantNodes,
    ∑ j ∈ Finset.Icc (1 : ℤ) 15,
      (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j src t‖) *
        atomEndpointWeight n j

/-- Node-pair mass of a cotangent Fourier column under continuous densities. -/
noncomputable def densityColumnMassD (src : ℕ) : ℝ :=
  ∑ n : minorantNodes,
    ∑ j ∈ Finset.Icc (1 : ℤ) 15,
      (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j src t‖) *
        atomEndpointWeight n j

theorem densityColumnMassC_le_gain (src : ℕ) :
    densityColumnMassC src ≤ densityBGain :=
  density_columnC_le_gain src

theorem densityColumnMassD_le_gain (src : ℕ) :
    densityColumnMassD src ≤ densityBGain :=
  density_columnD_le_gain src

/-- Analytic obligation: the discrete Fourier B-column (currently assembled from
atom masses) is dominated by the continuous-density column mass. For genuine
tail sources this is the content of Lemma~\ref{lem:spectral-cols}(2). -/
def DiscreteColumn_le_densityMass : Prop :=
  ∀ src : minorantTail × Bool,
    ‖fourierBColumn src‖ ≤
      if src.2 then densityColumnMassD src.1.val else densityColumnMassC src.1.val

theorem DensityColumnJetBound.of_discrete_le_density
    (h : DiscreteColumn_le_densityMass) : DensityColumnJetBound := by
  intro src
  refine (h src).trans ?_
  split_ifs
  · exact densityColumnMassD_le_gain _
  · exact densityColumnMassC_le_gain _

/-- Own-side envelope coupling with density-admissible true Fourier B. -/
noncomputable def trueFourierCoupling_density
    (plus : Bool)
    (hcol : DensityColumnJetBound)
    (hpsi : PsiFinite_le_psiFW)
    (hD : ‖fourierOppositeD‖ ≤ (psiTW.hi : ℝ) / scale := fourierOppositeD_admissible) :
    OwnSideEnvelopeCoupling plus where
  B := trueFourierOppositeB
  C := ownSideOperator
  D := fourierOppositeD
  hB := trueFourierOppositeB_admissible_of_density hcol hpsi
  hC := ownSideOperator_norm_le
  hD := hD

/-- Own-side envelope coupling using the true Fourier B-columns. -/
noncomputable def trueFourierCoupling (plus : Bool)
    (hgain : uniformBGainMax ≤ (psiFW.hi : ℝ) / scale)
    (hD : ‖fourierOppositeD‖ ≤ (psiTW.hi : ℝ) / scale := fourierOppositeD_admissible) :
    OwnSideEnvelopeCoupling plus where
  B := trueFourierOppositeB
  C := ownSideOperator
  D := fourierOppositeD
  hB := trueFourierOppositeB_admissible_of_gain hgain
  hC := ownSideOperator_norm_le
  hD := hD

/-- Schur equations for the true Fourier pack. -/
def trueFourierEquations (plus : Bool)
    (hgain : uniformBGainMax ≤ (psiFW.hi : ℝ) / scale)
    (v : FiniteJets × TailJets) : Prop :=
  ((trueFourierCoupling plus hgain).toJetBlocks plus).Equations v

/-- Analytic identification against the true Fourier Schur pack. -/
structure TrueFourierJetIdentification (α : ℝ) (hα : 1 ≤ α)
    (hgain : uniformBGainMax ≤ (psiFW.hi : ℝ) / scale) : Prop where
  jets :
    ∀ v w,
      MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
          (minorantZ α hα) ↔
        trueFourierEquations true hgain v ∧ trueFourierEquations false hgain w

/-- Theorem C.1 from true-Fourier identification, Ψ gain, and residual stability. -/
theorem gaussian_minorant_of_true_fourier
    (hgain : uniformBGainMax ≤ (psiFW.hi : ℝ) / scale)
    (ident : ∀ (β : ℝ) (hβ : 1 ≤ β), TrueFourierJetIdentification β hβ hgain)
    (accuracy : ∀ (β : ℝ) (hβ : 1 ≤ β), ProfileResidualStability hβ)
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  gaussian_minorant_of_ownSide_couplings
    (fun _ _ => trueFourierCoupling true hgain)
    (fun _ _ => trueFourierCoupling false hgain)
    (fun β hβ v w => (ident β hβ).jets v w)
    (fun β hβ v w hv => (accuracy β hβ).transfer v w hv) hα

/-- Finite-node contribution isolated: `MatchesJets` value equations on finite
nodes, after removing the weighted finite profile, become constraints on the
tail + Fourier remainder. -/
theorem MatchesJets.value₁_finite_residual (p : CoefficientPair) (z : ℝ)
    (hj : MatchesJets p z) (m : minorantNodes) :
    weightedFiniteProfile p.1 m.val + tailProfile p.1 minorantC1 m.val +
        minorantJWeight m.val * (𝓕 (U2 p) (radiusPoint m.val)).re =
      minorantGz z m.val := by
  have hJ := hj.value₁ m.val (minorantNodes_mem_shellN m)
  rw [← hJ, J1_at_finite_node]

theorem MatchesJets.value₂_finite_residual (p : CoefficientPair) (z : ℝ)
    (hj : MatchesJets p z) (m : minorantNodes) :
    weightedFiniteProfile p.2 m.val + tailProfile p.2 minorantC2 m.val +
        minorantJWeight m.val * (𝓕 (U1 p) (radiusPoint m.val)).re =
      (0 : ℝ) := by
  have hJ := hj.value₂ m.val (minorantNodes_mem_shellN m)
  rw [← hJ, J2_at_finite_node]

/-- Rearrangement: the Fourier+tail remainder equals the Gaussian target minus
the weighted finite profile. -/
theorem MatchesJets.fourier_tail_residual₁ (p : CoefficientPair) (z : ℝ)
    (hj : MatchesJets p z) (m : minorantNodes) :
    tailProfile p.1 minorantC1 m.val +
        minorantJWeight m.val * (𝓕 (U2 p) (radiusPoint m.val)).re =
      minorantGz z m.val - weightedFiniteProfile p.1 m.val := by
  linarith [MatchesJets.value₁_finite_residual p z hj m]

theorem MatchesJets.fourier_tail_residual₂ (p : CoefficientPair) (z : ℝ)
    (hj : MatchesJets p z) (m : minorantNodes) :
    tailProfile p.2 minorantC2 m.val +
        minorantJWeight m.val * (𝓕 (U1 p) (radiusPoint m.val)).re =
      -weightedFiniteProfile p.2 m.val := by
  linarith [MatchesJets.value₂_finite_residual p z hj m]

end Hyperu.Minorant
