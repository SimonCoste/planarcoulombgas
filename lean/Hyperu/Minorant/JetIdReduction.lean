module

public import Hyperu.Minorant.FourierOperators
public import Hyperu.Minorant.TrueFourierB
public import Hyperu.Minorant.JetIdentification
public import Hyperu.Minorant.ExactPair

@[expose] public section

/-!
# Reduction of Fourier jet identification.

`FourierJetIdentification` is the statement that the four interpolation
equations `MatchesJets` are equivalent to the two signed Schur systems built
from `fourierCoupling`. This file records the matrix-form and signed-recovery
reductions that precede the analytic column identification.
-/

namespace Hyperu.Minorant

/-- Matrix form of the Fourier Schur equations at one sign. -/
def fourierMatrixEquations (plus : Bool) (u : FiniteJets) (w : TailJets) : Prop :=
  jetMatrix (certifiedShiftedMatrix plus) u =
      ((fourierCoupling plus).toJetBlocks plus).r +
        ((fourierCoupling plus).toJetBlocks plus).B w ∧
    w = ((fourierCoupling plus).toJetBlocks plus).s +
      ((fourierCoupling plus).toJetBlocks plus).C u +
        ((fourierCoupling plus).toJetBlocks plus).D w

theorem fourierEquations_iff_matrix (plus : Bool) (u : FiniteJets) (w : TailJets) :
    fourierEquations plus ⟨u, w⟩ ↔ fourierMatrixEquations plus u w := by
  have hL : ((fourierCoupling plus).toJetBlocks plus).L = certifiedResolventLM plus := rfl
  simpa [fourierEquations, fourierMatrixEquations] using
    jetBlock_equations_iff_matrix plus ((fourierCoupling plus).toJetBlocks plus) u w hL

theorem FourierJetIdentification.of_matrix {α : ℝ} {hα : 1 ≤ α}
    (h :
      ∀ v w,
        MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
            (minorantZ α hα) ↔
          (fourierMatrixEquations true v.1 v.2 ∧
            fourierMatrixEquations false w.1 w.2)) :
    FourierJetIdentification α hα where
  jets := fun v w =>
    (h v w).trans
      ⟨fun ⟨h1, h2⟩ => ⟨(fourierEquations_iff_matrix true v.1 v.2).mpr h1,
          (fourierEquations_iff_matrix false w.1 w.2).mpr h2⟩,
        fun ⟨hv, hw⟩ => ⟨(fourierEquations_iff_matrix true v.1 v.2).mp hv,
          (fourierEquations_iff_matrix false w.1 w.2).mp hw⟩⟩

/-- Unfolded Fourier equations via the JetBlocks API. -/
theorem fourierEquations_explicit (plus : Bool) (v : FiniteJets × TailJets) :
    fourierEquations plus v ↔
      v.1 = ((fourierCoupling plus).toJetBlocks plus).L
          (((fourierCoupling plus).toJetBlocks plus).r +
            ((fourierCoupling plus).toJetBlocks plus).B v.2) ∧
        v.2 = ((fourierCoupling plus).toJetBlocks plus).s +
          ((fourierCoupling plus).toJetBlocks plus).C v.1 +
            ((fourierCoupling plus).toJetBlocks plus).D v.2 :=
  Iff.rfl

/-- Pair form of the Fourier identification. -/
theorem FourierJetIdentification.of_explicit {α : ℝ} {hα : 1 ≤ α}
    (h :
      ∀ v w,
        MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
            (minorantZ α hα) ↔
          (v.1 = ((fourierCoupling true).toJetBlocks true).L
              (((fourierCoupling true).toJetBlocks true).r +
                ((fourierCoupling true).toJetBlocks true).B v.2) ∧
            v.2 = ((fourierCoupling true).toJetBlocks true).s +
              ((fourierCoupling true).toJetBlocks true).C v.1 +
                ((fourierCoupling true).toJetBlocks true).D v.2) ∧
          (w.1 = ((fourierCoupling false).toJetBlocks false).L
              (((fourierCoupling false).toJetBlocks false).r +
                ((fourierCoupling false).toJetBlocks false).B w.2) ∧
            w.2 = ((fourierCoupling false).toJetBlocks false).s +
              ((fourierCoupling false).toJetBlocks false).C w.1 +
                ((fourierCoupling false).toJetBlocks false).D w.2)) :
    FourierJetIdentification α hα where
  jets := fun v w => by
    simpa [fourierEquations_explicit] using h v w

/-- Signed recovery: finite residuals of `restoreNodes` are the averaged Schur
unknowns. -/
theorem restore_residuals_eq (v w : FiniteJets × TailJets) :
    (nodeVectors
        (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).1).1 -
        certifiedComparator₁ =
      (1 / 2 : ℝ) • (v.1 + w.1) ∧
    (nodeVectors
        (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).2).1 -
        certifiedComparator₂ =
      (1 / 2 : ℝ) • (v.1 - w.1) ∧
    (nodeVectors
        (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).1).2 =
      (1 / 2 : ℝ) • (v.2 + w.2) ∧
    (nodeVectors
        (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).2).2 =
      (1 / 2 : ℝ) • (v.2 - w.2) :=
  ⟨restoreNodes_finite_residual₁ _ _ _ _,
    restoreNodes_finite_residual₂ _ _ _ _,
    (restoreNodes_tail_average _ _ _ _).1,
    (restoreNodes_tail_average _ _ _ _).2⟩

/-- Candidate matrix elements of the true opposite-side finite map. The CLM
`trueFourierOppositeB` (in `FourierBCLM`) realises the columns with norm
`≤ uniformBGainMax`. Closing `FourierColumnRealization` means comparing that
gain to the Ψ envelope and proving `MatchesJets ↔` the resulting Schur system.
-/
structure FourierColumnRealization : Prop where
  /-- Weighted absolute convergence of each Fourier B-row against ℓ¹ jets. -/
  B_weighted_summable :
    ∀ dst : minorantNodes × Bool, ∀ w : TailJets,
      Summable fun src : minorantTail × Bool => |fourierBEntry src dst * w src|
  /-- Uniform column gain sits under the certified Ψ finite envelope. -/
  B_gain_le : uniformBGainMax ≤ (psiFW.hi : ℝ) / scale

end Hyperu.Minorant
