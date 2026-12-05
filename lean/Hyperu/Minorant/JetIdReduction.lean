import Hyperu.Minorant.FourierOperators
import Hyperu.Minorant.JetIdentification
import Hyperu.Minorant.ExactPair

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
      omittedFiniteForcing + (fourierCoupling plus).B w ∧
    w = omittedTailForcing + (fourierCoupling plus).C u + (fourierCoupling plus).D w

theorem fourierEquations_iff_matrix (plus : Bool) (u : FiniteJets) (w : TailJets) :
    fourierEquations plus ⟨u, w⟩ ↔ fourierMatrixEquations plus u w := by
  have hL : ((fourierCoupling plus).toJetBlocks plus).L = certifiedResolventLM plus := rfl
  simpa [fourierEquations, fourierMatrixEquations, OwnSideEnvelopeCoupling.toJetBlocks,
    OwnSideEnvelopeCoupling.toSigned, jetBlocksOfCoupling, SignedTailCoupling.of_ownSide_and_psi,
    fourierCoupling] using
    (jetBlock_equations_iff_matrix plus ((fourierCoupling plus).toJetBlocks plus) u w hL)

theorem FourierJetIdentification.of_matrix {α : ℝ} {hα : 1 ≤ α}
    (h :
      ∀ v w,
        MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
            (minorantZ α hα) ↔
          (fourierMatrixEquations true v.1 v.2 ∧
            fourierMatrixEquations false w.1 w.2)) :
    FourierJetIdentification α hα where
  jets := fun v w => by
    constructor
    · intro hj
      have ⟨h1, h2⟩ := (h v w).mp hj
      exact ⟨(fourierEquations_iff_matrix true v.1 v.2).mpr h1,
        (fourierEquations_iff_matrix false w.1 w.2).mpr h2⟩
    · intro ⟨hv, hw⟩
      exact (h v w).mpr ⟨(fourierEquations_iff_matrix true v.1 v.2).mp hv,
        (fourierEquations_iff_matrix false w.1 w.2).mp hw⟩

/-- Unfolded Fourier equations using the concrete operators. -/
theorem fourierEquations_explicit (plus : Bool) (v : FiniteJets × TailJets) :
    fourierEquations plus v ↔
      v.1 = certifiedResolventLM plus
          (omittedFiniteForcing + fourierOppositeB v.2) ∧
        v.2 = omittedTailForcing + ownSideOperator v.1 + fourierOppositeD v.2 := by
  constructor <;> intro h <;>
    simpa [fourierEquations, OwnSideEnvelopeCoupling.toJetBlocks,
      OwnSideEnvelopeCoupling.toSigned, jetBlocksOfCoupling, JetBlocks.Equations,
      SignedTailCoupling.of_ownSide_and_psi, fourierCoupling,
      fourierOppositeB, fourierOppositeD] using h

/-- Pair form of the Fourier identification. -/
theorem FourierJetIdentification.of_explicit {α : ℝ} {hα : 1 ≤ α}
    (h :
      ∀ v w,
        MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
            (minorantZ α hα) ↔
          (v.1 = certifiedResolventLM true
              (omittedFiniteForcing + fourierOppositeB v.2) ∧
            v.2 = omittedTailForcing + ownSideOperator v.1 + fourierOppositeD v.2) ∧
          (w.1 = certifiedResolventLM false
              (omittedFiniteForcing + fourierOppositeB w.2) ∧
            w.2 = omittedTailForcing + ownSideOperator w.1 + fourierOppositeD w.2)) :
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

/-- Candidate matrix elements of the true opposite-side finite map. Closing
`FourierColumnRealization` means promoting these entries to a continuous linear
map under the Ψ envelope and proving `MatchesJets ↔` the resulting Schur
system. -/
structure FourierColumnRealization : Prop where
  /-- Absolute convergence of each Fourier B-column. -/
  B_summable :
    ∀ dst : minorantNodes × Bool,
      Summable fun src : minorantTail × Bool => |fourierBEntry src dst|
  /-- Column ℓ¹ masses sit under the certified Ψ finite envelope. -/
  B_mass_le :
    (∑ dst : minorantNodes × Bool, fourierBColumnMass (oppositeSideAnchor)) ≤
      (psiFW.hi : ℝ) / scale

end Hyperu.Minorant
