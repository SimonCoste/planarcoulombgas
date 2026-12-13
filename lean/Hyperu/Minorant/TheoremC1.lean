module

public import Hyperu.Minorant.TrueFourierId
public import Hyperu.Minorant.ComparatorTaylor
public import Hyperu.Minorant.ProfileDischarge
public import Hyperu.Minorant.DensityFourierB

@[expose] public section

/-!
# Residual obligations for unconditional Theorem C.1.

Collects the remaining analytic inputs of `gaussian_minorant_of_density` into
one package. Proving `TheoremC1Obligations` yields
`gaussian_minorant` with no `LargeBlockInput` hypothesis.
-/

namespace Hyperu.Minorant

/-- Everything still open for an unconditional proof of Theorem~\ref{thm:minorant}.

Preferred gain path: continuous-density columns under atom-level `(h,H)` envelopes
(`JetRowAtomHolds` → `AtomPsi_le_psiFW`, matching `Ψ_{f,h,H}(W)` / `psiFW`).
The `PsiFinite_le_psiFW` field packages the continuous-density comparison used by
`gaussian_minorant_of_density`. -/
structure TheoremC1Obligations where
  /-- Cosine B-columns under continuous slot densities. -/
  csc_le_mass : DensityCscColumn_le_mass
  /-- Cotangent B-columns under continuous slot densities. -/
  cot_le_mass : DensityCotColumn_le_mass
  /-- Continuous-density Ψ sits under the certified `psiFW` enclosure. -/
  psi_sound : PsiFinite_le_psiFW
  /-- `MatchesJets` ↔ true-Fourier Schur equations (density-admissible pack). -/
  ident :
    ∀ (β : ℝ) (hβ : 1 ≤ β),
      ∀ v w,
        MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
            (minorantZ β hβ) ↔
          ((trueFourierCoupling_density true
              (DensityColumnJetBound.of_discrete_le_density
                (DiscreteColumn_le_densityMass.of_slot_bounds csc_le_mass cot_le_mass))
              psi_sound).toJetBlocks true).Equations v ∧
            ((trueFourierCoupling_density false
              (DensityColumnJetBound.of_discrete_le_density
                (DiscreteColumn_le_densityMass.of_slot_bounds csc_le_mass cot_le_mass))
              psi_sound).toJetBlocks false).Equations w
  /-- Profile residual stability on the Schur ball. -/
  accuracy : ∀ (β : ℝ) (hβ : 1 ≤ β), ProfileResidualStability hβ

/-- Unconditional Theorem C.1 from the residual obligation package. -/
theorem gaussian_minorant_of_obligations (obl : TheoremC1Obligations)
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  gaussian_minorant_of_density
    (DensityColumnJetBound.of_discrete_le_density
      (DiscreteColumn_le_densityMass.of_slot_bounds obl.csc_le_mass obl.cot_le_mass))
    obl.psi_sound
    obl.ident
    obl.accuracy
    hα

/-- Profile half of the obligations from near-Taylor comparator data. -/
theorem ProfileResidualStability.of_comparator_package {α : ℝ} {hα : 1 ≤ α}
    (hnear : ComparatorJetNearTaylor hα)
    (hexc : ExceptionalCellResidual hα comparatorPair)
    (ext : ExteriorCurvature comparatorPair (minorantZ α hα))
    (lip : ProfileResidualLipschitz hα) :
    ProfileResidualStability hα :=
  ProfileResidualStability.of_cell_exterior_lipschitz
    (CellEnvelopeHypotheses.of_comparator_near_taylor hnear hexc) ext lip.transfer

end Hyperu.Minorant
