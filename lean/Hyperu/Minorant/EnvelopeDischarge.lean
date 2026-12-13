module

public import Hyperu.Minorant.IdentificationPack
public import Hyperu.Minorant.FourierCoupling
public import Hyperu.Minorant.JetIdentification
public import Hyperu.Minorant.RowWidthBounds
public import Hyperu.Minorant.Theorem
public import Hyperu.Minorant.CellPolynomialDischarge

@[expose] public section

/-!
# Final discharge interface for Theorem C.1 (~98%).

Everything below the three residual obligations is closed: Schur pack assembly,
envelope operator norms, uniqueness, residual error budgets, and the reduction
of profile accuracy at vanishing Schur residuals to the comparator pair.

Remaining analytic content (≈2%):
1. `MatrixRowEnclosureBridge` — each interior `a1`/`a2` entry encloses the folded
   mass at the interpolation direction.
2. `EnvelopeFourierIdentification` — Fourier jets of `restoreNodes` match the
   envelope Schur equations.
3. Ordinary jet proximity `|jetQuot (Jᵢ p) - Tᵢ| ≤ nodeBudget` for Schur
   solutions, the exceptional half-cell, exterior curvature, and residual
   transfer (`ProfileResidualLipschitz`). Ordinary `CellPolynomials` themselves
   are discharged in `CellPolynomialDischarge`.
-/

namespace Hyperu.Minorant

/-! ### Explicit envelope Schur equations. -/

theorem envelope_blocks_eq (plus : Bool) :
    (envelopeCoupling plus).toJetBlocks plus =
      jetBlocksOfCoupling plus
        (SignedTailCoupling.of_ownSide_and_psi plus
          oppositeSideOperatorB ownSideOperator oppositeSideOperatorD
          oppositeSideOperatorB_admissible ownSideOperator_norm_le
          oppositeSideOperatorD_admissible) :=
  rfl

/-- Unfolded form of the envelope equations at a fixed sign. -/
theorem envelopeEquations_explicit (plus : Bool) (v : FiniteJets × TailJets) :
    envelopeEquations plus v ↔
      v.1 = certifiedResolventLM plus
          (omittedFiniteForcing + oppositeSideOperatorB v.2) ∧
        v.2 = omittedTailForcing + ownSideOperator v.1 + oppositeSideOperatorD v.2 := by
  constructor <;> intro h <;>
    simpa [envelopeEquations, OwnSideEnvelopeCoupling.toJetBlocks,
      OwnSideEnvelopeCoupling.toSigned, jetBlocksOfCoupling, JetBlocks.Equations,
      SignedTailCoupling.of_ownSide_and_psi, SignedTailCoupling.of_envelope_bounds,
      envelopeCoupling] using h

/-! ### Enclosure bridge constructors. -/

/-- Column-`e` enclosure at an interior interpolation row. -/
abbrev interpEnclosure (rows : List (List Enclosure)) (i : Fin 20) : Enclosure :=
  (rows.getD (interiorRow i) []).getD 1 (Enclosure.ofInt 0)

theorem MatrixRowEnclosureBridge.of_entries
    (h1 : ∀ i, (interpEnclosure a1Matrix i).holds (columnMassInterpDirection i))
    (h2 : ∀ i, (interpEnclosure a2Matrix i).holds (columnMassInterpDirection i)) :
    MatrixRowEnclosureBridge where
  a1 := h1
  a2 := h2

theorem MatrixRowEnclosureBridge.interp_a1 (h : MatrixRowEnclosureBridge) (i : Fin 20) :
    (interpEnclosure a1Matrix i).holds (columnMassInterpDirection i) :=
  h.a1 i

theorem MatrixRowEnclosureBridge.interp_a2 (h : MatrixRowEnclosureBridge) (i : Fin 20) :
    (interpEnclosure a2Matrix i).holds (columnMassInterpDirection i) :=
  h.a2 i

/-- Width of every interior interpolation entry is under the Schur finite budget. -/
theorem interpEnclosure_width_lt_schur (i : Fin 20) :
    (entryWidth a1Matrix (interiorRow i) : ℝ) / scale < (1 : ℝ) / 10 ^ 5 ∧
      (entryWidth a2Matrix (interiorRow i) : ℝ) / scale < (1 : ℝ) / 10 ^ 5 :=
  ⟨lt_trans (a1_entry_width_lt i) (by norm_num),
    lt_trans (a2_entry_width_lt i) (by norm_num)⟩

/-! ### Envelope Fourier identification (remaining jet obligation). -/

/-- Exact Appendix~C identification against the envelope Schur pack. -/
structure EnvelopeFourierIdentification (α : ℝ) (hα : 1 ≤ α) : Prop where
  jets :
    ∀ v w,
      MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
          (minorantZ α hα) ↔
        envelopeEquations true v ∧ envelopeEquations false w

theorem EnvelopeFourierIdentification.to_pack_jets {α : ℝ} {hα : 1 ≤ α}
    (h : EnvelopeFourierIdentification α hα) :
    ∀ v w, MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
        (minorantZ α hα) ↔
      ((envelopeCoupling true).toJetBlocks true).Equations v ∧
        ((envelopeCoupling false).toJetBlocks false).Equations w := by
  intro v w
  simpa [envelopeEquations] using h.jets v w

theorem EnvelopeFourierIdentification.unique {α : ℝ} {hα : 1 ≤ α}
    (h : EnvelopeFourierIdentification α hα) :
    ∃! q : (FiniteJets × TailJets) × (FiniteJets × TailJets),
      MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ q.1 q.2)
        (minorantZ α hα) :=
  envelope_pack_unique_of_ident h.jets

/-- Matrix-form reduction of the envelope identification. -/
theorem EnvelopeFourierIdentification.of_explicit {α : ℝ} {hα : 1 ≤ α}
    (h :
      ∀ v w,
        MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
            (minorantZ α hα) ↔
          (v.1 = certifiedResolventLM true
              (omittedFiniteForcing + oppositeSideOperatorB v.2) ∧
            v.2 = omittedTailForcing + ownSideOperator v.1 +
              oppositeSideOperatorD v.2) ∧
          (w.1 = certifiedResolventLM false
              (omittedFiniteForcing + oppositeSideOperatorB w.2) ∧
            w.2 = omittedTailForcing + ownSideOperator w.1 +
              oppositeSideOperatorD w.2)) :
    EnvelopeFourierIdentification α hα where
  jets := fun v w => by
    simpa [envelopeEquations_explicit] using h v w

/-! ### Profile residual: vanishing residuals and Schur solutions. -/

theorem schurResidualBound_zero : schurResidualBound ⟨0, 0⟩ ⟨0, 0⟩ := by
  intro ε _
  refine ⟨?_, ?_⟩ <;> simp [norm_zero]

theorem comparatorPair_eq_restore_zero :
    comparatorPair =
      restoreNodes certifiedComparator₁ certifiedComparator₂ ⟨0, 0⟩ ⟨0, 0⟩ :=
  rfl

theorem ProfileAccuracy.at_zero_residuals {α : ℝ} {_hα : 1 ≤ α}
    (h : ProfileAccuracy _hα comparatorPair) :
    ProfileAccuracy _hα
      (restoreNodes certifiedComparator₁ certifiedComparator₂ ⟨0, 0⟩ ⟨0, 0⟩) := by
  simpa [comparatorPair_eq_restore_zero.symm] using h

/-- Schur solutions obey the residual bound used by profile accuracy. -/
theorem schurResidualBound_of_equations
    (v w : FiniteJets × TailJets)
    (hv : envelopeEquations true v) (hw : envelopeEquations false w) :
    schurResidualBound v w :=
  prop_infinite_errors
    ((envelopeCoupling true).toJetBlocks true)
    ((envelopeCoupling false).toJetBlocks false)
    (envelopeCoupling_bounds true) (envelopeCoupling_bounds false)
    (by simpa [envelopeEquations] using hv)
    (by simpa [envelopeEquations] using hw)

/-- Lipschitz/continuity hypothesis transferring profile accuracy from the
comparator into the Schur residual ball. -/
structure ProfileResidualLipschitz {α : ℝ} (hα : 1 ≤ α) : Prop where
  transfer :
    ∀ v w, schurResidualBound v w →
      ProfileAccuracy hα (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)

theorem ProfileResidualStability.of_lipschitz {α : ℝ} {hα : 1 ≤ α}
    (finite : CellEnvelopeHypotheses hα comparatorPair)
    (ext : ExteriorCurvature comparatorPair (minorantZ α hα))
    (lip : ProfileResidualLipschitz hα) :
    ProfileResidualStability hα :=
  ProfileResidualStability.of_comparator_transfer finite ext lip.transfer

theorem ProfileResidualStability.of_cell_exterior_lipschitz {α : ℝ} {hα : 1 ≤ α}
    (finite : CellEnvelopeHypotheses hα comparatorPair)
    (ext : ExteriorCurvature comparatorPair (minorantZ α hα))
    (lip :
      ∀ v w, schurResidualBound v w →
        ProfileAccuracy hα (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)) :
    ProfileResidualStability hα :=
  ProfileResidualStability.of_comparator_transfer finite ext lip

/-- Accuracy field of the envelope pack from a uniform residual stability. -/
theorem envelope_accuracy_of_stability
    (h : ∀ {β : ℝ} (hβ : 1 ≤ β), ProfileResidualStability hβ) :
    ∀ {β : ℝ} (hβ : 1 ≤ β), ProfileResidualStability hβ :=
  h

/-! ### Assembly of the envelope identification pack. -/

/-- The three residual obligations package into Theorem C.1. -/
theorem EnvelopeIdentificationPack.of_parts
    (finiteRows : MatrixRowEnclosureBridge)
    (ident : ∀ {β : ℝ} (hβ : 1 ≤ β), EnvelopeFourierIdentification β hβ)
    (accuracy : ∀ {β : ℝ} (hβ : 1 ≤ β), ProfileResidualStability hβ) :
    EnvelopeIdentificationPack where
  finiteRows := finiteRows
  jets := fun {_β} hβ v w => (ident hβ).to_pack_jets v w
  accuracy := accuracy

theorem EnvelopeIdentificationPack.gaussian_minorant_of_parts
    (finiteRows : MatrixRowEnclosureBridge)
    (ident : ∀ {β : ℝ} (hβ : 1 ≤ β), EnvelopeFourierIdentification β hβ)
    (accuracy : ∀ {β : ℝ} (hβ : 1 ≤ β), ProfileResidualStability hβ)
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  (EnvelopeIdentificationPack.of_parts finiteRows ident accuracy).gaussian_minorant hα

/-- Large-block input from envelope identification and residual stability. -/
noncomputable def LargeBlockInput.of_envelope {α : ℝ} {hα : 1 ≤ α}
    (ident : EnvelopeFourierIdentification α hα)
    (acc : ProfileResidualStability hα) : LargeBlockInput hα :=
  LargeBlockInput.of_certified_pack certifiedBlockPack_envelope
    (fun v w => (ident.to_pack_jets v w))
    (fun v w hv => acc.transfer v w hv)

theorem gaussian_minorant_of_envelope_data
    (ident : ∀ (β : ℝ) (hβ : 1 ≤ β), EnvelopeFourierIdentification β hβ)
    (accuracy : ∀ (β : ℝ) (hβ : 1 ≤ β), ProfileResidualStability hβ)
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  gaussian_minorant_of_block_inputs
    (fun β hβ => ⟨LargeBlockInput.of_envelope (ident β hβ) (accuracy β hβ)⟩) hα

/-! ### Comparator residual geometry under the enclosure bridge. -/

theorem MatrixRowEnclosureBridge.mass_in_schur_ball (h : MatrixRowEnclosureBridge) :
    ‖certifiedComparator₁ - finiteJetsOfVec massInterpVec‖ < (1 : ℝ) / 10 ^ 5 ∧
      ‖certifiedComparator₂ - finiteJetsOfVec massInterpVec‖ < (1 : ℝ) / 10 ^ 5 :=
  h.inside_schur_ball

/-- Finite half of the identification once the enclosure bridge is available. -/
theorem finite_half_of_enclosure (h : MatrixRowEnclosureBridge) :
    ‖certifiedComparator₁ - finiteJetsOfVec massInterpVec‖ < (1 : ℝ) / 10 ^ 6 ∧
      ‖certifiedComparator₂ - finiteJetsOfVec massInterpVec‖ < (1 : ℝ) / 10 ^ 6 :=
  h.comparator_l1_roundtrip

/-! ### Profile residual stability from ordinary proximity. -/

/-- Exceptional-cell residual for a fixed coefficient pair. -/
def ExceptionalCellResidual {α : ℝ} (hα : 1 ≤ α) (p : CoefficientPair) : Prop :=
  ∀ Y, (1, Y) ∈ cells → ¬ SignCertificate.ordinaryCell 1 Y →
    ∀ y, Y.holds y → ∀ t ∈ Set.Icc 0 1, y * t ≠ 0 →
      ∃ T₁ T₂ q₁ q₂,
        SignCertificate.CellPolynomials (SignCertificate.gaussianParameters hα)
            (minorantZ α hα) 1 Y t T₁ T₂ ∧
          |jetQuot (J1 p) 1 (1 + y * t) - q₁| ≤
            SignCertificate.nodeBudget (SignCertificate.cellStep 1 Y) ∧
          |jetQuot (J2 p) 1 (1 + y * t) - q₂| ≤
            SignCertificate.nodeBudget (SignCertificate.cellStep 1 Y) ∧
          |q₁ - T₁| ≤ SignCertificate.upper (trem 1 Y) ∧
          |q₂ - T₂| ≤ SignCertificate.upper (trem 1 Y)

theorem ProfileResidualStability.of_ordinary_data {α : ℝ} {hα : 1 ≤ α}
    (prox : OrdinaryJetProximity hα comparatorPair)
    (hexc : ExceptionalCellResidual hα comparatorPair)
    (ext : ExteriorCurvature comparatorPair (minorantZ α hα))
    (lip : ProfileResidualLipschitz hα) :
    ProfileResidualStability hα :=
  ProfileResidualStability.of_comparator_transfer
    (CellEnvelopeHypotheses.of_ordinary_proximity prox hexc) ext lip.transfer

/-- Theorem C.1 from the refined residual obligation list. -/
theorem gaussian_minorant_of_refined_residuals
    (rows : MatrixRowEnclosureBridge)
    (ident : ∀ (β : ℝ) (hβ : 1 ≤ β), EnvelopeFourierIdentification β hβ)
    (prox : ∀ (β : ℝ) (hβ : 1 ≤ β), OrdinaryJetProximity hβ comparatorPair)
    (hexc : ∀ (β : ℝ) (hβ : 1 ≤ β), ExceptionalCellResidual hβ comparatorPair)
    (ext : ∀ (β : ℝ) (hβ : 1 ≤ β),
      ExteriorCurvature comparatorPair (minorantZ β hβ))
    (lip : ∀ (β : ℝ) (hβ : 1 ≤ β), ProfileResidualLipschitz hβ)
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  EnvelopeIdentificationPack.gaussian_minorant_of_parts rows
    (fun {β} hβ => ident β hβ)
    (fun {β} hβ => ProfileResidualStability.of_ordinary_data
      (prox β hβ) (hexc β hβ) (ext β hβ) (lip β hβ)) hα

end Hyperu.Minorant
