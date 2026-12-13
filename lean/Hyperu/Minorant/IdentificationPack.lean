module

public import Hyperu.Minorant.FiniteColumnTargets
public import Hyperu.Minorant.RowWidthBounds
public import Hyperu.Minorant.FourierCoupling
public import Hyperu.Minorant.JetIdentification
public import Hyperu.Minorant.ProfileInterface

@[expose] public section

/-!
# Identification pack for Theorem C.1.

Once the Fourier couplings are constructed under the Ψ envelopes, the finite-row
bridge is proved, and the jets of `restoreNodes` match the Schur equations, the
conditional assembly theorems apply. This file records that reduction.
-/

namespace Hyperu.Minorant

/-- Tail-side analytic bridge: the Fourier columns induce the Ψ-bounded
operators on the Schur pack. -/
structure TailOperatorBridge (plus : Bool) (κ : PsiBoundedCoupling plus) : Prop where
  /-- Placeholder for the equality between the Fourier column operators and `κ`. -/
  realized : True

/-- Own-side variant of the tail bridge. -/
structure OwnSideTailBridge (plus : Bool) (κ : OwnSideEnvelopeCoupling plus) : Prop where
  realized : True

/-- Full identification input once the Fourier operators are those of `κ`. -/
structure IdentificationPack where
  plus : PsiBoundedCoupling true
  minus : PsiBoundedCoupling false
  finiteRows : MatrixRowSpectralBridge
  tailPlus : TailOperatorBridge true plus
  tailMinus : TailOperatorBridge false minus
  jets :
    ∀ {β : ℝ} (hβ : 1 ≤ β) (v w : FiniteJets × TailJets),
      MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
          (minorantZ β hβ) ↔
        (plus.toJetBlocks true).Equations v ∧
          (minus.toJetBlocks false).Equations w
  accuracy :
    ∀ {β : ℝ} (hβ : 1 ≤ β) (v w : FiniteJets × TailJets),
      (∀ ε : ℝ, |ε| = 1 →
        ‖(1 / 2 : ℝ) • (v.1 + ε • w.1)‖ < 1 / 10 ^ 5 ∧
          ‖(1 / 2 : ℝ) • (v.2 + ε • w.2)‖ < 3 / 10 ^ 9) →
      ProfileAccuracy hβ (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)

/-- Identification pack using the analytic own-side operator for `C`. -/
structure OwnSideIdentificationPack where
  plus : OwnSideEnvelopeCoupling true
  minus : OwnSideEnvelopeCoupling false
  finiteRows : MatrixRowSpectralBridge
  tailPlus : OwnSideTailBridge true plus
  tailMinus : OwnSideTailBridge false minus
  jets :
    ∀ {β : ℝ} (hβ : 1 ≤ β) (v w : FiniteJets × TailJets),
      MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
          (minorantZ β hβ) ↔
        (plus.toJetBlocks true).Equations v ∧
          (minus.toJetBlocks false).Equations w
  accuracy :
    ∀ {β : ℝ} (hβ : 1 ≤ β) (v w : FiniteJets × TailJets),
      (∀ ε : ℝ, |ε| = 1 →
        ‖(1 / 2 : ℝ) • (v.1 + ε • w.1)‖ < 1 / 10 ^ 5 ∧
          ‖(1 / 2 : ℝ) • (v.2 + ε • w.2)‖ < 3 / 10 ^ 9) →
      ProfileAccuracy hβ (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)

theorem IdentificationPack.gaussian_minorant (pack : IdentificationPack)
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  gaussian_minorant_of_psi_couplings
    (fun _ _ => pack.plus) (fun _ _ => pack.minus)
    (fun β hβ v w => pack.jets hβ v w)
    (fun β hβ v w h => pack.accuracy hβ v w h) hα

theorem OwnSideIdentificationPack.gaussian_minorant (pack : OwnSideIdentificationPack)
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  gaussian_minorant_of_ownSide_couplings
    (fun _ _ => pack.plus) (fun _ _ => pack.minus)
    (fun β hβ v w => pack.jets hβ v w)
    (fun β hβ v w h => pack.accuracy hβ v w h) hα

/-- Finite-row masses plus the row bridge yield the finite half of the
identification pack. -/
theorem finite_half_of_bridge (h : MatrixRowSpectralBridge) :
    FiniteRowMassIdentification :=
  finiteRowMassIdentification_of_bridge h finiteColumnMasses_holds

/-- Profile accuracy from cell envelopes and exterior curvature. -/
theorem accuracy_of_cell_exterior {α : ℝ} {hα : 1 ≤ α} {p : CoefficientPair}
    (finite : CellEnvelopeHypotheses hα p)
    (ext : ExteriorCurvature p (minorantZ α hα)) :
    ProfileAccuracy hα p :=
  ProfileAccuracy.of_cell_and_exterior finite ext

/-- Concrete own-side couplings ready for the remaining identification steps. -/
noncomputable def ownSidePackCouplings :
    OwnSideEnvelopeCoupling true × OwnSideEnvelopeCoupling false :=
  (ownSideOnlyCoupling true, ownSideOnlyCoupling false)

theorem ownSidePackCouplings_bounds :
    ((ownSidePackCouplings.1).toJetBlocks true).Bounds true ∧
      ((ownSidePackCouplings.2).toJetBlocks false).Bounds false :=
  ⟨ownSideOnlyCoupling_bounds true, ownSideOnlyCoupling_bounds false⟩

/-- The certified comparator pair with vanishing Schur residuals. -/
noncomputable def comparatorPair : CoefficientPair :=
  restoreNodes certifiedComparator₁ certifiedComparator₂ ⟨0, 0⟩ ⟨0, 0⟩

theorem comparatorPair_finite₁ :
    (nodeVectors comparatorPair.1).1 = certifiedComparator₁ := by
  simpa [comparatorPair, nodeVectors_restoreNodes_fst]

theorem comparatorPair_finite₂ :
    (nodeVectors comparatorPair.2).1 = certifiedComparator₂ := by
  simpa [comparatorPair, nodeVectors_restoreNodes_snd]

theorem comparatorPair_tail₁ :
    (nodeVectors comparatorPair.1).2 = (0 : TailJets) := by
  simpa [comparatorPair, nodeVectors_restoreNodes_fst_tail]

theorem comparatorPair_tail₂ :
    (nodeVectors comparatorPair.2).2 = (0 : TailJets) := by
  simpa [comparatorPair, nodeVectors_restoreNodes_snd_tail]

/-- Residual size allowed by the Schur error budgets. -/
def schurResidualBound (v w : FiniteJets × TailJets) : Prop :=
  ∀ ε : ℝ, |ε| = 1 →
    ‖(1 / 2 : ℝ) • (v.1 + ε • w.1)‖ < 1 / 10 ^ 5 ∧
      ‖(1 / 2 : ℝ) • (v.2 + ε • w.2)‖ < 3 / 10 ^ 9

/-- Transfer of cell/exterior accuracy from the comparator pair to nearby
`restoreNodes` solutions. -/
structure ProfileResidualStability {α : ℝ} (hα : 1 ≤ α) : Prop where
  comparator : ProfileAccuracy hα comparatorPair
  transfer :
    ∀ v w, schurResidualBound v w →
      ProfileAccuracy hα (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)

theorem ProfileAccuracy.of_residual_stability {α : ℝ} {hα : 1 ≤ α}
    (h : ProfileResidualStability hα) (v w : FiniteJets × TailJets)
    (hv : schurResidualBound v w) :
    ProfileAccuracy hα (restoreNodes certifiedComparator₁ certifiedComparator₂ v w) :=
  h.transfer v w hv

theorem ProfileResidualStability.of_comparator_transfer {α : ℝ} {hα : 1 ≤ α}
    (finite : CellEnvelopeHypotheses hα comparatorPair)
    (ext : ExteriorCurvature comparatorPair (minorantZ α hα))
    (transfer :
      ∀ v w, schurResidualBound v w →
        ProfileAccuracy hα (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)) :
    ProfileResidualStability hα where
  comparator := ProfileAccuracy.of_cell_and_exterior finite ext
  transfer := transfer

theorem OwnSideIdentificationPack.accuracy_of_stability {α : ℝ} {hα : 1 ≤ α}
    (h : ProfileResidualStability hα) :
    ∀ v w, schurResidualBound v w →
      ProfileAccuracy hα (restoreNodes certifiedComparator₁ certifiedComparator₂ v w) :=
  fun v w hv => h.transfer v w hv

/-- Concrete envelope couplings with realized B, C, D. -/
noncomputable def envelopePackCouplings :
    OwnSideEnvelopeCoupling true × OwnSideEnvelopeCoupling false :=
  (envelopeCoupling true, envelopeCoupling false)

theorem envelopePackCouplings_bounds :
    ((envelopePackCouplings.1).toJetBlocks true).Bounds true ∧
      ((envelopePackCouplings.2).toJetBlocks false).Bounds false :=
  ⟨envelopeCoupling_bounds true, envelopeCoupling_bounds false⟩

/-- Identification pack built on the full envelope operators. -/
structure EnvelopeIdentificationPack where
  finiteRows : MatrixRowEnclosureBridge
  jets :
    ∀ {β : ℝ} (hβ : 1 ≤ β) (v w : FiniteJets × TailJets),
      MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
          (minorantZ β hβ) ↔
        ((envelopeCoupling true).toJetBlocks true).Equations v ∧
          ((envelopeCoupling false).toJetBlocks false).Equations w
  accuracy : ∀ {β : ℝ} (hβ : 1 ≤ β), ProfileResidualStability hβ

theorem EnvelopeIdentificationPack.gaussian_minorant
    (pack : EnvelopeIdentificationPack) {α : ℝ} (hα : 0 < α) :
    Nonempty (MinorantAt α) :=
  gaussian_minorant_of_ownSide_couplings
    (fun _ _ => envelopeCoupling true) (fun _ _ => envelopeCoupling false)
    (fun β hβ v w => pack.jets hβ v w)
    (fun β hβ v w hv => (pack.accuracy hβ).transfer v w hv) hα

theorem MatrixRowEnclosureBridge.under_schur (h : MatrixRowEnclosureBridge)
    (i : Fin 20) :
    |finiteJetsToVec certifiedComparator₁ i - columnMassInterpDirection i| <
        (1 : ℝ) / 10 ^ 5 ∧
      |finiteJetsToVec certifiedComparator₂ i - columnMassInterpDirection i| <
        (1 : ℝ) / 10 ^ 5 := by
  obtain ⟨h1, h2⟩ := h.comparator_close i
  exact ⟨lt_trans h1 (by norm_num), lt_trans h2 (by norm_num)⟩

/-- Envelope pack from finite-row bridge, jet identification, and residual stability. -/
theorem EnvelopeIdentificationPack.mk'
    (finiteRows : MatrixRowEnclosureBridge)
    (jets :
      ∀ {β : ℝ} (hβ : 1 ≤ β) (v w : FiniteJets × TailJets),
        MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
            (minorantZ β hβ) ↔
          ((envelopeCoupling true).toJetBlocks true).Equations v ∧
            ((envelopeCoupling false).toJetBlocks false).Equations w)
    (accuracy : ∀ {β : ℝ} (hβ : 1 ≤ β), ProfileResidualStability hβ) :
    EnvelopeIdentificationPack :=
  ⟨finiteRows, jets, accuracy⟩

end Hyperu.Minorant
