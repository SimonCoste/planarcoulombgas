module

public import Hyperu.Minorant.OwnSideOperator
public import Hyperu.Minorant.OppositeSideOperator
public import Hyperu.Minorant.PsiBracket
public import Hyperu.Minorant.ProfileInterface
public import Hyperu.Minorant.Theorem

@[expose] public section

/-!
# Fourier couplings dominated by the certified Ψ envelopes.

The opposite-side operators `B` and `D` are not yet identified with the concrete
Fourier columns. The own-side map `C` is available as `ownSideOperator` with the
analytic gain of Lemma~\ref{lem:cert}(3). This file records the norm interface:
any operators whose norms sit under the certified envelopes produce a valid Schur
pack, and the assembly theorems of Theorem C.1 apply once identification and
profile accuracy are supplied for that pack.
-/

namespace Hyperu.Minorant

/-- A coupling whose norms are those of Lemma~\ref{lem:cert}(3), with the
interval-arithmetic own-side ceiling `repBound`. -/
structure PsiBoundedCoupling (plus : Bool) where
  B : TailJets →L[ℝ] FiniteJets
  C : FiniteJets →L[ℝ] TailJets
  D : TailJets →L[ℝ] TailJets
  hB : ‖B‖ ≤ (psiFW.hi : ℝ) / scale
  hC : ‖C‖ ≤ (repBound.hi : ℝ) / scale
  hD : ‖D‖ ≤ (psiTW.hi : ℝ) / scale

noncomputable def PsiBoundedCoupling.toSigned (plus : Bool) (κ : PsiBoundedCoupling plus) :
    SignedTailCoupling plus :=
  SignedTailCoupling.of_psi_bounds plus κ.B κ.C κ.D κ.hB κ.hC κ.hD

noncomputable def PsiBoundedCoupling.toJetBlocks (plus : Bool) (κ : PsiBoundedCoupling plus) :
    JetBlocks :=
  jetBlocksOfCoupling plus (κ.toSigned plus)

theorem PsiBoundedCoupling.bounds (plus : Bool) (κ : PsiBoundedCoupling plus) :
    (κ.toJetBlocks plus).Bounds plus :=
  jetBlocks_bounds_of_psi plus κ.B κ.C κ.D κ.hB κ.hC κ.hD

/-- Coupling with Ψ envelopes on `B`,`D` and the analytic own-side gain on `C`. -/
structure OwnSideEnvelopeCoupling (plus : Bool) where
  B : TailJets →L[ℝ] FiniteJets
  C : FiniteJets →L[ℝ] TailJets
  D : TailJets →L[ℝ] TailJets
  hB : ‖B‖ ≤ (psiFW.hi : ℝ) / scale
  hC : ‖C‖ ≤ ownSideGain
  hD : ‖D‖ ≤ (psiTW.hi : ℝ) / scale

noncomputable def OwnSideEnvelopeCoupling.toSigned (plus : Bool)
    (κ : OwnSideEnvelopeCoupling plus) : SignedTailCoupling plus :=
  SignedTailCoupling.of_ownSide_and_psi plus κ.B κ.C κ.D κ.hB κ.hC κ.hD

noncomputable def OwnSideEnvelopeCoupling.toJetBlocks (plus : Bool)
    (κ : OwnSideEnvelopeCoupling plus) : JetBlocks :=
  jetBlocksOfCoupling plus (κ.toSigned plus)

theorem OwnSideEnvelopeCoupling.bounds (plus : Bool) (κ : OwnSideEnvelopeCoupling plus) :
    (κ.toJetBlocks plus).Bounds plus :=
  jetBlocks_of_ownSide_psi plus κ.B κ.C κ.D κ.hB κ.hC κ.hD

/-- Concrete own-side `C` with vanishing opposite-side blocks. -/
noncomputable def ownSideOnlyCoupling (plus : Bool) : OwnSideEnvelopeCoupling plus where
  B := 0
  C := ownSideOperator
  D := 0
  hB := by
    simpa [norm_zero] using
      div_nonneg (by exact_mod_cast (jetEnvSum_hi_nonneg fNodes hSmall hLarge wCols false))
        (by exact_mod_cast scale_pos.le)
  hC := ownSideOperator_norm_le
  hD := by
    simpa [norm_zero] using
      div_nonneg (by exact_mod_cast (jetEnvSum_hi_nonneg t0Nodes hSmall hSmall wCols true))
        (by exact_mod_cast scale_pos.le)

theorem ownSideOnlyCoupling_bounds (plus : Bool) :
    ((ownSideOnlyCoupling plus).toJetBlocks plus).Bounds plus :=
  (ownSideOnlyCoupling plus).bounds plus

/-- Schur pack from a pair of Ψ-bounded couplings. -/
noncomputable def CertifiedBlockPack.of_psi
    (plus : PsiBoundedCoupling true) (minus : PsiBoundedCoupling false) :
    CertifiedBlockPack where
  plus := plus.toJetBlocks true
  minus := minus.toJetBlocks false
  a₁ := certifiedComparator₁
  a₂ := certifiedComparator₂
  hplus := plus.bounds true
  hminus := minus.bounds false

/-- Schur pack from own-side envelope couplings. -/
noncomputable def CertifiedBlockPack.of_ownSide
    (plus : OwnSideEnvelopeCoupling true) (minus : OwnSideEnvelopeCoupling false) :
    CertifiedBlockPack where
  plus := plus.toJetBlocks true
  minus := minus.toJetBlocks false
  a₁ := certifiedComparator₁
  a₂ := certifiedComparator₂
  hplus := plus.bounds true
  hminus := minus.bounds false

/-- Schur pack using the concrete own-side operator on both signs. -/
noncomputable def certifiedBlockPack_ownSide : CertifiedBlockPack :=
  CertifiedBlockPack.of_ownSide (ownSideOnlyCoupling true) (ownSideOnlyCoupling false)

/-- Full envelope coupling: opposite-side `B`,`D` with own-side `C`. -/
noncomputable def envelopeCoupling (plus : Bool) : OwnSideEnvelopeCoupling plus where
  B := oppositeSideOperatorB
  C := ownSideOperator
  D := oppositeSideOperatorD
  hB := oppositeSideOperatorB_admissible
  hC := ownSideOperator_norm_le
  hD := oppositeSideOperatorD_admissible

theorem envelopeCoupling_bounds (plus : Bool) :
    ((envelopeCoupling plus).toJetBlocks plus).Bounds plus :=
  (envelopeCoupling plus).bounds plus

/-- Schur pack with all three envelope operators realized. -/
noncomputable def certifiedBlockPack_envelope : CertifiedBlockPack :=
  CertifiedBlockPack.of_ownSide (envelopeCoupling true) (envelopeCoupling false)

/-- Theorem C.1 from Ψ-bounded couplings, spectral identification, and profile accuracy. -/
theorem gaussian_minorant_of_psi_couplings
    (plus : ∀ β : ℝ, 1 ≤ β → PsiBoundedCoupling true)
    (minus : ∀ β : ℝ, 1 ≤ β → PsiBoundedCoupling false)
    (ident : ∀ (β : ℝ) (hβ : 1 ≤ β),
      ∀ v w, MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
          (minorantZ β hβ) ↔
        ((plus β hβ).toJetBlocks true).Equations v ∧
          ((minus β hβ).toJetBlocks false).Equations w)
    (accuracy :
      ∀ (β : ℝ) (hβ : 1 ≤ β) (v w : FiniteJets × TailJets),
        (∀ ε : ℝ, |ε| = 1 →
          ‖(1 / 2 : ℝ) • (v.1 + ε • w.1)‖ < 1 / 10 ^ 5 ∧
            ‖(1 / 2 : ℝ) • (v.2 + ε • w.2)‖ < 3 / 10 ^ 9) →
        ProfileAccuracy hβ (restoreNodes certifiedComparator₁ certifiedComparator₂ v w))
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) := by
  refine gaussian_minorant_of_block_inputs ?_ hα
  intro β hβ
  exact ⟨LargeBlockInput.of_certified_pack (CertifiedBlockPack.of_psi (plus β hβ) (minus β hβ))
    (ident β hβ) (accuracy β hβ)⟩

/-- Theorem C.1 with the analytic own-side gain on `C`. -/
theorem gaussian_minorant_of_ownSide_couplings
    (plus : ∀ β : ℝ, 1 ≤ β → OwnSideEnvelopeCoupling true)
    (minus : ∀ β : ℝ, 1 ≤ β → OwnSideEnvelopeCoupling false)
    (ident : ∀ (β : ℝ) (hβ : 1 ≤ β),
      ∀ v w, MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
          (minorantZ β hβ) ↔
        ((plus β hβ).toJetBlocks true).Equations v ∧
          ((minus β hβ).toJetBlocks false).Equations w)
    (accuracy :
      ∀ (β : ℝ) (hβ : 1 ≤ β) (v w : FiniteJets × TailJets),
        (∀ ε : ℝ, |ε| = 1 →
          ‖(1 / 2 : ℝ) • (v.1 + ε • w.1)‖ < 1 / 10 ^ 5 ∧
            ‖(1 / 2 : ℝ) • (v.2 + ε • w.2)‖ < 3 / 10 ^ 9) →
        ProfileAccuracy hβ (restoreNodes certifiedComparator₁ certifiedComparator₂ v w))
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) := by
  refine gaussian_minorant_of_block_inputs ?_ hα
  intro β hβ
  exact ⟨LargeBlockInput.of_certified_pack
    (CertifiedBlockPack.of_ownSide (plus β hβ) (minus β hβ))
    (ident β hβ) (accuracy β hβ)⟩

/-- Schur equations for the envelope pack at a fixed sign. -/
def envelopeEquations (plus : Bool) (v : FiniteJets × TailJets) : Prop :=
  ((envelopeCoupling plus).toJetBlocks plus).Equations v

theorem envelopeEquations_iff_blocks (plus : Bool) (v : FiniteJets × TailJets) :
    envelopeEquations plus v ↔
      ((envelopeCoupling plus).toJetBlocks plus).Equations v :=
  Iff.rfl

/-- Uniqueness of the Schur solution for the envelope pack, once jet
identification is available. -/
theorem envelope_pack_unique_of_ident {α : ℝ} {hα : 1 ≤ α}
    (ident :
      ∀ v w, MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
          (minorantZ α hα) ↔
        envelopeEquations true v ∧ envelopeEquations false w) :
    ∃! q : (FiniteJets × TailJets) × (FiniteJets × TailJets),
      MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ q.1 q.2)
        (minorantZ α hα) :=
  prop_infinite_of_jet_equations (minorantZ α hα)
    ((envelopeCoupling true).toJetBlocks true)
    ((envelopeCoupling false).toJetBlocks false)
    certifiedComparator₁ certifiedComparator₂
    (envelopeCoupling_bounds true) (envelopeCoupling_bounds false) ident

end Hyperu.Minorant
