module

public import Hyperu.Minorant.AccuracyBudget
public import Hyperu.Minorant.Assembly
public import Hyperu.Minorant.BlockAssembly
public import Hyperu.Minorant.Interpolation
public import Hyperu.Minorant.JetIdentification

@[expose] public section

/-!
# Assembly of the sharp planar Gaussian minorant

This is the final normalization step of Appendix C. The remaining analytic input
is existence of coefficient lists with the stated interpolation and sign bounds.
-/

namespace Hyperu.Minorant

/-- Normalize the actual infinite Fourier pair after the regional estimates
have supplied its global signs. -/
noncomputable def minorantOfLarge {α : ℝ} (hα : 1 ≤ α) (p : CoefficientPair)
    (hj : MatchesJets p (minorantZ α hα)) (he : RegionEstimates p (minorantZ α hα)) :
    MinorantAt α :=
  Assembly.minorantOfLarge hα p hj (fun _ hs => j1_le_gz hj he hs) (fun _ hs => j2_nonneg hj he hs)

/-- Reciprocal-temperature reduction of the remaining coefficient existence
statement. It is not an unconditional existence theorem. -/
theorem gaussian_minorant_of_profiles
    (h : ∀ (α : ℝ) (hα : 1 ≤ α), ∃ p : CoefficientPair,
      MatchesJets p (minorantZ α hα) ∧ RegionEstimates p (minorantZ α hα))
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) := by
  apply minorant_reduction _ hα
  intro β hβ
  obtain ⟨p,hj,he⟩ := h β hβ
  exact ⟨minorantOfLarge hβ p hj he⟩

/-- Interface between the numerical/spectral estimates and the finished
interpolation, sign and normalization steps. It asks for no minorant, global
signs or solution of the node equations. The last field is uniform over the
finite and tail errors allowed by the Schur estimates. -/
structure LargeBlockInput {α : ℝ} (hα : 1 ≤ α) where
  plus : JetBlocks
  minus : JetBlocks
  a₁ : FiniteJets
  a₂ : FiniteJets
  hplus : plus.Bounds true
  hminus : minus.Bounds false
  jets : ∀ v w, MatchesJets (restoreNodes a₁ a₂ v w) (minorantZ α hα) ↔
    plus.Equations v ∧ minus.Equations w
  accuracy : ∀ v w : FiniteJets × TailJets,
    (∀ ε : ℝ, |ε| = 1 →
      ‖(1/2 : ℝ) • (v.1 + ε • w.1)‖ < 1 / 10^5 ∧
      ‖(1/2 : ℝ) • (v.2 + ε • w.2)‖ < 3 / 10^9) →
    ProfileAccuracy hα (restoreNodes a₁ a₂ v w)

/-- Certified Schur pack plus spectral identification and profile accuracy. -/
noncomputable def LargeBlockInput.of_identification {α : ℝ} {hα : 1 ≤ α}
    (ident : SpectralJetIdentification α hα)
    (accuracy : ∀ v w : FiniteJets × TailJets,
      (∀ ε : ℝ, |ε| = 1 →
        ‖(1 / 2 : ℝ) • (v.1 + ε • w.1)‖ < 1 / 10 ^ 5 ∧
          ‖(1 / 2 : ℝ) • (v.2 + ε • w.2)‖ < 3 / 10 ^ 9) →
      ProfileAccuracy hα (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)) :
    LargeBlockInput hα :=
  { plus := certifiedSignedBlock true
    minus := certifiedSignedBlock false
    a₁ := certifiedComparator₁
    a₂ := certifiedComparator₂
    hplus := certifiedSignedBlock_bounds true
    hminus := certifiedSignedBlock_bounds false
    jets := ident.jets
    accuracy := accuracy }

noncomputable def LargeBlockInput.of_certified_pack {α : ℝ} {hα : 1 ≤ α}
    (pack : CertifiedBlockPack)
    (jets :
      ∀ v w, MatchesJets (restoreNodes pack.a₁ pack.a₂ v w) (minorantZ α hα) ↔
        pack.plus.Equations v ∧ pack.minus.Equations w)
    (accuracy : ∀ v w : FiniteJets × TailJets,
      (∀ ε : ℝ, |ε| = 1 →
        ‖(1 / 2 : ℝ) • (v.1 + ε • w.1)‖ < 1 / 10 ^ 5 ∧
          ‖(1 / 2 : ℝ) • (v.2 + ε • w.2)‖ < 3 / 10 ^ 9) →
      ProfileAccuracy hα (restoreNodes pack.a₁ pack.a₂ v w)) : LargeBlockInput hα :=
  { plus := pack.plus
    minus := pack.minus
    a₁ := pack.a₁
    a₂ := pack.a₂
    hplus := pack.hplus
    hminus := pack.hminus
    jets := jets
    accuracy := accuracy }

noncomputable def largeBlockInput_certified {α : ℝ} {hα : 1 ≤ α}
    (ident : SpectralJetIdentification α hα)
    (accuracy : ∀ v w : FiniteJets × TailJets,
      (∀ ε : ℝ, |ε| = 1 →
        ‖(1 / 2 : ℝ) • (v.1 + ε • w.1)‖ < 1 / 10 ^ 5 ∧
          ‖(1 / 2 : ℝ) • (v.2 + ε • w.2)‖ < 3 / 10 ^ 9) →
      ProfileAccuracy hα (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)) :
    LargeBlockInput hα :=
  LargeBlockInput.of_identification ident accuracy

theorem LargeBlockInput.exists_profiles {α : ℝ} {hα : 1 ≤ α} (d : LargeBlockInput hα) :
    ∃ p : CoefficientPair, MatchesJets p (minorantZ α hα) ∧ RegionEstimates p (minorantZ α hα) := by
  obtain ⟨⟨v,w⟩,hj,_⟩ := prop_infinite_of_jet_equations _ _ _ _ _ d.hplus d.hminus d.jets
  obtain ⟨hv,hw⟩ := (d.jets v w).mp hj
  exact ⟨_,hj,(d.accuracy v w (prop_infinite_errors _ _ d.hplus d.hminus hv hw)).regionEstimates⟩

/-- Conditional only on the identification and estimates for the concrete
Fourier columns. In particular all fourteen finite comparison rows, the tail
comparison and the reciprocal-temperature reduction are discharged here. -/
theorem gaussian_minorant_of_block_inputs
    (d : ∀ (β : ℝ) (hβ : 1 ≤ β), Nonempty (LargeBlockInput hβ))
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  gaussian_minorant_of_profiles (fun β hβ => (d β hβ).elim LargeBlockInput.exists_profiles) hα

theorem gaussian_minorant_of_spectral_data
    (ident : ∀ (β : ℝ) (hβ : 1 ≤ β), SpectralJetIdentification β hβ)
    (accuracy :
      ∀ (β : ℝ) (hβ : 1 ≤ β) (v w : FiniteJets × TailJets),
        (∀ ε : ℝ, |ε| = 1 →
          ‖(1 / 2 : ℝ) • (v.1 + ε • w.1)‖ < 1 / 10 ^ 5 ∧
            ‖(1 / 2 : ℝ) • (v.2 + ε • w.2)‖ < 3 / 10 ^ 9) →
        ProfileAccuracy hβ (restoreNodes certifiedComparator₁ certifiedComparator₂ v w))
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  gaussian_minorant_of_block_inputs
    (fun β hβ => ⟨largeBlockInput_certified (ident β hβ) (accuracy β hβ)⟩) hα

/-- Public name for Theorem~\ref{thm:minorant} at $\alpha \geqslant 1$ after
reduction. Unconditionality is exactly existence of `LargeBlockInput` at every
$\beta \geqslant 1$. Preferred discharge paths:
* `gaussian_minorant_of_density` (`TrueFourierId`): `DensityColumnJetBound` +
  `PsiFinite_le_psiFW`, true-Fourier identification, and
  `ProfileResidualStability`;
* `gaussian_minorant_of_bridges`: discrete `uniformBGainMax ≤ psiFW/scale`
  (strictly harder, since that gain still carries the `j = 0` atom). -/
theorem gaussian_minorant
    (largeBlockInput : ∀ (β : ℝ) (hβ : 1 ≤ β), Nonempty (LargeBlockInput hβ))
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  gaussian_minorant_of_block_inputs largeBlockInput hα

end Hyperu.Minorant