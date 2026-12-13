module

public import Hyperu.Minorant.BlockAssembly
public import Hyperu.Minorant.FiniteJets

@[expose] public section

/-!
# Identification of Fourier jets with the certified Schur system

Proposition~\ref{prop:infinite} is an operator system on $\ell^1(\mathscr{N}\times\{0,1\})$
and $\ell^1(T\times\{0,1\})$. On the finite block, `JetBlocks.Equations` uses the
certified resolvent `L_\varepsilon=(I-\varepsilon R)^{-1}`; this file shows that
the latter is exactly inversion of `jetMatrix` on the picked certificate matrix.

The remaining analytic step is `SpectralJetIdentification`: the concrete Fourier
columns constructed in `SpectralInput` and `Columns` induce the same rows as
those matrices on the coefficient lists produced by `restoreNodes`.
-/

open scoped Matrix

namespace Hyperu.Minorant

/-! ### Resolvent ↔ matrix form of the finite block. -/

noncomputable def certifiedShiftedMatrix (plus : Bool) : Matrix (Fin 20) (Fin 20) ℝ :=
  picked (shiftedBox plus)

lemma certifiedResolvent_left (plus : Bool) (y : FiniteJets) :
    jetMatrix (certifiedShiftedMatrix plus) (certifiedResolventLM plus y) = y := by
  dsimp [certifiedResolventLM, certifiedShiftedMatrix]
  have h := Classical.choose_spec (finite_resolvent_of_entries plus (picked_in (shiftedBox plus)))
  simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun h.1 y

lemma certifiedResolvent_right (plus : Bool) (x : FiniteJets) :
    certifiedResolventLM plus (jetMatrix (certifiedShiftedMatrix plus) x) = x := by
  dsimp [certifiedResolventLM, certifiedShiftedMatrix]
  have h := Classical.choose_spec (finite_resolvent_of_entries plus (picked_in (shiftedBox plus)))
  simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun h.2.1 x

theorem jetBlock_equations_iff_matrix (plus : Bool) (K : JetBlocks) (u : FiniteJets) (w : TailJets)
    (hL : K.L = certifiedResolventLM plus) :
    K.Equations ⟨u, w⟩ ↔
      (jetMatrix (certifiedShiftedMatrix plus) u = K.r + K.B w ∧
        w = K.s + K.C u + K.D w) := by
  dsimp only [JetBlocks.Equations]
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [hL] at h₁
    refine ⟨?_, h₂⟩
    simpa [h₁] using certifiedResolvent_left plus (K.r + K.B w)
  · rintro ⟨h₁, h₂⟩
    rw [hL]
    exact ⟨by rw [← certifiedResolvent_right plus u, h₁], h₂⟩

def certifiedMatrixEquations (plus : Bool) (u : FiniteJets) (w : TailJets) : Prop :=
  jetMatrix (certifiedShiftedMatrix plus) u =
      (certifiedSignedBlock plus).r + (certifiedSignedBlock plus).B w ∧
    w = (certifiedSignedBlock plus).s +
      (certifiedSignedBlock plus).C u + (certifiedSignedBlock plus).D w

theorem certifiedSigned_equations_iff_matrix (plus : Bool) (u : FiniteJets) (w : TailJets) :
    (certifiedSignedBlock plus).Equations ⟨u, w⟩ ↔ certifiedMatrixEquations plus u w :=
  jetBlock_equations_iff_matrix plus (certifiedSignedBlock plus) u w rfl

theorem certifiedMatrixEquations_zero_coupling (plus : Bool) (u : FiniteJets) (w : TailJets) :
    certifiedMatrixEquations plus u w ↔
      (jetMatrix (certifiedShiftedMatrix plus) u = omittedFiniteForcing ∧
        w = omittedTailForcing) := by
  dsimp [certifiedMatrixEquations, certifiedSignedBlock, jetBlocksOfCoupling, signedZeroCoupling]
  simp [ContinuousLinearMap.coe_zero', Pi.zero_apply, omittedTailForcing, add_zero, zero_add]

theorem certifiedPair_equations_iff_matrix (v w : FiniteJets × TailJets) :
    ((certifiedSignedBlock true).Equations v ∧
      (certifiedSignedBlock false).Equations w) ↔
      (certifiedMatrixEquations true v.1 v.2 ∧
        certifiedMatrixEquations false w.1 w.2) := by
  constructor
  · rintro ⟨hv, hw⟩
    exact ⟨certifiedSigned_equations_iff_matrix true v.1 v.2 |>.mp hv,
      certifiedSigned_equations_iff_matrix false w.1 w.2 |>.mp hw⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨certifiedSigned_equations_iff_matrix true v.1 v.2 |>.mpr h₁,
      certifiedSigned_equations_iff_matrix false w.1 w.2 |>.mpr h₂⟩

/-! ### Signed decomposition of `restoreNodes` (Appendix C averaging). -/

theorem nodeVectors_restoreNodes_fst (a₁ a₂ : FiniteJets) (v w : FiniteJets × TailJets) :
    (nodeVectors (restoreNodes a₁ a₂ v w).1).1 = a₁ + (1 / 2 : ℝ) • (v.1 + w.1) := by
  dsimp [restoreNodes]
  simp [nodeVectors_jetsToNodes]

theorem nodeVectors_restoreNodes_fst_tail (a₁ a₂ : FiniteJets) (v w : FiniteJets × TailJets) :
    (nodeVectors (restoreNodes a₁ a₂ v w).1).2 = (1 / 2 : ℝ) • (v.2 + w.2) := by
  dsimp [restoreNodes]
  simp [nodeVectors_jetsToNodes]

theorem nodeVectors_restoreNodes_snd (a₁ a₂ : FiniteJets) (v w : FiniteJets × TailJets) :
    (nodeVectors (restoreNodes a₁ a₂ v w).2).1 = a₂ + (1 / 2 : ℝ) • (v.1 - w.1) := by
  dsimp [restoreNodes]
  simp [nodeVectors_jetsToNodes]

theorem nodeVectors_restoreNodes_snd_tail (a₁ a₂ : FiniteJets) (v w : FiniteJets × TailJets) :
    (nodeVectors (restoreNodes a₁ a₂ v w).2).2 = (1 / 2 : ℝ) • (v.2 - w.2) := by
  dsimp [restoreNodes]
  simp [nodeVectors_jetsToNodes]

theorem signed_finite_recovery (a₁ a₂ : FiniteJets) (v w : FiniteJets × TailJets) :
    v.1 =
      (nodeVectors (restoreNodes a₁ a₂ v w).1).1 + (nodeVectors (restoreNodes a₁ a₂ v w).2).1
        - a₁ - a₂ := by
  rw [nodeVectors_restoreNodes_fst, nodeVectors_restoreNodes_snd]
  module

theorem signed_tail_recovery (a₁ a₂ : FiniteJets) (v w : FiniteJets × TailJets) :
    v.2 = (nodeVectors (restoreNodes a₁ a₂ v w).1).2 + (nodeVectors (restoreNodes a₁ a₂ v w).2).2 := by
  rw [nodeVectors_restoreNodes_fst_tail, nodeVectors_restoreNodes_snd_tail]
  module

theorem restoreNodes_finite_residual₁ (a₁ a₂ : FiniteJets) (v w : FiniteJets × TailJets) :
    (nodeVectors (restoreNodes a₁ a₂ v w).1).1 - a₁ = (1 / 2 : ℝ) • (v.1 + w.1) := by
  rw [nodeVectors_restoreNodes_fst, add_sub_cancel_left]

theorem restoreNodes_finite_residual₂ (a₁ a₂ : FiniteJets) (v w : FiniteJets × TailJets) :
    (nodeVectors (restoreNodes a₁ a₂ v w).2).1 - a₂ = (1 / 2 : ℝ) • (v.1 - w.1) := by
  rw [nodeVectors_restoreNodes_snd, add_sub_cancel_left]

theorem restoreNodes_tail_average (a₁ a₂ : FiniteJets) (v w : FiniteJets × TailJets) :
    (nodeVectors (restoreNodes a₁ a₂ v w).1).2 = (1 / 2 : ℝ) • (v.2 + w.2) ∧
      (nodeVectors (restoreNodes a₁ a₂ v w).2).2 = (1 / 2 : ℝ) • (v.2 - w.2) :=
  ⟨nodeVectors_restoreNodes_fst_tail _ _ _ _, nodeVectors_restoreNodes_snd_tail _ _ _ _⟩

/-! ### The analytic identification predicate and its assembly interface. -/

/-- Exact Appendix~C identification: Fourier jets of `restoreNodes a₁ a₂ v w` are
equivalent to the certified Schur system at both signs. -/
structure SpectralJetIdentification (α : ℝ) (hα : 1 ≤ α) : Prop where
  jets :
    ∀ v w,
      MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w) (minorantZ α hα) ↔
        ((certifiedSignedBlock true).Equations v ∧
          (certifiedSignedBlock false).Equations w)

theorem spectral_jets_matrix_form {α : ℝ} {hα : 1 ≤ α}
    (h : SpectralJetIdentification α hα) (v w : FiniteJets × TailJets) :
    MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w) (minorantZ α hα) ↔
      (certifiedMatrixEquations true v.1 v.2 ∧
        certifiedMatrixEquations false w.1 w.2) := by
  exact (h.jets v w).trans (certifiedPair_equations_iff_matrix v w)

/-- Reduced verification target: check the matrix rows from Lemma~\ref{lem:spectral-cols}
against `jetMatrix (certifiedShiftedMatrix _)`. -/
theorem SpectralJetIdentification.of_matrix_columns (α : ℝ) (hα : 1 ≤ α)
    (finite :
      ∀ v w,
        MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w) (minorantZ α hα) ↔
          (certifiedMatrixEquations true v.1 v.2 ∧
            certifiedMatrixEquations false w.1 w.2)) :
    SpectralJetIdentification α hα :=
  ⟨fun v w => (finite v w).trans (certifiedPair_equations_iff_matrix v w).symm⟩

/-! ### Certified pack consequences once `SpectralJetIdentification` is available. -/

theorem prop_infinite_certified_jets {α : ℝ} {hα : 1 ≤ α}
    (ident : SpectralJetIdentification α hα) :
    ∃! q : (FiniteJets × TailJets) × (FiniteJets × TailJets),
      MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ q.1 q.2) (minorantZ α hα) :=
  prop_infinite_of_jet_equations (minorantZ α hα) (certifiedSignedBlock true)
    (certifiedSignedBlock false) certifiedComparator₁ certifiedComparator₂
    (certifiedSignedBlock_bounds true) (certifiedSignedBlock_bounds false) ident.jets

theorem prop_infinite_certified {α : ℝ} {hα : 1 ≤ α}
    (ident : SpectralJetIdentification α hα) :
    ∃ p : CoefficientPair,
      MatchesJets p (minorantZ α hα) ∧ (∀ t, MatchesJets t (minorantZ α hα) → t = p) ∧
        ‖(nodeVectors p.1).1 - certifiedComparator₁‖ < 1 / 10 ^ 5 ∧
        ‖(nodeVectors p.1).2‖ < 3 / 10 ^ 9 ∧
        ‖(nodeVectors p.2).1 - certifiedComparator₂‖ < 1 / 10 ^ 5 ∧
        ‖(nodeVectors p.2).2‖ < 3 / 10 ^ 9 :=
  prop_infinite (minorantZ α hα) (certifiedSignedBlock true) (certifiedSignedBlock false)
    certifiedComparator₁ certifiedComparator₂ (certifiedSignedBlock_bounds true)
    (certifiedSignedBlock_bounds false) ident.jets

end Hyperu.Minorant