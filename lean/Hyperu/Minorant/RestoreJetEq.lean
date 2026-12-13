module

public import Hyperu.Minorant.FourierIdBridge
public import Hyperu.Minorant.JetIdentification
public import Hyperu.Minorant.NodalEquations

@[expose] public section

/-!
# Coefficient jets of `restoreNodes`.

The finite and tail coefficient jets of a restored pair are the certified
comparators plus the averaged Schur unknowns. Combined with the nodal
`MatchesJets` residuals, this is the algebraic half of the identification.
-/

open scoped FourierTransform

namespace Hyperu.Minorant

/-- Finite coefficient jet of the first restored side. -/
theorem restore_finiteCoeff₁ (v w : FiniteJets × TailJets) :
    finiteCoeffJet
        (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).1 =
      certifiedComparator₁ + (1 / 2 : ℝ) • (v.1 + w.1) := by
  rw [← nodeVectors_finiteCoeff]
  simpa using nodeVectors_restoreNodes_fst certifiedComparator₁ certifiedComparator₂ v w

/-- Finite coefficient jet of the second restored side. -/
theorem restore_finiteCoeff₂ (v w : FiniteJets × TailJets) :
    finiteCoeffJet
        (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).2 =
      certifiedComparator₂ + (1 / 2 : ℝ) • (v.1 - w.1) := by
  rw [← nodeVectors_finiteCoeff]
  simpa using nodeVectors_restoreNodes_snd certifiedComparator₁ certifiedComparator₂ v w

/-- Tail jet of the first restored side. -/
theorem restore_tail₁ (v w : FiniteJets × TailJets) :
    (nodeVectors
        (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).1).2 =
      (1 / 2 : ℝ) • (v.2 + w.2) :=
  nodeVectors_restoreNodes_fst_tail _ _ _ _

/-- Tail jet of the second restored side. -/
theorem restore_tail₂ (v w : FiniteJets × TailJets) :
    (nodeVectors
        (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).2).2 =
      (1 / 2 : ℝ) • (v.2 - w.2) :=
  nodeVectors_restoreNodes_snd_tail _ _ _ _

/-- Weighted finite profile of a restored side, at a finite node, in terms of
the comparator plus the averaged residual. -/
theorem restore_weightedFinite_value₁ (v w : FiniteJets × TailJets)
    (m : minorantNodes) :
    weightedFiniteProfile
        (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).1 m.val =
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * minorantQN m.val *
        ((certifiedComparator₁ + (1 / 2 : ℝ) • (v.1 + w.1)) (m, false)) := by
  have h := weightedFiniteProfile_value
    (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).1 m
  have hc := restore_finiteCoeff₁ v w
  have hc' :
      (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).1.c m =
        (certifiedComparator₁ + (1 / 2 : ℝ) • (v.1 + w.1)) (m, false) := by
    have := congrArg (fun f : FiniteJets => f (m, false)) hc
    simpa [finiteCoeffJet_c] using this
  rw [h, hc']

theorem restore_weightedFinite_value₂ (v w : FiniteJets × TailJets)
    (m : minorantNodes) :
    weightedFiniteProfile
        (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).2 m.val =
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * minorantQN m.val *
        ((certifiedComparator₂ + (1 / 2 : ℝ) • (v.1 - w.1)) (m, false)) := by
  have h := weightedFiniteProfile_value
    (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).2 m
  have hc := restore_finiteCoeff₂ v w
  have hc' :
      (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).2.c m =
        (certifiedComparator₂ + (1 / 2 : ℝ) • (v.1 - w.1)) (m, false) := by
    have := congrArg (fun f : FiniteJets => f (m, false)) hc
    simpa [finiteCoeffJet_c] using this
  rw [h, hc']

/-- Restored side-1 finite residual: Gaussian target minus weighted finite profile,
expressed through the comparator plus averaged Schur unknowns. -/
theorem restore_fourier_tail_residual₁ (v w : FiniteJets × TailJets) (z : ℝ)
    (hj : MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w) z)
    (m : minorantNodes) :
    tailProfile (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).1
        minorantC1 m.val +
      minorantJWeight m.val *
        (𝓕 (U2 (restoreNodes certifiedComparator₁ certifiedComparator₂ v w))
          (radiusPoint m.val)).re =
      minorantGz z m.val -
        Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * minorantQN m.val *
          ((certifiedComparator₁ + (1 / 2 : ℝ) • (v.1 + w.1)) (m, false)) := by
  have h := MatchesJets.fourier_tail_residual₁ _ z hj m
  rw [restore_weightedFinite_value₁] at h
  exact h

/-- Restored side-2 finite residual. -/
theorem restore_fourier_tail_residual₂ (v w : FiniteJets × TailJets) (z : ℝ)
    (hj : MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w) z)
    (m : minorantNodes) :
    tailProfile (restoreNodes certifiedComparator₁ certifiedComparator₂ v w).2
        minorantC2 m.val +
      minorantJWeight m.val *
        (𝓕 (U1 (restoreNodes certifiedComparator₁ certifiedComparator₂ v w))
          (radiusPoint m.val)).re =
      -(Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * minorantQN m.val *
        ((certifiedComparator₂ + (1 / 2 : ℝ) • (v.1 - w.1)) (m, false))) := by
  have h := MatchesJets.fourier_tail_residual₂ _ z hj m
  rw [restore_weightedFinite_value₂] at h
  exact h

end Hyperu.Minorant

