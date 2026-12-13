module

public import Hyperu.Minorant.AccuracyBudget
public import Hyperu.Minorant.CurvatureTransfer
public import Hyperu.Minorant.PsiBounds

@[expose] public section

/-!
# Profile-accuracy interface for Schur solutions.

`ProfileAccuracy.of_region_curvature` reduces the numeric thresholds to the
certified exterior budgets. This file records the curvature hypotheses at shell
zeros that feed those budgets, and the comparison of the certified Ψ envelopes
with the Schur constants used by `LargeBlockInput`.
-/

namespace Hyperu.Minorant
open SignCertificate

/-- Curvature hypotheses on the two exterior regions, stated with the certified
budgets rather than the numeric thresholds. -/
structure ExteriorCurvature (p : CoefficientPair) (z : ℝ) : Prop where
  middle : ∀ t ∈ Set.Icc 14.5 23,
    -2 * exteriorBudget 3 ≤ iteratedDeriv 2 (lowerDefect p z) t ∧
    -2 * exteriorBudget 3 ≤ iteratedDeriv 2 (upperDefect p) t
  far : ∀ t ∈ Set.Ici 23,
    -2 * exteriorBudget 4 ≤ iteratedDeriv 2 (lowerDefect p z) t ∧
    -2 * exteriorBudget 4 ≤ iteratedDeriv 2 (upperDefect p) t

/-- Cell Taylor hypotheses for `ProfileAccuracy.of_region_curvature`. -/
def CellEnvelopeHypotheses {α : ℝ} (hα : 1 ≤ α) (p : CoefficientPair) : Prop :=
  ∀ (m : ℕ) Y, (m, Y) ∈ cells → ∀ y, Y.holds y → ∀ t ∈ Set.Icc 0 1, y * t ≠ 0 →
    ∃ T₁ T₂ q₁ q₂,
      CellPolynomials (gaussianParameters hα) (minorantZ α hα) m Y t T₁ T₂ ∧
        |jetQuot (J1 p) m (m + y * t) - q₁| ≤ nodeBudget (cellStep m Y) ∧
        |jetQuot (J2 p) m (m + y * t) - q₂| ≤ nodeBudget (cellStep m Y) ∧
        |q₁ - T₁| ≤ upper (trem m Y) ∧ |q₂ - T₂| ≤ upper (trem m Y)

theorem ProfileAccuracy.of_cell_and_exterior {α : ℝ} {hα : 1 ≤ α} {p : CoefficientPair}
    (finite : CellEnvelopeHypotheses hα p)
    (ext : ExteriorCurvature p (minorantZ α hα)) : ProfileAccuracy hα p :=
  ProfileAccuracy.of_region_curvature finite ext.middle ext.far

/-- Once the defects obey the certified budgets and the cells are enclosed, the
regional sign estimates follow. -/
theorem regionEstimates_of_cell_and_exterior {α : ℝ} {hα : 1 ≤ α} {p : CoefficientPair}
    (finite : CellEnvelopeHypotheses hα p)
    (ext : ExteriorCurvature p (minorantZ α hα)) :
    RegionEstimates p (minorantZ α hα) :=
  (ProfileAccuracy.of_cell_and_exterior finite ext).regionEstimates

/-- Shell-zero curvature transfer into a second-derivative lower bound. -/
theorem exterior_from_shell_bounds (p : CoefficientPair) (z : ℝ)
    (hmid : ∀ t ∈ Set.Icc 14.5 23,
      -2 * exteriorBudget 3 ≤ iteratedDeriv 2 (lowerDefect p z) t ∧
      -2 * exteriorBudget 3 ≤ iteratedDeriv 2 (upperDefect p) t)
    (hfar : ∀ t ∈ Set.Ici 23,
      -2 * exteriorBudget 4 ≤ iteratedDeriv 2 (lowerDefect p z) t ∧
      -2 * exteriorBudget 4 ≤ iteratedDeriv 2 (upperDefect p) t) :
    ExteriorCurvature p z :=
  ⟨hmid, hfar⟩

/-- Certified Ψ envelopes sit under the Schur constants used by every signed block. -/
theorem certified_psi_under_schur :
    (psiFW.hi : ℝ) / scale < schurB ∧
      (psiTW.hi : ℝ) / scale < schurDelta ∧
      (repBound.hi : ℝ) / scale < schurBeta ∧
      (1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1) < schurBeta :=
  ⟨psi_fW_lt_schurB, psi_TW_lt_schurDelta, repBound_lt_schurBeta, ownSide_lt_schurBeta⟩

/-- Packaging: certified envelope norms produce a valid signed Schur block. -/
theorem jetBlocks_bounds_of_psi (plus : Bool)
    (B : TailJets →L[ℝ] FiniteJets) (C : FiniteJets →L[ℝ] TailJets)
    (D : TailJets →L[ℝ] TailJets)
    (hB : ‖B‖ ≤ (psiFW.hi : ℝ) / scale)
    (hC : ‖C‖ ≤ (repBound.hi : ℝ) / scale)
    (hD : ‖D‖ ≤ (psiTW.hi : ℝ) / scale) :
    (jetBlocksOfCoupling plus (SignedTailCoupling.of_psi_bounds plus B C D hB hC hD)).Bounds plus :=
  certifiedBlock_of_psi_coupling plus _

end Hyperu.Minorant
