module

public import Hyperu.Minorant.ProfileDischarge
public import Hyperu.Minorant.JetNodalBridge
public import Hyperu.Minorant.CurvatureTransfer

@[expose] public section

/-!
# Residual-ball Lipschitz for profile accuracy.

If the comparator jets sit within half the node budget of the certified
Bernstein polynomials, and residual changes of Schur size move the jets by at
most another half-budget, the full residual ball inherits ordinary proximity.
-/

open Set
open Hyperu.Minorant.SignCertificate

namespace Hyperu.Minorant

/-- Half-budget ordinary proximity at the comparator. -/
def OrdinaryJetProximityHalf {α : ℝ} (hα : 1 ≤ α) (p : CoefficientPair) : Prop :=
  ∀ (m : ℕ) Y, (m, Y) ∈ cells → ordinaryCell m Y →
    ∀ y, Y.holds y → ∀ t ∈ Icc 0 1, y * t ≠ 0 →
      |jetQuot (J1 p) m (m + y * t) -
          certifiedT1 (minorantZ α hα) m Y (gaussianParameters hα) t| ≤
        nodeBudget (cellStep m Y) / 2 ∧
      |jetQuot (J2 p) m (m + y * t) -
          certifiedT2 m Y (gaussianParameters hα) t| ≤
        nodeBudget (cellStep m Y) / 2

/-- Uniform half-budget modulus under residual changes. -/
def OrdinaryProximityModulus {α : ℝ} (_hα : 1 ≤ α) : Prop :=
  ∀ (v w : FiniteJets × TailJets), schurResidualBound v w →
    ∀ (m : ℕ) Y, (m, Y) ∈ cells →
      ordinaryCell m Y →
        ∀ y, Y.holds y → ∀ t ∈ Icc 0 1, y * t ≠ 0 →
          |jetQuot (J1 (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)) m
                (m + y * t) -
              jetQuot (J1 comparatorPair) m (m + y * t)| ≤
            nodeBudget (cellStep m Y) / 2 ∧
          |jetQuot (J2 (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)) m
                (m + y * t) -
              jetQuot (J2 comparatorPair) m (m + y * t)| ≤
            nodeBudget (cellStep m Y) / 2

/-- Comparator half-proximity plus residual modulus yields the ordinary ball. -/
theorem OrdinaryJetProximityBall.of_modulus {α : ℝ} {hα : 1 ≤ α}
    (prox0 : OrdinaryJetProximityHalf hα comparatorPair)
    (mod : OrdinaryProximityModulus hα) :
    OrdinaryJetProximityBall hα := by
  intro v w hv m Y hrow hord y hy t ht hv0
  obtain ⟨h1, h2⟩ := prox0 m Y hrow hord y hy t ht hv0
  obtain ⟨d1, d2⟩ := mod v w hv m Y hrow hord y hy t ht hv0
  constructor
  · have htri :=
      abs_sub_le
        (jetQuot (J1 (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)) m
          (m + y * t))
        (jetQuot (J1 comparatorPair) m (m + y * t))
        (certifiedT1 (minorantZ α hα) m Y (gaussianParameters hα) t)
    refine htri.trans ?_
    have hsum := add_le_add d1 h1
    have hbud : nodeBudget (cellStep m Y) / 2 + nodeBudget (cellStep m Y) / 2 =
        nodeBudget (cellStep m Y) := by ring
    exact hsum.trans (le_of_eq hbud)
  · have htri :=
      abs_sub_le
        (jetQuot (J2 (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)) m
          (m + y * t))
        (jetQuot (J2 comparatorPair) m (m + y * t))
        (certifiedT2 m Y (gaussianParameters hα) t)
    refine htri.trans ?_
    have hsum := add_le_add d2 h2
    have hbud : nodeBudget (cellStep m Y) / 2 + nodeBudget (cellStep m Y) / 2 =
        nodeBudget (cellStep m Y) := by ring
    exact hsum.trans (le_of_eq hbud)

end Hyperu.Minorant
