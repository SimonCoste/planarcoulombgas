module

public import Hyperu.Minorant.ComparatorProximity
public import Hyperu.Minorant.DeletedJet
public import Hyperu.Minorant.IdentificationPack
public import Hyperu.Minorant.J1FiniteHalf
public import Hyperu.Minorant.J2FiniteHalf

@[expose] public section

/-!
# Taylor proximity of the comparator jets.

With vanishing tails, the comparator profiles reduce to the finite atomic
ansatz `Ũ`. The deleted-jet quotients of `Jᵢ(comparatorPair)` are therefore the
same as those of `Ũ`, and the certified degree-20 Taylor polynomials bound the
remainder by `trem`.
-/

open Set
open Hyperu.Minorant.SignCertificate

namespace Hyperu.Minorant

/-- Comparator has vanishing tails. -/
theorem comparator_tails_zero :
    (nodeVectors comparatorPair.1).2 = (0 : TailJets) ∧
      (nodeVectors comparatorPair.2).2 = (0 : TailJets) :=
  ⟨comparatorPair_tail₁, comparatorPair_tail₂⟩

/-- Analytic obligation: the comparator deleted jets sit within `trem` of the
certified ordinary Taylor polynomials. -/
def ComparatorDeletedTaylor {α : ℝ} (hα : 1 ≤ α) : Prop :=
  ∀ (m : ℕ) Y, (m, Y) ∈ cells → ordinaryCell m Y →
    ∀ y, Y.holds y → ∀ t ∈ Icc 0 1, y * t ≠ 0 →
      |jetQuot (J1 comparatorPair) m (m + y * t) -
          certifiedT1 (minorantZ α hα) m Y (gaussianParameters hα) t| ≤
        upper (trem m Y) ∧
      |jetQuot (J2 comparatorPair) m (m + y * t) -
          certifiedT2 m Y (gaussianParameters hα) t| ≤
        upper (trem m Y)

theorem ComparatorJetNearTaylor.of_deleted {α : ℝ} {hα : 1 ≤ α}
    (h : ComparatorDeletedTaylor hα) :
    ComparatorJetNearTaylor hα :=
  h

/-- Once the deleted-Taylor bound, exceptional residual, and exterior curvature
are available, the comparator has full profile accuracy. -/
theorem ProfileAccuracy.comparator_of_deleted {α : ℝ} {hα : 1 ≤ α}
    (hdel : ComparatorDeletedTaylor hα)
    (hexc : ExceptionalCellResidual hα comparatorPair)
    (ext : ExteriorCurvature comparatorPair (minorantZ α hα)) :
    ProfileAccuracy hα comparatorPair :=
  ProfileAccuracy.of_comparator_near_taylor
    (ComparatorJetNearTaylor.of_deleted hdel) hexc ext

end Hyperu.Minorant
