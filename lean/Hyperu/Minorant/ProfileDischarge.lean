module

public import Hyperu.Minorant.CellPolynomialDischarge
public import Hyperu.Minorant.EnvelopeDischarge
public import Hyperu.Minorant.FourierOperators

@[expose] public section

/-!
# Profile residual discharge for Theorem C.1.

Reduces `ProfileResidualStability` to ordinary proximity, exceptional residual,
exterior curvature, and a residual-ball transfer. Ordinary `CellPolynomials` are
already closed. The remaining analytic content is the jet-proximity of Schur
solutions to the certified Bernstein polynomials, and the exterior curvature
bounds on the defects.
-/

open Set
open scoped BigOperators

namespace Hyperu.Minorant
open SignCertificate

/-- Uniform ordinary proximity on the Schur residual ball. -/
def OrdinaryJetProximityBall {α : ℝ} (hα : 1 ≤ α) : Prop :=
  ∀ v w, schurResidualBound v w →
    OrdinaryJetProximity hα
      (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)

/-- Uniform exceptional residual on the Schur residual ball. -/
def ExceptionalCellResidualBall {α : ℝ} (hα : 1 ≤ α) : Prop :=
  ∀ v w, schurResidualBound v w →
    ExceptionalCellResidual hα
      (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)

/-- Uniform exterior curvature on the Schur residual ball. -/
def ExteriorCurvatureBall {α : ℝ} (hα : 1 ≤ α) : Prop :=
  ∀ v w, schurResidualBound v w →
    ExteriorCurvature
      (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
      (minorantZ α hα)

/-- Residual Lipschitz from uniform cell/exterior data on the residual ball. -/
theorem ProfileResidualLipschitz.of_ball {α : ℝ} {hα : 1 ≤ α}
    (prox : OrdinaryJetProximityBall hα)
    (hexc : ExceptionalCellResidualBall hα)
    (ext : ExteriorCurvatureBall hα) :
    ProfileResidualLipschitz hα where
  transfer := fun v w hv =>
    ProfileAccuracy.of_ordinary_proximity (prox v w hv) (hexc v w hv) (ext v w hv)

/-- Residual stability from comparator proximity plus residual-ball data. -/
theorem ProfileResidualStability.of_ball {α : ℝ} {hα : 1 ≤ α}
    (prox0 : OrdinaryJetProximity hα comparatorPair)
    (hexc0 : ExceptionalCellResidual hα comparatorPair)
    (ext0 : ExteriorCurvature comparatorPair (minorantZ α hα))
    (prox : OrdinaryJetProximityBall hα)
    (hexc : ExceptionalCellResidualBall hα)
    (ext : ExteriorCurvatureBall hα) :
    ProfileResidualStability hα :=
  ProfileResidualStability.of_ordinary_data prox0 hexc0 ext0
    (ProfileResidualLipschitz.of_ball prox hexc ext)

/-- Comparator is the zero-residual point of the residual ball. -/
theorem schurResidualBound_zero_pair :
    schurResidualBound (⟨0, 0⟩ : FiniteJets × TailJets) ⟨0, 0⟩ :=
  schurResidualBound_zero

/-- Zero-residual proximity recovers comparator proximity. -/
theorem OrdinaryJetProximityBall.comparator {α : ℝ} {hα : 1 ≤ α}
    (h : OrdinaryJetProximityBall hα) :
    OrdinaryJetProximity hα comparatorPair := by
  simpa [comparatorPair_eq_restore_zero.symm] using
    h ⟨0, 0⟩ ⟨0, 0⟩ schurResidualBound_zero_pair

/-- Zero-residual exceptional residual recovers the comparator case. -/
theorem ExceptionalCellResidualBall.comparator {α : ℝ} {hα : 1 ≤ α}
    (h : ExceptionalCellResidualBall hα) :
    ExceptionalCellResidual hα comparatorPair := by
  simpa [comparatorPair_eq_restore_zero.symm] using
    h ⟨0, 0⟩ ⟨0, 0⟩ schurResidualBound_zero_pair

/-- Zero-residual exterior recovers the comparator case. -/
theorem ExteriorCurvatureBall.comparator {α : ℝ} {hα : 1 ≤ α}
    (h : ExteriorCurvatureBall hα) :
    ExteriorCurvature comparatorPair (minorantZ α hα) := by
  simpa [comparatorPair_eq_restore_zero.symm] using
    h ⟨0, 0⟩ ⟨0, 0⟩ schurResidualBound_zero_pair

/-- Profile residual stability from uniform residual-ball data alone. -/
theorem ProfileResidualStability.of_ball_only {α : ℝ} {hα : 1 ≤ α}
    (prox : OrdinaryJetProximityBall hα)
    (hexc : ExceptionalCellResidualBall hα)
    (ext : ExteriorCurvatureBall hα) :
    ProfileResidualStability hα :=
  ProfileResidualStability.of_ball
    (OrdinaryJetProximityBall.comparator prox)
    (ExceptionalCellResidualBall.comparator hexc)
    (ExteriorCurvatureBall.comparator ext)
    prox hexc ext

/-- Theorem C.1 from Fourier identification and uniform residual-ball profile data. -/
theorem gaussian_minorant_of_fourier_ball
    (ident : ∀ (β : ℝ) (hβ : 1 ≤ β), FourierJetIdentification β hβ)
    (prox : ∀ (β : ℝ) (hβ : 1 ≤ β), OrdinaryJetProximityBall hβ)
    (hexc : ∀ (β : ℝ) (hβ : 1 ≤ β), ExceptionalCellResidualBall hβ)
    (ext : ∀ (β : ℝ) (hβ : 1 ≤ β), ExteriorCurvatureBall hβ)
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  gaussian_minorant_of_fourier ident
    (fun β hβ => ProfileResidualStability.of_ball_only
      (prox β hβ) (hexc β hβ) (ext β hβ)) hα

/-- Middle-row compatibility discharges the four exceptional identities. -/
theorem exceptional_rows_of_middle (e : Parameters) (t : ℝ)
    (hmid : ExceptionalMiddleCompat e t)
    (h0 : exceptionalRow t (exceptionalAD e t).1 (exceptionalAD e t).2 0 =
      exceptionalPicked e t 0)
    (h3 : exceptionalRow t (exceptionalAD e t).1 (exceptionalAD e t).2 3 =
      exceptionalPicked e t 3) :
    ∀ i ∈ ({0, 1, 2, 3} : Finset ℕ),
      exceptionalRow t (exceptionalAD e t).1 (exceptionalAD e t).2 i =
        exceptionalPicked e t i := by
  intro i hi
  fin_cases hi
  · exact h0
  · exact hmid.1
  · exact hmid.2
  · exact h3

end Hyperu.Minorant
