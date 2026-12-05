import Hyperu.Minorant.FiniteColumnTargets
import Hyperu.Minorant.JetIdentification
import Hyperu.Minorant.Profiles

/-!
# Spectral columns versus finite jet rows (Lemma~\ref{lem:spectral-cols})

`JetIdentification` reduces `SpectralJetIdentification` to equality of Schur blocks
with the picked matrices `jetMatrix (certifiedShiftedMatrix _)`. What remains is the
analytic identification of the concrete folded Fourier columns with those operators.

This file records the ordered proof obligations and small algebraic corollaries of
`restoreNodes` that the identification argument uses.
-/

namespace Hyperu.Minorant

/-! ### Proof obligations (no certificate implies these by itself).

Finite rows: prove `MatrixRowSpectralBridge` (`coeffList_holds` and `phase_holds` done). Tail operators: replace
`signedZeroCoupling` with couplings0f norm bounds from Lemma~\ref{lem:spectral-cols}(2).
Jet bridge: combine these with Lemma~\ref{lem:waves} to prove
`SpectralJetIdentification`. Profile accuracy: close `ProfileAccuracy.of_envelopes` for
Schur solutions using `prop_infinite_certified` together with `CertSign`.
-/

/-- Mass half of Lemma~\ref{lem:spectral-cols}(1) (proved). -/
abbrev FiniteColumnMassTarget := FiniteColumnMasses

/-- Remaining finite-row target. -/
abbrev FiniteRowTarget := MatrixRowSpectralBridge

/-- Combined finite-row identification. -/
abbrev FiniteColumnTarget := FiniteRowMassIdentification

theorem finiteColumnMasses_proved : FiniteColumnMasses :=
  finiteColumnMasses_holds

/-- Once identification holds, the interpolation system is solved uniquely on the
certified Schur pack with the Schur error bounds from `prop_infinite`. -/
theorem certified_solution_exists {α : ℝ} {hα : 1 ≤ α}
    (ident : SpectralJetIdentification α hα) :
    ∃ p : CoefficientPair, MatchesJets p (minorantZ α hα) := by
  obtain ⟨p, hj, _⟩ := prop_infinite_certified ident
  exact ⟨p, hj⟩

end Hyperu.Minorant