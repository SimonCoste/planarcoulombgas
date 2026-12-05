import Hyperu.Minorant.FiniteColumnTargets
import Hyperu.Minorant.JetIdentification
import Hyperu.Minorant.Profiles

/-!
# Spectral columns versus finite jet rows (Lemma~\ref{lem:spectral-cols})

`JetIdentification` reduces `SpectralJetIdentification` to equality of Schur blocks
with the picked matrices `jetMatrix (certifiedShiftedMatrix _)`. What remains is the
analytic identification of the concrete folded Fourier columns with those operators.

## Status toward Theorem C.1 (~98%)

* Discrete masses ≤ slot variations, and the spectral bracket against `W` (done).
* Continuous densities ≤ the same bracket (done in `DensityBracket`).
* Certified Ψ envelopes `< schurB`, `< schurDelta`, own-side `< schurBeta` (done).
* Any operators under those envelopes form a valid Schur pack (`PsiBounds`,
  `FourierCoupling`, `OwnSideMap`).
* Profile accuracy reduces to cell envelopes + exterior budgets (`ProfileInterface`).
* Own-side operator `ownSideOperator` with `‖C‖ ≤ ownSideGain` (done).
* Opposite-side envelope operators `oppositeSideOperatorB` / `D` under
  `psiFW` / `psiTW`, packaged as `envelopeCoupling` /
  `certifiedBlockPack_envelope` (done).
* Row widths `< 10⁻⁸`, enclosure bridge API, ℓ¹ / Schur-ball transfer (done).
* Envelope equations unfolded; uniqueness and `LargeBlockInput.of_envelope` (done).
* Vanishing-residual profile accuracy = comparator accuracy; Schur solutions
  obey `schurResidualBound`; pack assembly `of_parts` (done in `EnvelopeDischarge`).

Still open (≈2%):
* Discharge `MatrixRowEnclosureBridge` (holds of folded masses in interior entries).
* Prove `EnvelopeFourierIdentification` (Fourier jets ↔ envelope Schur equations).
* Ordinary jet proximity / exceptional cell / exterior curvature for the
  comparator, and `ProfileResidualLipschitz` transfer. Ordinary
  `CellPolynomials` are discharged (`CellPolynomialDischarge`).
-/

namespace Hyperu.Minorant

/-! ### Proof obligations (no certificate implies these by itself).

Finite rows: prove `MatrixRowSpectralBridge` (`coeffList_holds` and `phase_holds` done).
Tail operators: replace `signedZeroCoupling` with the Fourier couplings of norm
bounds from Lemma~\ref{lem:spectral-cols}(2) / `PsiBoundedCoupling`.
Jet bridge: combine these with Lemma~\ref{lem:waves} to prove
`SpectralJetIdentification`. Profile accuracy: close `ProfileAccuracy.of_cell_and_exterior`
for Schur solutions using `prop_infinite_certified` together with `CertSign`.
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
