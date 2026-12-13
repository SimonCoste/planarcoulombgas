module

public import Hyperu.Minorant.FiniteColumnTargets
public import Hyperu.Minorant.JetIdentification
public import Hyperu.Minorant.Profiles

@[expose] public section

/-!
# Spectral columns versus finite jet rows (Lemma~\ref{lem:spectral-cols})

`JetIdentification` reduces `SpectralJetIdentification` to equality of Schur blocks
with the picked matrices `jetMatrix (certifiedShiftedMatrix _)`. What remains is the
analytic identification of the concrete folded Fourier columns with those operators.

## Status toward Theorem C.1

* Discrete masses ≤ slot variations, and the spectral bracket against `W` (done).
* Continuous densities ≤ the same bracket (done in `DensityBracket`).
* Certified Ψ envelopes `< schurB`, `< schurDelta`, own-side `< schurBeta` (done).
* Own-side operator `ownSideOperator` with `‖C‖ ≤ ownSideGain` (done).
* Fourier entry formulas `fourierBEntry` / `columnCscJetRe` / `columnCotJetRe`
  (done); true continuous map `trueFourierOppositeB` with
  `‖·‖ ≤ uniformBGainMax` (done in `FourierBCLM`); Ψ-majorant pack still used
  pending `uniformBGainMax ≤ psiFW/scale`.
* `J1_decomp` / `J2_decomp`, weighted finite nodal jets, and
  `MatchesJets` finite residuals (done in `J1FiniteHalf` / `J2FiniteHalf` /
  `JetNodalBridge` / `FourierIdBridge`).
* Profile ball API + half-budget Lipschitz reduction
  (`ProfileDischarge` / `ProfileLipschitz`).
* Jet ID reductions: matrix form, explicit equations, signed recovery
  (`JetIdReduction`); true-Fourier identification interface
  (`TrueFourierJetIdentification` / `gaussian_minorant_of_true_fourier`).

Still open:
* `JetRowAtomHolds` → `AtomPsi_le_psiFW` (dotCol / encMax wiring done in
  `JetEnvSoundness`; remaining is `jetRow` vs `jetEnvelope(h,H)` soundness).
  Prefer atom-level `Ψ_{f,h,H}(W)` matching `psiFW` over discrete
  `uniformBGainMax` (which still carries the `j = 0` atom).
* `PsiFinite_le_psiFW` / `DensityColumnJetBound` (continuous-density column
  ID under endpoint or atom weights; `densityBGain = PsiFinite` done).
* `TrueFourierJetIdentification` — `MatchesJets ↔ trueFourierEquations`
  (algebraic restore residuals in `RestoreJetEq`; Fourier column ID open).
* `ComparatorJetNearTaylor` / exceptional / exterior /
  `ProfileResidualLipschitz` (`ComparatorProximity`); note
  `ComparatorTaylorHalf` (`trem ≤ nodeBudget/2`) fails numerically — use
  the full-budget `of_envelopes` / `of_comparator_near_taylor` path.
* Unconditional `gaussian_minorant` (via `gaussian_minorant_of_obligations`
  once the bullets close).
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
