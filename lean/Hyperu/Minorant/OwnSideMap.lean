module

public import Hyperu.Minorant.OwnSideFactor
public import Hyperu.Minorant.PsiBounds
public import Hyperu.Minorant.TailCoupling

@[expose] public section

/-!
# Own-side gain against the Schur constant.

Periodic copies of a finite column contribute a damped jet to the tail. The
induced `ℓ¹` gain is the own-side factor from Lemma~\ref{lem:cert}(3).
-/

namespace Hyperu.Minorant

/-- Scalar own-side gain `(1 + π η) / (e^{36 π η} - 1)`. -/
noncomputable def ownSideGain : ℝ :=
  (1 + Real.pi * (minorantEta : ℝ)) /
    (Real.exp (36 * Real.pi * (minorantEta : ℝ)) - 1)

theorem ownSideGain_eq_factor :
    ownSideGain = (1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1) := by
  unfold ownSideGain minorantEta
  ring_nf

theorem ownSideGain_lt_schurBeta : ownSideGain < schurBeta := by
  rw [ownSideGain_eq_factor]
  exact ownSide_lt_schurBeta

theorem ownSideGain_lt_cert :
    ownSideGain < (5 / 2) * (10 : ℝ)⁻¹ ^ 10 := by
  rw [ownSideGain_eq_factor]
  exact ownSide_factor_small

/-- Own-side slot of a coupling may use the analytic gain. -/
theorem ownSide_admissible_for_C {C : FiniteJets →L[ℝ] TailJets}
    (hC : ‖C‖ ≤ ownSideGain) :
    ‖C‖ ≤ (1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1) := by
  rwa [ownSideGain_eq_factor] at hC

/-- Package `B`, own-side `C`, and `D` under the certified envelopes. -/
noncomputable def SignedTailCoupling.of_ownSide_and_psi (plus : Bool)
    (B : TailJets →L[ℝ] FiniteJets) (C : FiniteJets →L[ℝ] TailJets)
    (D : TailJets →L[ℝ] TailJets)
    (hB : ‖B‖ ≤ (psiFW.hi : ℝ) / scale)
    (hC : ‖C‖ ≤ ownSideGain)
    (hD : ‖D‖ ≤ (psiTW.hi : ℝ) / scale) : SignedTailCoupling plus :=
  SignedTailCoupling.of_envelope_bounds plus B C D hB
    (ownSide_admissible_for_C hC) hD

theorem jetBlocks_of_ownSide_psi (plus : Bool)
    (B : TailJets →L[ℝ] FiniteJets) (C : FiniteJets →L[ℝ] TailJets)
    (D : TailJets →L[ℝ] TailJets)
    (hB : ‖B‖ ≤ (psiFW.hi : ℝ) / scale)
    (hC : ‖C‖ ≤ ownSideGain)
    (hD : ‖D‖ ≤ (psiTW.hi : ℝ) / scale) :
    (jetBlocksOfCoupling plus
      (SignedTailCoupling.of_ownSide_and_psi plus B C D hB hC hD)).Bounds plus :=
  jetBlocksOfCoupling_bounds plus _

end Hyperu.Minorant
