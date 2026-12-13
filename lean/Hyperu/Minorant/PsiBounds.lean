module

public import Hyperu.Minorant.CertJet
public import Hyperu.Minorant.Interpolation
public import Hyperu.Minorant.OperatorBounds
public import Hyperu.Minorant.OwnSideFactor
public import Hyperu.Minorant.TailCoupling

@[expose] public section

/-!
# Certified Ψ bounds against the Schur constants.

Lemma~\ref{lem:cert}(3) supplies the four envelope brackets and the own-side
factor. This file records the comparisons with `schurB`, `schurDelta` and
`schurBeta` that the tail couplings cite.
-/

namespace Hyperu.Minorant

theorem psi_fW_lt_schurB : (psiFW.hi : ℝ) / scale < schurB :=
  psi_fW_lt.trans (by unfold schurB; norm_num)

theorem psi_TW_lt_schurDelta : (psiTW.hi : ℝ) / scale < schurDelta :=
  psi_TW_lt.trans (by unfold schurDelta; norm_num)

theorem psi_TM_lt_schurDelta : (psiTM.hi : ℝ) / scale < schurDelta :=
  psi_TM_lt.trans (by unfold schurDelta; norm_num)

theorem psi_TV_lt_one : (psiTV.hi : ℝ) / scale < 1 :=
  psi_TV_lt.trans (by norm_num)

theorem repBound_lt_schurBeta : (repBound.hi : ℝ) / scale < schurBeta :=
  repBound_lt.trans (by unfold schurBeta; norm_num)

theorem ownSide_lt_schurBeta :
    (1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1) < schurBeta :=
  coupling_CA_lt

/-- Any operators dominated by the certified envelopes form a valid coupling. -/
noncomputable def SignedTailCoupling.of_psi_bounds (plus : Bool)
    (B : TailJets →L[ℝ] FiniteJets) (C : FiniteJets →L[ℝ] TailJets)
    (D : TailJets →L[ℝ] TailJets)
    (hB : ‖B‖ ≤ (psiFW.hi : ℝ) / scale)
    (hC : ‖C‖ ≤ (repBound.hi : ℝ) / scale)
    (hD : ‖D‖ ≤ (psiTW.hi : ℝ) / scale) : SignedTailCoupling plus where
  B := B
  C := C
  D := D
  hB := hB.trans psi_fW_lt_schurB.le
  hC := hC.trans repBound_lt_schurBeta.le
  hD := hD.trans psi_TW_lt_schurDelta.le

/-- Same construction with the analytic own-side factor in place of `repBound`. -/
noncomputable def SignedTailCoupling.of_envelope_bounds (plus : Bool)
    (B : TailJets →L[ℝ] FiniteJets) (C : FiniteJets →L[ℝ] TailJets)
    (D : TailJets →L[ℝ] TailJets)
    (hB : ‖B‖ ≤ (psiFW.hi : ℝ) / scale)
    (hC : ‖C‖ ≤ (1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1))
    (hD : ‖D‖ ≤ (psiTW.hi : ℝ) / scale) : SignedTailCoupling plus where
  B := B
  C := C
  D := D
  hB := hB.trans psi_fW_lt_schurB.le
  hC := hC.trans ownSide_lt_schurBeta.le
  hD := hD.trans psi_TW_lt_schurDelta.le

theorem certifiedBlock_of_psi_coupling (plus : Bool) (κ : SignedTailCoupling plus) :
    (jetBlocksOfCoupling plus κ).Bounds plus :=
  jetBlocksOfCoupling_bounds plus κ

end Hyperu.Minorant
