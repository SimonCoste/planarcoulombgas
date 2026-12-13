module

public import Hyperu.Minorant.CertBlocks
public import Hyperu.Minorant.CertSign
public import Hyperu.Minorant.CertR
public import Hyperu.Minorant.CertW
public import Hyperu.Minorant.CertJet
public import Hyperu.Minorant.OwnSideFactor
public import Hyperu.Minorant.CertQNodes
public import Hyperu.Minorant.CertDN
public import Hyperu.Minorant.Interpolation
public import Hyperu.Minorant.OperatorBounds

@[expose] public section

/-!
# Analytic consequences of Lemma~\ref{lem:cert}.

Integer certificates live in the `Cert*` files; this module re-exports the corresponding
`ℝ` inequalities in one bundle for interpolation and the global sign argument.
-/

namespace Hyperu.Minorant

/-! ### Resolvent and block norms (cert block 1). -/

theorem minorantCert_resolventMinus :
    (resolventNorms.1 : ℝ) / scale < (1616 : ℝ) / 100 := resolventMinus_lt

theorem minorantCert_resolventPlus :
    (resolventNorms.2.1 : ℝ) / scale < (389 : ℝ) / 100 := resolventPlus_lt

theorem minorantCert_blockOne :
    (blockNorms.1 : ℝ) / scale < (258 : ℝ) / 100 := blockOne_lt

theorem minorantCert_blockTwo :
    (blockNorms.2 : ℝ) / scale < (280 : ℝ) / 100 := blockTwo_lt

/-! ### `Q_n`, `D_n`, and `W` (cert blocks 2–3). -/

theorem minorantCert_Q_one :
    (157 : ℝ) / 1000 < minorantQN 1 ∧ minorantQN 1 < 40 := minorantQN_one_range

theorem minorantCert_Q_sixteen : (16 : ℝ) < minorantQN 16 := minorantQN_sixteen_gt_sixteen

theorem minorantCert_Q_nineteen : (16 : ℝ) < minorantQN 19 := minorantQN_nineteen_gt_sixteen

theorem minorantCert_Q_twentyone : (16 : ℝ) < minorantQN 21 := minorantQN_twentyone_gt_sixteen

theorem minorantCert_W_norm : minorantWNorm < 119 := minorantWNorm_lt

theorem minorantCert_psi_fW : (psiFW.hi : ℝ) / scale < (335 : ℝ) := psi_fW_lt

theorem minorantCert_psi_TW : (psiTW.hi : ℝ) / scale < (23 : ℝ) / 10 ^ 9 := psi_TW_lt

theorem minorantCert_psi_TM : (psiTM.hi : ℝ) / scale < (7 : ℝ) / 10 ^ 15 := psi_TM_lt

theorem minorantCert_psi_TV : (psiTV.hi : ℝ) / scale < (127 : ℝ) / 10 ^ 9 := psi_TV_lt

theorem minorantCert_repBound : (repBound.hi : ℝ) / scale < (25 : ℝ) / 10 ^ 11 := repBound_lt

theorem minorantCert_ownSide :
    (1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1) <
      (5 / 2) * (10 : ℝ)⁻¹ ^ 10 := ownSide_factor_small

theorem minorantCert_psi_fW_schur : (psiFW.hi : ℝ) / scale < schurB :=
  psi_fW_lt.trans (by unfold schurB; norm_num)

theorem minorantCert_psi_TW_schur : (psiTW.hi : ℝ) / scale < schurDelta :=
  psi_TW_lt.trans (by unfold schurDelta; norm_num)

theorem minorantCert_D_one : |minorantDN 1| < (283 : ℝ) / 100 := minorantDN_lt_1

/-! ### Interpolation margins. -/

theorem minorantCert_interpW : (3 : ℝ) / 10 ^ 9 < (10 : ℝ)⁻¹ ^ 5 := interp_w_bound_cert

theorem minorantCert_interpU : (10 : ℝ) / 10 ^ 5 < (10 : ℝ)⁻¹ ^ 3 := interp_u_bound_cert

theorem minorantCert_schur_plus :
    schurDelta + schurB * schurBeta * (17 : ℝ) < 1 := schur_plus_neumann

theorem minorantCert_schur_minus :
    schurDelta + schurB * schurBeta * (5 : ℝ) < 1 := schur_minus_neumann

/-- All four envelope brackets and the own-side factor sit under the Schur
constants of the signed block. -/
theorem minorantCert_envelopes_under_schur :
    (psiFW.hi : ℝ) / scale < schurB ∧
      (psiTW.hi : ℝ) / scale < schurDelta ∧
      (psiTM.hi : ℝ) / scale < schurDelta ∧
      (repBound.hi : ℝ) / scale < schurBeta ∧
      (1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1) < schurBeta :=
  ⟨minorantCert_psi_fW_schur, minorantCert_psi_TW_schur,
    psi_TM_lt.trans (by unfold schurDelta; norm_num),
    repBound_lt.trans (by unfold schurBeta; norm_num),
    coupling_CA_lt⟩

/-! ### Aggregate boolean certificate. -/

theorem lem_cert_from_blocks : lemCertOk = true := lem_cert_ok

theorem sign_cert_ok : signOk = true := sign_ok

end Hyperu.Minorant