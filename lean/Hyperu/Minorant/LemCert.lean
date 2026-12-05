import Hyperu.Minorant.CertBlocks
import Hyperu.Minorant.CertSign
import Hyperu.Minorant.CertR
import Hyperu.Minorant.CertW
import Hyperu.Minorant.CertJet
import Hyperu.Minorant.OwnSideFactor
import Hyperu.Minorant.CertQNodes
import Hyperu.Minorant.CertDN
import Hyperu.Minorant.Interpolation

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

theorem minorantCert_ownSide :
    (1 + Real.pi / 5) / (Real.exp (36 * Real.pi / 5) - 1) <
      (5 / 2) * (10 : ℝ)⁻¹ ^ 10 := ownSide_factor_small

theorem minorantCert_D_one : |minorantDN 1| < (283 : ℝ) / 100 := minorantDN_lt_1

/-! ### Interpolation margins. -/

theorem minorantCert_interpW : (3 : ℝ) / 10 ^ 9 < (10 : ℝ)⁻¹ ^ 5 := interp_w_bound_cert

theorem minorantCert_interpU : (10 : ℝ) / 10 ^ 5 < (10 : ℝ)⁻¹ ^ 3 := interp_u_bound_cert

theorem minorantCert_schur_plus :
    schurDelta + schurB * schurBeta * (17 : ℝ) < 1 := schur_plus_neumann

theorem minorantCert_schur_minus :
    schurDelta + schurB * schurBeta * (5 : ℝ) < 1 := schur_minus_neumann

/-! ### Aggregate boolean certificate. -/

theorem lem_cert_from_blocks : lemCertOk = true := lem_cert_ok

theorem sign_cert_ok : signOk = true := sign_ok

end Hyperu.Minorant