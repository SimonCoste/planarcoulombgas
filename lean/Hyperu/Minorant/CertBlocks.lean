module

public import Hyperu.Minorant.CertSign

@[expose] public section

/-!
# Aggregate certificate (Lemma~\ref{lem:cert}).
-/

namespace Hyperu.Minorant

def lemCertOk : Bool :=
  decide (qdOk ∧ jetOk ∧ omittedOk ∧ curvOk ∧ polytopeOk ∧ signOk)

theorem lem_cert_ok : lemCertOk = true := by
  simp [lemCertOk, decide_eq_true_iff]
  exact ⟨qd_ok, jet_ok, omitted_ok, curv_ok, polytope_ok, sign_ok⟩

end Hyperu.Minorant