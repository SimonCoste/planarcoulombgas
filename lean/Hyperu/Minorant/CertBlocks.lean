import Hyperu.Minorant.CertSign

/-!
# Aggregate certificate (Lemma~\ref{lem:cert}).
-/

namespace Hyperu.Minorant

def lemCertOk : Bool :=
  decide (qdOk ∧ jetOk ∧ omittedOk ∧ curvOk ∧ polytopeOk ∧ signOk)

set_option maxHeartbeats 0 in
theorem lem_cert_ok : lemCertOk = true := by
  native_decide

end Hyperu.Minorant