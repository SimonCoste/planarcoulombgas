module

public import Hyperu.Minorant.CertFoldTight
public import Hyperu.Minorant.CertJet
public import Hyperu.Minorant.Transcendental

@[expose] public section

/-!
# Analytic meanings of certified column constants

`certKappa` matches `minorantKappa = π/36`. Coefficient soundness
is `coeffList_holds` in `CertFoldTight`.
-/

open Hyperu.Minorant.Enclosure

namespace Hyperu.Minorant

theorem piTight_holds : piTight.holds Real.pi := by
  unfold piTight
  exact piEnclosure_holds 30 8

theorem certKappa_holds : certKappa.holds minorantKappa := by
  unfold certKappa minorantKappa
  simpa using
    Enclosure.div_holds
      (Or.inl (by simpa [Enclosure.ofInt] using mul_pos (by decide : (0 : ℤ) < 36) scale_pos))
      piTight_holds (Enclosure.ofInt_holds 36)

/-- Re-export: enclosed `P_j` from the tight cert window. -/
theorem minorantPCoeff_enclosed (j : Fin 16) :
    (coeffList.getD j.val zeroC).holds (minorantPCoeff (j.val : ℤ)) :=
  coeffList_holds j

end Hyperu.Minorant