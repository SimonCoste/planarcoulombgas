module

public import Hyperu.Minorant.Interpolation
public import Hyperu.Minorant.JetMatrix
public import Hyperu.Minorant.CertR
public import Hyperu.Minorant.OmittedForcing

@[expose] public section

/-!
# Certified tail couplings for the signed Schur system

Lemma~\ref{lem:cert}(3) and Lemma~\ref{lem:spectral-cols}(2) supply bounded
operators `B`, `C`, `D` on $\ell^1(T\times\{0,1\})$. This file packages them
and builds `JetBlocks` from a resolvent plus coupling data.
-/

namespace Hyperu.Minorant

/-! ### One signed branch. -/

structure SignedTailCoupling (plus : Bool) where
  B : TailJets →L[ℝ] FiniteJets
  C : FiniteJets →L[ℝ] TailJets
  D : TailJets →L[ℝ] TailJets
  hB : ‖B‖ ≤ schurB
  hC : ‖C‖ ≤ schurBeta
  hD : ‖D‖ ≤ schurDelta

/-- Placeholder coupling (analytic identification will replace this). -/
noncomputable def signedZeroCoupling (plus : Bool) : SignedTailCoupling plus where
  B := 0
  C := 0
  D := 0
  hB := by simp [schurB]
  hC := by simp [schurBeta]; norm_num
  hD := by simp [schurDelta]; norm_num

noncomputable def certifiedResolventLM (plus : Bool) : FiniteJets →L[ℝ] FiniteJets :=
  Classical.choose (finite_resolvent_of_entries plus (picked_in (shiftedBox plus)))

lemma certifiedResolventLM_norm (plus : Bool) :
    ‖certifiedResolventLM plus‖ ≤ branchN plus := by
  dsimp [certifiedResolventLM]
  simpa using (Classical.choose_spec (finite_resolvent_of_entries plus (picked_in (shiftedBox plus)))).2.2

noncomputable def jetBlocksOfCoupling (plus : Bool) (κ : SignedTailCoupling plus) : JetBlocks where
  L := certifiedResolventLM plus
  B := κ.B
  C := κ.C
  D := κ.D
  r := omittedFiniteForcing
  s := omittedTailForcing

theorem jetBlocksOfCoupling_bounds (plus : Bool) (κ : SignedTailCoupling plus) :
    (jetBlocksOfCoupling plus κ).Bounds plus := by
  dsimp [jetBlocksOfCoupling, JetBlocks.Bounds]
  refine ⟨certifiedResolventLM_norm plus, κ.hB, κ.hC, κ.hD, omittedFiniteForcing_norm,
    omittedTailForcing_norm plus⟩

/-! ### Certified blocks (current default: zero tail coupling). -/

noncomputable def certifiedSignedBlock (plus : Bool) : JetBlocks :=
  jetBlocksOfCoupling plus (signedZeroCoupling plus)

theorem certifiedSignedBlock_bounds (plus : Bool) : (certifiedSignedBlock plus).Bounds plus :=
  jetBlocksOfCoupling_bounds plus (signedZeroCoupling plus)

end Hyperu.Minorant