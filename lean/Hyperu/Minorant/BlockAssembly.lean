module

public import Hyperu.Minorant.TailCoupling

@[expose] public section

/-!
# Certified resolvents and finite comparators from Lemma~\ref{lem:cert}.

This is the first half of packaging `LargeBlockInput`: the Schur operators with
certified norms and the picked values of the interpolation matrices `A₁`, `A₂`
from Proposition~\ref{prop:infinite}. The remaining input is the analytic
identification of the concrete Fourier columns with these operators, together
with `ProfileAccuracy` for the solutions.
-/

open scoped Matrix
open Hyperu.Minorant.Enclosure

namespace Hyperu.Minorant

/-! ### Finite comparators `(Aᵢ e)_f`. -/

/-- Interior rows of `fullA`, between the two fixed $\gamma$ headers. -/
def interiorRow (i : Fin 20) : ℕ := i.val + 2

/-- Standard interpolation direction in $\mathbb{R}^8$ (the non-zero column of $\Gamma$). -/
noncomputable def interpUnit : Fin 8 → ℝ := fun j => if j = 1 then 1 else 0

noncomputable def encEntry (rows : List (List Enclosure)) (i j : ℕ) : ℝ :=
  ((rows.getD i []).getD j (ofInt 0)).lo / scale

/-- Picked values of `(Aᵢ e)_f$ as an element of $\ell^1(\mathscr{N}\times\{0,1\})$. -/
noncomputable def interiorComparator (rows : List (List Enclosure)) : FiniteJets :=
  finiteJetsOfVec fun i : Fin 20 =>
    ∑ j : Fin 8, encEntry rows (interiorRow i) j.val * interpUnit j

noncomputable def certifiedComparator₁ : FiniteJets := interiorComparator a1Matrix
noncomputable def certifiedComparator₂ : FiniteJets := interiorComparator a2Matrix

/-! ### Schur blocks (`certifiedSignedBlock` lives in `TailCoupling`). -/

/-- Data packaging the certified operator half of `LargeBlockInput`. -/
structure CertifiedBlockPack where
  plus : JetBlocks
  minus : JetBlocks
  a₁ : FiniteJets
  a₂ : FiniteJets
  hplus : plus.Bounds true
  hminus : minus.Bounds false

noncomputable def certifiedBlockPack : CertifiedBlockPack where
  plus := certifiedSignedBlock true
  minus := certifiedSignedBlock false
  a₁ := certifiedComparator₁
  a₂ := certifiedComparator₂
  hplus := certifiedSignedBlock_bounds true
  hminus := certifiedSignedBlock_bounds false

end Hyperu.Minorant