module

public import Hyperu.Minorant.BlockAssembly
public import Hyperu.Minorant.Columns
public import Hyperu.Minorant.FiniteColumnMasses

@[expose] public section

/-!
# Finite-row targets from Lemma~\ref{lem:spectral-cols}

The picked comparators are interior rows of `a1Matrix` / `a2Matrix` against `e`
(`interpUnit`). Proving `FiniteRowMassIdentification` requires:

1. `FiniteColumnMasses` --- folded masses at nodes (proved in `FiniteColumnMasses`).
2. `MatrixRowSpectralBridge` --- each interior row of `A₁`, `A₂` equals the
   resolvent/interpolation spectral combination of those masses (analytic gap).
-/

open scoped BigOperators

namespace Hyperu.Minorant

noncomputable def jetNodeAt (i : Fin 20) : ℕ := (finiteJetOrder i).1.val

noncomputable def jetSlopeAt (i : Fin 20) : Bool := (finiteJetOrder i).2

/-- Real folded mass of column `j` at shell point `n`, value or slope slot. -/
noncomputable def columnMassContribution (j : ℤ) (n : ℕ) (slope : Bool) : ℝ :=
  if slope then (columnCot j n).re else (columnCsc j n).re

/-- Sum of the sixteen column masses at the node/slot indexed by `i`. -/
noncomputable def columnMassSumAt (i : Fin 20) : ℝ :=
  ∑ j : Fin 16, columnMassContribution (j : ℤ) (jetNodeAt i) (jetSlopeAt i)

/-- Mass at column slot `j = 1` (the nonzero entry of `interpUnit` on $\mathbb{R}^8$). -/
noncomputable def columnMassInterpDirection (i : Fin 20) : ℝ :=
  columnMassContribution (1 : ℤ) (jetNodeAt i) (jetSlopeAt i)

noncomputable def matrixRowAgainstE (rows : List (List Enclosure)) (r : ℕ) : ℝ :=
  ∑ j : Fin 8, encEntry rows r j.val * interpUnit j

theorem matrixRowAgainstE_eq_enc (rows : List (List Enclosure)) (r : ℕ) :
    matrixRowAgainstE rows r = encEntry rows r 1 := by
  simp [matrixRowAgainstE, interpUnit]

theorem comparator_row_eq_enc (rows : List (List Enclosure)) (i : Fin 20) :
    finiteJetsToVec (interiorComparator rows) i =
      ∑ j : Fin 8, encEntry rows (interiorRow i) j.val * interpUnit j := by
  dsimp only [interiorComparator, finiteJetsToVec]
  have h := finiteJets_vec_roundtrip (fun i : Fin 20 =>
    ∑ j : Fin 8, encEntry rows (interiorRow i) j.val * interpUnit j)
  exact congr_fun h i

theorem certifiedComparator₁_row (i : Fin 20) :
    finiteJetsToVec certifiedComparator₁ i = matrixRowAgainstE a1Matrix (interiorRow i) := by
  dsimp [certifiedComparator₁, interiorComparator, matrixRowAgainstE, finiteJetsToVec]
  exact congr_fun (finiteJets_vec_roundtrip _) i

theorem certifiedComparator₂_row (i : Fin 20) :
    finiteJetsToVec certifiedComparator₂ i = matrixRowAgainstE a2Matrix (interiorRow i) := by
  dsimp [certifiedComparator₂, interiorComparator, matrixRowAgainstE, finiteJetsToVec]
  exact congr_fun (finiteJets_vec_roundtrip _) i

/-! ### Row versus mass bridge (Proposition~\ref{prop:infinite} / \eqref{eq:appB-finitesol}). -/

/--
Each interior row of the picked interpolation matrix agrees with the certified
row against `e`. The spectral mass bridge identifies that entry with the
column-mass combination induced by Lemma~\ref{lem:spectral-cols}(1) and the
resolvent construction of \eqref{eq:appB-finitesol}.
-/
structure MatrixRowSpectralBridge : Prop where
  a1 :
    ∀ i : Fin 20,
      matrixRowAgainstE a1Matrix (interiorRow i) = columnMassInterpDirection i
  a2 :
    ∀ i : Fin 20,
      matrixRowAgainstE a2Matrix (interiorRow i) = columnMassInterpDirection i

/--
Full finite-row identification: masses at nodes plus the row bridge for both
signed combinations. The bridge is the hard step; masses are in
`finiteColumnMasses`.
-/
structure FiniteRowMassIdentification : Prop where
  masses : FiniteColumnMasses
  rows : MatrixRowSpectralBridge
  interior_a1 : ∀ i, finiteJetsToVec certifiedComparator₁ i = columnMassInterpDirection i
  interior_a2 : ∀ i, finiteJetsToVec certifiedComparator₂ i = columnMassInterpDirection i

theorem finiteRowMassIdentification_of_bridge (h : MatrixRowSpectralBridge)
    (hm : FiniteColumnMasses) : FiniteRowMassIdentification where
  masses := hm
  rows := h
  interior_a1 := fun i => by rw [certifiedComparator₁_row, h.a1 i]
  interior_a2 := fun i => by rw [certifiedComparator₂_row, h.a2 i]



/-- Reduce the row bridge to the single interpolation-direction entries. -/
theorem MatrixRowSpectralBridge.of_encEntries
    (h1 : ∀ i : Fin 20, encEntry a1Matrix (interiorRow i) 1 = columnMassInterpDirection i)
    (h2 : ∀ i : Fin 20, encEntry a2Matrix (interiorRow i) 1 = columnMassInterpDirection i) :
    MatrixRowSpectralBridge where
  a1 := fun i => (matrixRowAgainstE_eq_enc a1Matrix (interiorRow i)).trans (h1 i)
  a2 := fun i => (matrixRowAgainstE_eq_enc a2Matrix (interiorRow i)).trans (h2 i)

theorem matrixRowAgainstE_a1 (i : Fin 20) :
    matrixRowAgainstE a1Matrix (interiorRow i) = encEntry a1Matrix (interiorRow i) 1 :=
  matrixRowAgainstE_eq_enc _ _

theorem matrixRowAgainstE_a2 (i : Fin 20) :
    matrixRowAgainstE a2Matrix (interiorRow i) = encEntry a2Matrix (interiorRow i) 1 :=
  matrixRowAgainstE_eq_enc _ _

end Hyperu.Minorant
