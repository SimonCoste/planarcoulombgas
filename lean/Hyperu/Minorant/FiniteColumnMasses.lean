module

public import Hyperu.Minorant.Columns

@[expose] public section

open Complex

/-!
# Folded column masses at finite nodes (Lemma~\ref{lem:spectral-cols}(1))

This is the analytic mass formula layer: `columnCsc` / `columnCot` are the folded
spectral masses \eqref{eq:appB-masses}, identified with `cscMass` / `cotMass` on the
modulated coefficients `columnCoeff`.
-/

namespace Hyperu.Minorant

/-! ### Mass identities (already in `Columns`, exported for the finite-row pipeline). -/

theorem column_csc_is_folded_mass (j : ℤ) (n : ℝ) :
    columnCsc j n =
      foldWeight j * minorantKappa ^ 2 *
        (cexp (-I * Real.pi * (j : ℝ) / 18 * n) * cscMass (columnCoeff n) j) :=
  columnCsc_eq_mass j n

theorem column_cot_is_folded_mass (j : ℤ) (n : ℝ) :
    columnCot j n =
      foldWeight j * minorantKappa *
        (cexp (-I * Real.pi * (j : ℝ) / 18 * n) * cotMass (columnCoeff n) j) :=
  columnCot_eq_mass j n

/-! ### Packaging at typed finite nodes. -/

/-- Lemma~\ref{lem:spectral-cols}(1): folded cosine/cotangent masses at $n \in \mathscr{N}$. -/
structure FiniteColumnMasses : Prop where
  csc :
    ∀ (j : Fin 16) (n : minorantNodes),
      (columnCsc (j : ℤ) n.val).re =
        (foldWeight (j : ℤ) * minorantKappa ^ 2 *
            (cexp (-I * Real.pi * (j : ℝ) / 18 * n.val) * cscMass (columnCoeff n.val) j)).re
  cot :
    ∀ (j : Fin 16) (n : minorantNodes),
      (columnCot (j : ℤ) n.val).re =
        (foldWeight (j : ℤ) * minorantKappa *
            (cexp (-I * Real.pi * (j : ℝ) / 18 * n.val) * cotMass (columnCoeff n.val) j)).re

theorem finiteColumnMasses_holds : FiniteColumnMasses where
  csc := fun j n => by simpa [column_csc_is_folded_mass]
  cot := fun j n => by simpa [column_cot_is_folded_mass]

end Hyperu.Minorant