module

public import Hyperu.Minorant.FiniteColumnTargets
public import Hyperu.Minorant.CertSign

@[expose] public section

/-!
# Resolvent rows versus folded column masses

The picked comparators `(Aᵢ e)_f` are the interior rows of `a1Matrix` / `a2Matrix`
against the interpolation direction `interpUnit` (coordinates of $e$ in
\eqref{eq:appB-poly}). `MatrixRowSpectralBridge` is the analytic identification of
those enclosed reals with the folded spectral masses from Lemma~\ref{lem:spectral-cols}(1)
and the finite part of \eqref{eq:appB-finitesol}.

The certificate builds the same `spectralC` / `mColsC` data used in the sign argument;
`MatrixRowSpectralBridge` is not a consequence of `lem:cert` alone.
-/

namespace Hyperu.Minorant

/-- Lower endpoint of a spectral slot from the certified column stack. -/
noncomputable def spectralSlotLo (j cIdx : ℕ) (aRows : List (List Enclosure)) : ℝ :=
  (spectralSlot mColsC aRows j cIdx).re.lo / scale

/--
For each interior row `r` of the interpolation matrix, the value against `e`
(dimenson-8 coordinate `cIdx = 1`) should match the spectral assembly of the
sixteen folded columns at the corresponding node. This refines
`MatrixRowSpectralBridge` once the resolvent index `r` is tied to a node jet
`(n, slot)`.
-/
structure SpectralResolventRowBridge : Prop where
  a1 :
    ∀ i : Fin 20,
      matrixRowAgainstE a1Matrix (interiorRow i) =
        spectralSlotLo 1 1 (a1Matrix.take (interiorRow i + 1))
  a2 :
    ∀ i : Fin 20,
      matrixRowAgainstE a2Matrix (interiorRow i) =
        spectralSlotLo 1 1 (a2Matrix.take (interiorRow i + 1))

/-- Mass layer (proved) together with either bridge formulation yields comparators. -/
theorem finiteRow_from_spectralResolvent (h : SpectralResolventRowBridge)
    (hm : FiniteColumnMasses) :
    ∀ i, finiteJetsToVec certifiedComparator₁ i = spectralSlotLo 1 1 (a1Matrix.take (interiorRow i + 1)) :=
  fun i => by rw [certifiedComparator₁_row, h.a1 i]

/-- If the spectral-slot assembly matches the matrix rows and equals the folded
masses, the finite-row bridge follows. -/
theorem MatrixRowSpectralBridge.of_spectralResolvent
    (h : SpectralResolventRowBridge)
    (hmass1 : ∀ i : Fin 20,
      spectralSlotLo 1 1 (a1Matrix.take (interiorRow i + 1)) = columnMassInterpDirection i)
    (hmass2 : ∀ i : Fin 20,
      spectralSlotLo 1 1 (a2Matrix.take (interiorRow i + 1)) = columnMassInterpDirection i) :
    MatrixRowSpectralBridge where
  a1 := fun i => (h.a1 i).trans (hmass1 i)
  a2 := fun i => (h.a2 i).trans (hmass2 i)

theorem columnMassInterpDirection_eq_re (i : Fin 20) :
    columnMassInterpDirection i =
      if jetSlopeAt i then (columnCot (1 : ℤ) (jetNodeAt i)).re
      else (columnCsc (1 : ℤ) (jetNodeAt i)).re := by
  simp [columnMassInterpDirection, columnMassContribution]

end Hyperu.Minorant
