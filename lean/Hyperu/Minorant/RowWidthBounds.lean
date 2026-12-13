module

public import Hyperu.Minorant.FiniteColumnTargets

@[expose] public section

/-!
# Enclosure widths of the picked interpolation rows.

The interior column-`e` entries of `a1Matrix` / `a2Matrix` have diameter
strictly less than `10⁻⁸`, so the gap between the lower endpoint used by
`encEntry` and any enclosed true mass sits under the Schur finite residual
budget `10⁻⁵`.
-/

namespace Hyperu.Minorant
open Enclosure

def entryWidth (rows : List (List Enclosure)) (r : ℕ) : ℤ :=
  let e := (rows.getD r []).getD 1 (ofInt 0)
  e.hi - e.lo

set_option maxHeartbeats 0 in
theorem a1_interp_widths_lt_1e8 :
    (List.range 20).all (fun i =>
      decide (entryWidth a1Matrix (i + 2) * (10 ^ 8 : ℤ) < scale)) = true := by
  rw [a1Matrix_eq]
  decide +kernel

set_option maxHeartbeats 0 in
theorem a2_interp_widths_lt_1e8 :
    (List.range 20).all (fun i =>
      decide (entryWidth a2Matrix (i + 2) * (10 ^ 8 : ℤ) < scale)) = true := by
  rw [a2Matrix_eq]
  decide +kernel

theorem a1_entry_width_lt (i : Fin 20) :
    (entryWidth a1Matrix (interiorRow i) : ℝ) / scale < (1 : ℝ) / 10 ^ 8 := by
  have hall := a1_interp_widths_lt_1e8
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hlist := List.all_eq_true.mp hall
  have hmem : i.val ∈ List.range 20 := List.mem_range.mpr i.isLt
  have hdec := hlist i.val hmem
  change decide (entryWidth a1Matrix (i.val + 2) * (10 ^ 8 : ℤ) < scale) = true at hdec
  have hzt : entryWidth a1Matrix (i.val + 2) * (10 ^ 8 : ℤ) < scale := by
    simpa [decide_eq_true_eq] using hdec
  have hcast : (entryWidth a1Matrix (interiorRow i) : ℝ) * (10 ^ 8 : ℝ) < scale := by
    simpa [interiorRow] using (by exact_mod_cast hzt : _)
  rw [div_lt_div_iff₀ hs (by positivity : (0 : ℝ) < 10 ^ 8)]
  linarith

theorem a2_entry_width_lt (i : Fin 20) :
    (entryWidth a2Matrix (interiorRow i) : ℝ) / scale < (1 : ℝ) / 10 ^ 8 := by
  have hall := a2_interp_widths_lt_1e8
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hlist := List.all_eq_true.mp hall
  have hmem : i.val ∈ List.range 20 := List.mem_range.mpr i.isLt
  have hdec := hlist i.val hmem
  change decide (entryWidth a2Matrix (i.val + 2) * (10 ^ 8 : ℤ) < scale) = true at hdec
  have hzt : entryWidth a2Matrix (i.val + 2) * (10 ^ 8 : ℤ) < scale := by
    simpa [decide_eq_true_eq] using hdec
  have hcast : (entryWidth a2Matrix (interiorRow i) : ℝ) * (10 ^ 8 : ℝ) < scale := by
    simpa [interiorRow] using (by exact_mod_cast hzt : _)
  rw [div_lt_div_iff₀ hs (by positivity : (0 : ℝ) < 10 ^ 8)]
  linarith

/-- Gap between the picked lower endpoint and any enclosed value. -/
theorem encEntry_error_of_holds {rows : List (List Enclosure)} {r : ℕ} {x : ℝ}
    (hx : ((rows.getD r []).getD 1 (ofInt 0)).holds x) :
    |encEntry rows r 1 - x| ≤
      (((rows.getD r []).getD 1 (ofInt 0)).hi -
        ((rows.getD r []).getD 1 (ofInt 0)).lo : ℝ) / scale := by
  rcases hx with ⟨hle, hge⟩
  unfold encEntry
  set lo := ((rows.getD r []).getD 1 (ofInt 0)).lo
  set hi := ((rows.getD r []).getD 1 (ofInt 0)).hi
  have hord : (lo : ℝ) ≤ hi := by
    exact_mod_cast ((rows.getD r []).getD 1 (ofInt 0)).lo_le_hi
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hwidth : 0 ≤ ((hi : ℝ) - lo) / scale :=
    div_nonneg (sub_nonneg.mpr hord) hs.le
  rw [abs_le]
  constructor
  · have : ((lo : ℝ) / scale - (hi : ℝ) / scale) = -((hi - lo) / scale) := by
      field_simp [hs.ne']
      ring
    linarith
  · have : (lo : ℝ) / scale - x ≤ 0 := sub_nonpos.mpr hle
    exact this.trans hwidth

theorem a1_encEntry_close (i : Fin 20) {x : ℝ}
    (hx : ((a1Matrix.getD (interiorRow i) []).getD 1 (ofInt 0)).holds x) :
    |encEntry a1Matrix (interiorRow i) 1 - x| < (1 : ℝ) / 10 ^ 8 := by
  refine lt_of_le_of_lt (encEntry_error_of_holds hx) ?_
  simpa [entryWidth] using a1_entry_width_lt i

theorem a2_encEntry_close (i : Fin 20) {x : ℝ}
    (hx : ((a2Matrix.getD (interiorRow i) []).getD 1 (ofInt 0)).holds x) :
    |encEntry a2Matrix (interiorRow i) 1 - x| < (1 : ℝ) / 10 ^ 8 := by
  refine lt_of_le_of_lt (encEntry_error_of_holds hx) ?_
  simpa [entryWidth] using a2_entry_width_lt i

/-- Holds-based finite-row bridge: each picked row encloses the folded mass. -/
structure MatrixRowEnclosureBridge : Prop where
  a1 :
    ∀ i : Fin 20,
      ((a1Matrix.getD (interiorRow i) []).getD 1 (ofInt 0)).holds
        (columnMassInterpDirection i)
  a2 :
    ∀ i : Fin 20,
      ((a2Matrix.getD (interiorRow i) []).getD 1 (ofInt 0)).holds
        (columnMassInterpDirection i)

theorem MatrixRowEnclosureBridge.comparator_close (h : MatrixRowEnclosureBridge)
    (i : Fin 20) :
    |finiteJetsToVec certifiedComparator₁ i - columnMassInterpDirection i| <
        (1 : ℝ) / 10 ^ 8 ∧
      |finiteJetsToVec certifiedComparator₂ i - columnMassInterpDirection i| <
        (1 : ℝ) / 10 ^ 8 := by
  refine ⟨?_, ?_⟩
  · rw [certifiedComparator₁_row, matrixRowAgainstE_a1]
    exact a1_encEntry_close i (h.a1 i)
  · rw [certifiedComparator₂_row, matrixRowAgainstE_a2]
    exact a2_encEntry_close i (h.a2 i)

/-- Coordinatewise mass vector. -/
noncomputable def massInterpVec : Fin 20 → ℝ := fun i => columnMassInterpDirection i

theorem MatrixRowEnclosureBridge.coord_error_sum (h : MatrixRowEnclosureBridge) :
    (∑ i : Fin 20, |finiteJetsToVec certifiedComparator₁ i - massInterpVec i|) <
        (1 : ℝ) / 10 ^ 6 ∧
      (∑ i : Fin 20, |finiteJetsToVec certifiedComparator₂ i - massInterpVec i|) <
        (1 : ℝ) / 10 ^ 6 := by
  have hbound : ∀ i, |finiteJetsToVec certifiedComparator₁ i - massInterpVec i| <
      (1 : ℝ) / 10 ^ 8 ∧
      |finiteJetsToVec certifiedComparator₂ i - massInterpVec i| < (1 : ℝ) / 10 ^ 8 :=
    fun i => by simpa [massInterpVec] using h.comparator_close i
  constructor
  · have hle : ∀ i ∈ Finset.univ,
        |finiteJetsToVec certifiedComparator₁ i - massInterpVec i| ≤ (1 : ℝ) / 10 ^ 8 :=
      fun i _ => (hbound i).1.le
    have hsum := Finset.sum_le_sum hle
    have hconst : ∑ _i : Fin 20, (1 : ℝ) / 10 ^ 8 = 20 * ((1 : ℝ) / 10 ^ 8) := by
      simp [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt hsum ?_
    rw [hconst]; norm_num
  · have hle : ∀ i ∈ Finset.univ,
        |finiteJetsToVec certifiedComparator₂ i - massInterpVec i| ≤ (1 : ℝ) / 10 ^ 8 :=
      fun i _ => (hbound i).2.le
    have hsum := Finset.sum_le_sum hle
    have hconst : ∑ _i : Fin 20, (1 : ℝ) / 10 ^ 8 = 20 * ((1 : ℝ) / 10 ^ 8) := by
      simp [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt hsum ?_
    rw [hconst]; norm_num

theorem MatrixRowEnclosureBridge.comparator_l1_close (h : MatrixRowEnclosureBridge) :
    ‖finiteJetsOfVec (finiteJetsToVec certifiedComparator₁) -
        finiteJetsOfVec massInterpVec‖ < (1 : ℝ) / 10 ^ 6 ∧
      ‖finiteJetsOfVec (finiteJetsToVec certifiedComparator₂) -
        finiteJetsOfVec massInterpVec‖ < (1 : ℝ) / 10 ^ 6 := by
  have hsub (a b : Fin 20 → ℝ) :
      finiteJetsOfVec a - finiteJetsOfVec b = finiteJetsOfVec (a - b) := by
    refine lp.ext ?_
    funext i
    rfl
  constructor
  · have hs := (h.coord_error_sum).1
    rw [hsub, norm_finiteJetsOfVec]
    simpa [Pi.sub_apply, Real.norm_eq_abs] using hs
  · have hs := (h.coord_error_sum).2
    rw [hsub, norm_finiteJetsOfVec]
    simpa [Pi.sub_apply, Real.norm_eq_abs] using hs

theorem MatrixRowEnclosureBridge.comparator_l1_roundtrip (h : MatrixRowEnclosureBridge) :
    ‖certifiedComparator₁ - finiteJetsOfVec massInterpVec‖ < (1 : ℝ) / 10 ^ 6 ∧
      ‖certifiedComparator₂ - finiteJetsOfVec massInterpVec‖ < (1 : ℝ) / 10 ^ 6 := by
  have ⟨h1, h2⟩ := h.comparator_l1_close
  refine ⟨?_, ?_⟩
  · simpa [finiteJets_roundtrip] using h1
  · simpa [finiteJets_roundtrip] using h2

/-- Under the enclosure bridge the picked comparators sit inside the Schur finite
residual ball about the folded-mass vector. -/
theorem MatrixRowEnclosureBridge.inside_schur_ball (h : MatrixRowEnclosureBridge) :
    ‖certifiedComparator₁ - finiteJetsOfVec massInterpVec‖ < (1 : ℝ) / 10 ^ 5 ∧
      ‖certifiedComparator₂ - finiteJetsOfVec massInterpVec‖ < (1 : ℝ) / 10 ^ 5 := by
  obtain ⟨h1, h2⟩ := h.comparator_l1_roundtrip
  exact ⟨lt_trans h1 (by norm_num), lt_trans h2 (by norm_num)⟩

end Hyperu.Minorant
