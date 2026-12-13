module

public import Hyperu.Minorant.Interval
public import Hyperu.Minorant.Ansatz

@[expose] public section

/-! # The fourteen certified half-cells cover the finite band -/

open Set Hyperu.Minorant.Enclosure
namespace Hyperu.Minorant

def halfCellRows : List (ℕ × Enclosure) :=
  [(1, ofInt (-1)), (1, ofInt 1), (3, ofInt (-1)), (3, ofRat 1 2 (by decide)),
   (4, ofRat (-1) 2 (by decide)), (4, ofRat 3 2 (by decide)),
   (7, ofRat (-3) 2 (by decide)), (7, ofInt 1), (9, ofInt (-1)),
   (9, ofRat 3 2 (by decide)), (12, ofRat (-3) 2 (by decide)),
   (12, ofRat 1 2 (by decide)), (13, ofRat (-1) 2 (by decide)), (13, ofRat 3 2 (by decide))]

/-- Every point of the finite band uses one of the *actual* fourteen verifier rows.
`y` is a real number enclosed by its row and `t` is the Bernstein parameter. -/
theorem finite_cells_cover {s : ℝ} (hs : s ∈ Icc 0 14.5) :
    ∃ (m : ℕ) (Y : Enclosure) (y t : ℝ), (m, Y) ∈ halfCellRows ∧ m ∈ shellN ∧ Y.holds y ∧
      t ∈ Icc 0 1 ∧ s = m + y * t := by
  have cell (m : ℕ) (Y : Enclosure) (y : ℝ)
      (hY : (m,Y) ∈ halfCellRows) (hm : m ∈ shellN) (hy : Y.holds y) (hy0 : y ≠ 0)
      (ht : 0 ≤ (s - m) / y ∧ (s - m) / y ≤ 1) :
      ∃ (m : ℕ) (Y : Enclosure) (y t : ℝ), (m, Y) ∈ halfCellRows ∧ m ∈ shellN ∧
        Y.holds y ∧ t ∈ Icc 0 1 ∧ s = m + y * t :=
    ⟨m, Y, y, (s-m)/y, hY, hm, hy, ht, by field_simp [hy0]; ring⟩
  have h : s ∈ Icc 0 1 ∨ s ∈ Icc 1 2 ∨ s ∈ Icc 2 3 ∨ s ∈ Icc 3 3.5 ∨
      s ∈ Icc 3.5 4 ∨ s ∈ Icc 4 5.5 ∨ s ∈ Icc 5.5 7 ∨ s ∈ Icc 7 8 ∨
      s ∈ Icc 8 9 ∨ s ∈ Icc 9 10.5 ∨ s ∈ Icc 10.5 12 ∨ s ∈ Icc 12 12.5 ∨
      s ∈ Icc 12.5 13 ∨ s ∈ Icc 13 14.5 := by
    simp only [mem_Icc] at hs ⊢
    grind
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals rcases h with ⟨hl, hr⟩
  on_goal 14 => apply cell 13 (ofRat 3 2 (by decide)) (3/2)
  on_goal 13 => apply cell 13 (ofRat (-1) 2 (by decide)) (-1/2)
  on_goal 12 => apply cell 12 (ofRat 1 2 (by decide)) (1/2)
  on_goal 11 => apply cell 12 (ofRat (-3) 2 (by decide)) (-3/2)
  on_goal 10 => apply cell 9 (ofRat 3 2 (by decide)) (3/2)
  on_goal 9 => apply cell 9 (ofInt (-1)) (-1)
  on_goal 8 => apply cell 7 (ofInt 1) 1
  on_goal 7 => apply cell 7 (ofRat (-3) 2 (by decide)) (-3/2)
  on_goal 6 => apply cell 4 (ofRat 3 2 (by decide)) (3/2)
  on_goal 5 => apply cell 4 (ofRat (-1) 2 (by decide)) (-1/2)
  on_goal 4 => apply cell 3 (ofRat 1 2 (by decide)) (1/2)
  on_goal 3 => apply cell 3 (ofInt (-1)) (-1)
  on_goal 2 => apply cell 1 (ofInt 1) 1
  on_goal 1 => apply cell 1 (ofInt (-1)) (-1)
  all_goals first
    | solve | simp [halfCellRows]
    | solve | norm_num [shellN, shellResidues]
    | solve | norm_num [Enclosure.holds, ofInt, ofRat, scale]
    | solve | norm_num
    | constructor <;> norm_num at * <;> linarith

end Hyperu.Minorant
