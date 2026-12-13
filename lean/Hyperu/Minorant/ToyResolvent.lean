module

public import Hyperu.Minorant.Interval

@[expose] public section

/-!
# A short certificate.

The resolvent entry `(I - R)⁻¹₁₁` for `R = [[0, r], [r, 0]]` and `r = 63/500`
is `(1 - r²)⁻¹`. The four steps below enclose it and prove that it is `< 102/100`.
-/

namespace Hyperu.Minorant.Enclosure

/-- Step 1, input. `r = 63/500`. -/
def toyR : Enclosure := ofRat 63 500 (by norm_num)

lemma toyR_holds : toyR.holds ((63 : ℝ) / 500) :=
  ofRat_holds 63 500 (by norm_num)

/-- Step 1, square. -/
def toySq : Enclosure := toyR.mul toyR

lemma toySq_holds : toySq.holds (((63 : ℝ) / 500) ^ 2) := by
  simpa [toySq, pow_two] using mul_holds toyR_holds toyR_holds

/-- Step 2, subtract from 1. -/
def toyDenom : Enclosure := (ofInt 1).sub toySq

lemma toyDenom_holds : toyDenom.holds (1 - ((63 : ℝ) / 500) ^ 2) := by
  simpa [toyDenom] using sub_holds (ofInt_holds 1) toySq_holds

lemma toyDenom_pos : 0 < toyDenom.lo := by
  unfold toyDenom toySq toyR sub add neg mul cornerMin cornerMax ofInt ofRat scale
  decide +kernel

/-- Step 3, invert. -/
def toyEntry : Enclosure := toyDenom.invPos toyDenom_pos

lemma toyEntry_holds : toyEntry.holds ((1 - ((63 : ℝ) / 500) ^ 2)⁻¹) := by
  simpa [toyEntry] using invPos_holds toyDenom_pos toyDenom_holds

/-- The upper endpoint produced by the inversion. -/
theorem toyEntry_hi : toyEntry.hi =
    1016132113432860086737037202628937003873495616406062650641586 := by
  unfold toyEntry toyDenom toySq toyR invPos sub add neg mul cornerMin cornerMax ofInt ofRat scale
  decide +kernel

/-- Step 4. The enclosed entry lies strictly below `102/100`. -/
theorem toyResolvent_lt : (1 - ((63 : ℝ) / 500) ^ 2)⁻¹ < (102 : ℝ) / 100 := by
  refine lt_rat_of_hi (q := 100) (p := 102) (by norm_num) toyEntry_holds ?_
  rw [toyEntry_hi]
  unfold scale
  decide +kernel

end Hyperu.Minorant.Enclosure
