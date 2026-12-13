module

public import Hyperu.Minorant.Lattice
public import Mathlib.Tactic

@[expose] public section

/-!
# Modulo-36 interpolation ansatz.

Rational parameters, the node set `f`, and the tail of `𝒩`.
-/

namespace Hyperu.Minorant

/-- Damping `h = 17/50` on the tail and on `P`. -/
def minorantH : ℚ := 17 / 50

/-- Damping `H = 27/50` on the finite nodes. -/
def minorantHH : ℚ := 27 / 50

/-- Gap `η = H - h = 1/5`. -/
def minorantEta : ℚ := 1 / 5

lemma minorantEta_eq : minorantEta = minorantHH - minorantH := by
  unfold minorantEta minorantHH minorantH
  norm_num

/-- Finite nodes `f ⊂ I`. -/
def minorantNodes : Finset ℕ := {1, 3, 4, 7, 9, 12, 13, 16, 19, 21}

lemma minorantNodes_card : minorantNodes.card = 10 := by
  decide

lemma minorantNodes_subset : minorantNodes ⊆ shellResidues := by
  decide

/-- `L = {0} ∪ f`. -/
def minorantL : Finset ℕ := insert 0 minorantNodes

lemma minorantL_card : minorantL.card = 11 := by
  decide

lemma zero_mem_minorantL : 0 ∈ minorantL := by
  simp [minorantL]

/-- Positive shells outside the finite nodes. -/
def minorantTail : Set ℕ := shellN \ (minorantNodes : Set ℕ)

lemma minorantTail_subset_shellN : minorantTail ⊆ shellN :=
  Set.diff_subset

/-- Fixed node value `c_{i,0} = 11/25`. -/
def minorantC0 : ℚ := 11 / 25

/-- Fixed node slope `d_{i,0} = 0`. -/
def minorantD0 : ℚ := 0

/-- Coefficient of the periodic tail on side 1. -/
def minorantC1 : ℚ := -3 / 500

/-- Coefficient of the periodic tail on side 2. -/
def minorantC2 : ℚ := 3 / 500

/-- Frequency spacing `t_j = j/18`. -/
def minorantFreq (j : ℤ) : ℚ := j / 18

/-- Radial coordinate `s = b ‖x‖²`. -/
noncomputable def minorantS (x : Plane) : ℝ := triB * ‖x‖ ^ 2

lemma minorantS_nonneg (x : Plane) : 0 ≤ minorantS x := by
  unfold minorantS
  exact mul_nonneg triB_pos.le (sq_nonneg _)

lemma minorantS_rotate (x : Plane) : minorantS (rotate x) = minorantS x := by
  simp [minorantS, norm_rotate]

lemma minorantS_neg (x : Plane) : minorantS (-x) = minorantS x := by
  simp [minorantS, norm_neg]

end Hyperu.Minorant
