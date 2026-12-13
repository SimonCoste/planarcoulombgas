module

public import Hyperu.Minorant.SineBound
public import Hyperu.Minorant.Ansatz
public import Mathlib.Algebra.Order.Round

@[expose] public section

/-! # Choosing the node in the large-radius sign argument -/

open Set

namespace Hyperu.Minorant

def IsNearestZero (s m : ℝ) : Prop :=
  ∀ t, isMinorantZero t → |s - m| ≤ |s - t|

lemma exists_nearest_zero (s : ℝ) : ∃ m, isMinorantZero m ∧ IsNearestZero s m := by
  let k (a : ℕ) := round ((s - a) / 36)
  let pt (a : ℕ) : ℝ := a + 36 * (k a : ℝ)
  obtain ⟨a, ha, hbest⟩ := shellResidues.exists_min_image (fun a => |s - pt a|)
    ⟨0, by decide⟩
  refine ⟨pt a, ⟨a, ha, k a, rfl⟩, ?_⟩
  rintro _ ⟨b, hb, j, rfl⟩
  refine (hbest b hb).trans ?_
  have hr := round_le ((s - b) / 36) j
  have hid (l : ℤ) : |s - ((b : ℝ) + 36 * (l : ℝ))| = 36 * |(s - b) / 36 - l| := by
    calc
      _ = |36 * ((s - b) / 36 - l)| := by congr 1; ring
      _ = _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 36)]
  change |s - ((b : ℝ) + 36 * (k b : ℝ))| ≤ _
  rw [hid, hid]
  exact mul_le_mul_of_nonneg_left hr (by norm_num)

lemma positive_zero_shell {m : ℝ} (hm : isMinorantZero m) (hpos : 0 < m) :
    ∃ n ∈ shellN, m = n := by
  rcases hm with ⟨a, ha, k, rfl⟩
  have ha31 := residue_le_31 ha
  have hk : 0 ≤ k := by
    by_contra! h
    have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have ha' : (a : ℝ) ≤ 31 := by exact_mod_cast ha31
    linarith
  lift k to ℕ using hk
  push_cast at hpos ⊢
  refine ⟨a + 36 * k, ⟨?_, ?_⟩, by push_cast; ring⟩
  · exact_mod_cast hpos
  · simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : a < 36)] using ha

private lemma zero_excludes_ordinary_gap {a b : ℕ} (h36 : b ≤ 36)
    (hgap : ∀ c ∈ shellResidues, c ≤ a ∨ b ≤ c) {t : ℝ} (ht : isMinorantZero t) :
    t ≤ a ∨ (b : ℝ) ≤ t := by
  rcases ht with ⟨c, hc, k, rfl⟩
  have hc' : (c : ℝ) ≤ 31 := by exact_mod_cast residue_le_31 hc
  rcases lt_trichotomy k 0 with hk | hk | hk
  · left
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [Nat.cast_nonneg (α := ℝ) a]
  · subst k
    simpa using (show (c : ℝ) ≤ a ∨ (b : ℝ) ≤ c by exact_mod_cast hgap c hc)
  · right
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hb' : (b : ℝ) ≤ 36 := by exact_mod_cast h36
    linarith [Nat.cast_nonneg (α := ℝ) c]

private lemma nearest_in_cell {a n b : ℕ} {s : ℝ}
    (hab : a < n) (hnb : n < b) (hb : b ≤ 36)
    (ha : ∀ c ∈ shellResidues, c ≤ a ∨ n ≤ c)
    (hn : ∀ c ∈ shellResidues, c ≤ n ∨ b ≤ c)
    (hl : ((a : ℝ) + n) / 2 ≤ s) (hr : s ≤ ((n : ℝ) + b) / 2) :
    IsNearestZero s n := by
  intro t ht
  rcases zero_excludes_ordinary_gap (hnb.le.trans hb) ha ht with ht₁ | ht₁
  · rw [abs_le]
    constructor <;> linarith [le_abs_self (s - t), (show (a : ℝ) < n by exact_mod_cast hab)]
  · rcases zero_excludes_ordinary_gap hb hn ht with ht₂ | ht₂
    · rw [le_antisymm ht₁ ht₂]
    · rw [abs_le]
      constructor <;> linarith [neg_le_abs (s - t), (show (n : ℝ) < b by exact_mod_cast hnb)]

theorem nearest_middle {s : ℝ} (hs : s ∈ Icc 14.5 23) :
    ∃ n : ℕ, n ∈ shellN ∧ (n = 16 ∨ n = 19 ∨ n = 21) ∧ IsNearestZero s n := by
  by_cases h : s ≤ 17.5
  · refine ⟨16, by norm_num [shellN, shellResidues], Or.inl rfl, ?_⟩
    apply nearest_in_cell (a := 13) (b := 19) (by decide) (by decide) (by decide) (by decide) (by decide)
    · norm_num; linarith [hs.1]
    · norm_num; linarith
  by_cases h' : s ≤ 20
  · refine ⟨19, by norm_num [shellN, shellResidues], Or.inr (Or.inl rfl), ?_⟩
    apply nearest_in_cell (a := 16) (b := 21) (by decide) (by decide) (by decide) (by decide) (by decide)
    · norm_num; linarith
    · norm_num; linarith
  · refine ⟨21, by norm_num [shellN, shellResidues], Or.inr (Or.inr rfl), ?_⟩
    apply nearest_in_cell (a := 19) (b := 25) (by decide) (by decide) (by decide) (by decide) (by decide)
    · norm_num; linarith
    · norm_num; linarith [hs.2]

theorem nearest_far {s : ℝ} (hs : 23 < s) :
    ∃ n ∈ shellN, 25 ≤ n ∧ isMinorantZero n ∧ IsNearestZero s n := by
  obtain ⟨m, hm, hnear⟩ := exists_nearest_zero s
  have h := hnear 25 (zero_of_residue (n := 25) (by decide))
  have hm21 : (21 : ℝ) < m := by
    rcases le_total s 25 with hs' | hs'
    · rw [abs_of_nonpos (sub_nonpos.mpr hs')] at h
      linarith [le_abs_self (s - m)]
    · rw [abs_of_nonneg (sub_nonneg.mpr hs')] at h
      linarith [le_abs_self (s - m)]
  obtain ⟨n, hn, rfl⟩ := positive_zero_shell hm (by linarith)
  refine ⟨n, hn, ?_, hm, hnear⟩
  have h21 : 21 < n := by exact_mod_cast hm21
  by_contra! h25
  interval_cases n <;> norm_num [shellN, shellResidues] at hn

end Hyperu.Minorant
