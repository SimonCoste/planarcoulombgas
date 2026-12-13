module

public import Hyperu.Minorant.Barrier
public import Hyperu.Minorant.CertMid
public import Hyperu.Minorant.CertQNodes

@[expose] public section

/-!
# The sine barrier on every half-gap.

A nearest zero of `P` lies at most half a gap away. On that half-gap the
normalized product stays above both `Q_n` and the certified midpoint value, and
both of those exceed `0.054`. On `[14.5, 23]` the same comparison with the three
large nodes exceeds `3`.
-/

open Hyperu.Minorant

namespace Hyperu.Minorant

/-- A zero of the 36-periodic product: a shell residue, shifted by a period. -/
def isMinorantZero (t : ℝ) : Prop :=
  ∃ n ∈ shellResidues, ∃ k : ℤ, t = (n : ℝ) + 36 * (k : ℝ)

lemma minorantP_add_36 (s : ℝ) : minorantP (s + 36) = minorantP s := by
  unfold minorantP minorantKappa
  refine Finset.prod_congr rfl ?_
  intro a _
  have hangle : Real.pi / 36 * (s + 36 - a) = Real.pi / 36 * (s - a) + Real.pi := by ring
  rw [hangle, Real.sin_add_pi]
  ring

lemma minorantP_period_nat (k : ℕ) (s : ℝ) : minorantP (s + 36 * (k : ℝ)) = minorantP s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hshift : s + 36 * ((k + 1 : ℕ) : ℝ) = (s + 36 * (k : ℝ)) + 36 := by
      rw [Nat.cast_succ]
      ring
    rw [hshift, minorantP_add_36, ih]

lemma minorantP_period_neg (k : ℕ) (s : ℝ) : minorantP (s - 36 * (k : ℝ)) = minorantP s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := minorantP_add_36 (s - 36 * ((k + 1 : ℕ) : ℝ))
    have hshift : s - 36 * ((k + 1 : ℕ) : ℝ) + 36 = s - 36 * (k : ℝ) := by
      rw [Nat.cast_succ]
      ring
    rw [hshift] at hstep
    exact hstep.symm.trans ih

lemma minorantP_period (k : ℤ) (s : ℝ) : minorantP (s + 36 * (k : ℝ)) = minorantP s := by
  cases k with
  | ofNat n =>
    simpa using minorantP_period_nat n s
  | negSucc n =>
    have hcast : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      simp [Int.cast_negSucc]
    rw [hcast]
    have harg : s + 36 * (-((n + 1 : ℕ) : ℝ)) = s - 36 * ((n + 1 : ℕ) : ℝ) := by ring
    rw [harg]
    exact minorantP_period_neg (n + 1) s

theorem residue_le_31 {c : ℕ} (hc : c ∈ shellResidues) : c ≤ 31 := by
  revert c hc
  decide

lemma kappa_span {d : ℝ} (_hd0 : 0 ≤ d) (hd : d ≤ (5 : ℝ) / 2) :
    minorantKappa * d < Real.pi := by
  unfold minorantKappa
  have hlt : d / 36 < 1 := by linarith
  calc
    Real.pi / 36 * d = Real.pi * (d / 36) := by ring
    _ < Real.pi * 1 := mul_lt_mul_of_pos_left hlt Real.pi_pos
    _ = Real.pi := by ring

lemma nearest_le_mid {s n next : ℝ} (hnext : n < next) (hs : n ≤ s)
    (hnear : |s - n| ≤ |s - next|) : s ≤ (n + next) / 2 := by
  by_cases h : s ≤ next
  · have h1 : |s - n| = s - n := abs_of_nonneg (sub_nonneg.mpr hs)
    have h2 : |s - next| = next - s := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr h)
    rw [h1, h2] at hnear
    linarith
  · have hgt : next < s := lt_of_not_ge h
    have h1 : |s - n| = s - n := abs_of_nonneg (sub_nonneg.mpr hs)
    have h2 : |s - next| = s - next := abs_of_nonneg (sub_nonneg.mpr hgt.le)
    rw [h1, h2] at hnear
    linarith

lemma nearest_ge_mid {s n prev : ℝ} (hprev : prev < n) (hs : s ≤ n)
    (hnear : |s - n| ≤ |s - prev|) : (prev + n) / 2 ≤ s := by
  by_cases h : prev ≤ s
  · have h1 : |s - n| = n - s := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hs)
    have h2 : |s - prev| = s - prev := abs_of_nonneg (sub_nonneg.mpr h)
    rw [h1, h2] at hnear
    linarith
  · have hlt : s < prev := lt_of_not_ge h
    have h1 : |s - n| = n - s := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hs)
    have h2 : |s - prev| = prev - s := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hlt.le)
    rw [h1, h2] at hnear
    linarith

/-- No shell sine vanishes on an open gap between consecutive residues. -/
lemma sin_ne_on_gap {a0 a1 : ℕ} (ha1 : a1 ≤ 36) (_hgap : a0 < a1)
    (hcover : ∀ c ∈ shellResidues, c ≤ a0 ∨ a1 ≤ c) {t : ℝ}
    (ht0 : (a0 : ℝ) < t) (ht1 : t < (a1 : ℝ)) {c : ℕ} (hc : c ∈ shellResidues) :
    Real.sin (minorantKappa * (t - c)) ≠ 0 := by
  intro hzero
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hzero
  unfold minorantKappa at hn
  have hdiff : t - (c : ℝ) = (n : ℝ) * 36 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi] at hn
    linarith
  have hlow : -(36 : ℝ) < t - c := by
    have hc31 : (c : ℝ) ≤ 31 := by exact_mod_cast residue_le_31 hc
    have ht : 0 ≤ t := by linarith [show (0 : ℝ) ≤ a0 by exact_mod_cast Nat.zero_le a0]
    linarith
  have hhigh : t - c < 36 := by
    have ht : t < 36 := by
      have : (a1 : ℝ) ≤ 36 := by exact_mod_cast ha1
      linarith
    have hc0 : 0 ≤ (c : ℝ) := by exact_mod_cast Nat.zero_le c
    linarith
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_trichotomy n 0 with hneg | rfl | hpos
    · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hneg)
      have : (n : ℝ) * 36 ≤ -36 := by nlinarith
      linarith
    · exact hne rfl
    · have hge : (1 : ℤ) ≤ n := Int.add_one_le_iff.mpr hpos
      have : (36 : ℝ) ≤ (n : ℝ) * 36 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hge
        nlinarith
      linarith
  have hzero' : t = (c : ℝ) := by
    rw [hn0] at hdiff
    simp at hdiff
    linarith
  have hbad := hcover c hc
  rcases hbad with hle | hge
  · have : (c : ℝ) ≤ a0 := by exact_mod_cast hle
    linarith
  · have : (a1 : ℝ) ≤ c := by exact_mod_cast hge
    linarith

/-- The half-gap to the right of `a0` stays above the common floor. -/
lemma rightHalf_gt {a0 a1 : ℕ} {target : ℝ} (hm : a0 ∈ shellResidues) (hgap : a0 < a1)
    (ha1 : a1 ≤ 36) (hspan : a1 ≤ a0 + 5)
    (hcover : ∀ c ∈ shellResidues, c ≤ a0 ∨ a1 ≤ c) (htarget : 0 < target)
    (hQ : target < minorantQN a0)
    (hmid : target < (4 : ℝ) * minorantP (((a0 : ℝ) + (a1 : ℝ)) / 2) /
      (((a1 - a0 : ℕ) : ℝ) ^ 2))
    {s : ℝ} (hs0 : (a0 : ℝ) < s) (hs1 : s ≤ ((a0 : ℝ) + (a1 : ℝ)) / 2) :
    target * (s - (a0 : ℝ)) ^ 2 < minorantP s := by
  set mid : ℝ := ((a0 : ℝ) + (a1 : ℝ)) / 2
  have ha : (a0 : ℝ) < a1 := by exact_mod_cast hgap
  have hmid_gt : (a0 : ℝ) < mid := by dsimp [mid]; linarith
  have hmid_lt : mid < (a1 : ℝ) := by dsimp [mid]; linarith
  have hhalf : ((a1 - a0 : ℕ) : ℝ) / 2 ≤ (5 : ℝ) / 2 := by
    have hgapn : a1 - a0 ≤ 5 := by omega
    have hcast : ((a1 - a0 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast hgapn
    linarith
  have hsub : mid - (a0 : ℝ) = ((a1 - a0 : ℕ) : ℝ) / 2 := by
    have hcast : ((a1 - a0 : ℕ) : ℝ) = (a1 : ℝ) - a0 := Nat.cast_sub hgap.le
    dsimp [mid]
    rw [hcast]
    ring
  have hden_mid : (mid - (a0 : ℝ)) ^ 2 = ((a1 - a0 : ℕ) : ℝ) ^ 2 / 4 := by
    rw [hsub]
    ring
  have hratio : minorantP mid / (mid - (a0 : ℝ)) ^ 2 =
      (4 : ℝ) * minorantP mid / ((a1 - a0 : ℕ) : ℝ) ^ 2 := by
    rw [hden_mid]
    field_simp
  have hmid' : target < minorantP mid / (mid - (a0 : ℝ)) ^ 2 := by
    rw [hratio]
    simpa [mid] using hmid
  have hsin : ∀ t, (a0 : ℝ) < t → t ≤ mid → ∀ c ∈ shellResidues,
      Real.sin (minorantKappa * (t - c)) ≠ 0 := by
    intro t ht0 ht1 c hc
    exact sin_ne_on_gap ha1 hgap hcover ht0 (lt_of_le_of_lt ht1 hmid_lt) hc
  have hsπ : ∀ t, (a0 : ℝ) < t → t ≤ mid → minorantKappa * (t - (a0 : ℝ)) < Real.pi := by
    intro t ht0 ht1
    refine kappa_span (sub_nonneg.mpr ht0.le) ?_
    have : t - (a0 : ℝ) ≤ mid - a0 := by linarith
    linarith
  have hbound := halfGap_lower hm hmid_gt hs0 hs1 hsin hsπ (lt_trans htarget hQ)
    (lt_trans htarget hmid')
  have hmin : target < minorantP s / (s - (a0 : ℝ)) ^ 2 :=
    lt_of_lt_of_le (lt_min hQ hmid') hbound
  have hden : 0 < (s - (a0 : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs0.ne')
  exact (lt_div_iff₀ hden).mp hmin

/-- The half-gap to the left of `a1` stays above the common floor. -/
lemma leftHalf_gt {a0 a1 : ℕ} {target : ℝ} (hm : a1 ∈ shellResidues) (hgap : a0 < a1)
    (ha1 : a1 ≤ 36) (hspan : a1 ≤ a0 + 5)
    (hcover : ∀ c ∈ shellResidues, c ≤ a0 ∨ a1 ≤ c) (htarget : 0 < target)
    (hQ : target < minorantQN a1)
    (hmid : target < (4 : ℝ) * minorantP (((a0 : ℝ) + (a1 : ℝ)) / 2) /
      (((a1 - a0 : ℕ) : ℝ) ^ 2))
    {s : ℝ} (hs0 : ((a0 : ℝ) + (a1 : ℝ)) / 2 ≤ s) (hs1 : s < (a1 : ℝ)) :
    target * (s - (a1 : ℝ)) ^ 2 < minorantP s := by
  set mid : ℝ := ((a0 : ℝ) + (a1 : ℝ)) / 2
  have ha : (a0 : ℝ) < a1 := by exact_mod_cast hgap
  have hmid_gt : (a0 : ℝ) < mid := by dsimp [mid]; linarith
  have hmid_lt : mid < (a1 : ℝ) := by dsimp [mid]; linarith
  have hhalf : ((a1 - a0 : ℕ) : ℝ) / 2 ≤ (5 : ℝ) / 2 := by
    have hgapn : a1 - a0 ≤ 5 := by omega
    have hcast : ((a1 - a0 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast hgapn
    linarith
  have hsub : (a1 : ℝ) - mid = ((a1 - a0 : ℕ) : ℝ) / 2 := by
    have hcast : ((a1 - a0 : ℕ) : ℝ) = (a1 : ℝ) - a0 := Nat.cast_sub hgap.le
    dsimp [mid]
    rw [hcast]
    ring
  have hden_mid : (mid - (a1 : ℝ)) ^ 2 = ((a1 - a0 : ℕ) : ℝ) ^ 2 / 4 := by
    have : mid - (a1 : ℝ) = -((a1 : ℝ) - mid) := by ring
    rw [this, hsub]
    ring
  have hratio : minorantP mid / (mid - (a1 : ℝ)) ^ 2 =
      (4 : ℝ) * minorantP mid / ((a1 - a0 : ℕ) : ℝ) ^ 2 := by
    rw [hden_mid]
    field_simp
  have hmid' : target < minorantP mid / (mid - (a1 : ℝ)) ^ 2 := by
    rw [hratio]
    simpa [mid] using hmid
  have hsin : ∀ t, mid ≤ t → t < (a1 : ℝ) → ∀ c ∈ shellResidues,
      Real.sin (minorantKappa * (t - c)) ≠ 0 := by
    intro t ht0 ht1 c hc
    exact sin_ne_on_gap ha1 hgap hcover (lt_of_lt_of_le hmid_gt ht0) ht1 hc
  have hsπ : ∀ t, mid ≤ t → t < (a1 : ℝ) →
      minorantKappa * ((a1 : ℝ) - t) < Real.pi := by
    intro t ht0 ht1
    refine kappa_span (sub_nonneg.mpr ht1.le) ?_
    have : (a1 : ℝ) - t ≤ (a1 : ℝ) - mid := by linarith
    linarith
  have hbound := halfGap_lower_left hm hmid_lt hs1 hs0 hsin hsπ (lt_trans htarget hQ)
    (lt_trans htarget hmid')
  have hmin : target < minorantP s / (s - (a1 : ℝ)) ^ 2 :=
    lt_of_lt_of_le (lt_min hQ hmid') hbound
  have hden : 0 < (s - (a1 : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs1.ne)
  exact (lt_div_iff₀ hden).mp hmin

lemma floor_lt_Q {n : ℕ} (h : (157 : ℝ) / 1000 < minorantQN n) :
    ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) < minorantQN n := by
  calc
    ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) < (157 : ℝ) / 1000 := by norm_num
    _ < minorantQN n := h

lemma floor_pos : (0 : ℝ) < ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) := by norm_num

lemma three_pos : (0 : ℝ) < 3 := by norm_num

/-- The left half-gap of the node `0`, reaching the midpoint with residue `31`. -/
lemma leftZero_gt {target : ℝ} (htarget : 0 < target) (hQ : target < minorantQN 0)
    (hmid : target < (4 : ℝ) * minorantP ((((31 : ℕ) : ℝ) + ((36 : ℕ) : ℝ)) / 2) /
      (((5 : ℕ) : ℝ) ^ 2))
    {s : ℝ} (hs0 : -(5 : ℝ) / 2 ≤ s) (hs1 : s < ((0 : ℕ) : ℝ)) :
    target * (s - ((0 : ℕ) : ℝ)) ^ 2 < minorantP s := by
  have hratio : minorantP (-(5 : ℝ) / 2) / (-(5 : ℝ) / 2) ^ 2 =
      (4 : ℝ) * minorantP ((((31 : ℕ) : ℝ) + ((36 : ℕ) : ℝ)) / 2) / (((5 : ℕ) : ℝ) ^ 2) := by
    have hper := minorantP_add_36 (-(5 : ℝ) / 2)
    have hpt : (-(5 : ℝ) / 2) + 36 = (((31 : ℕ) : ℝ) + ((36 : ℕ) : ℝ)) / 2 := by norm_num
    have hden : (-(5 : ℝ) / 2) ^ 2 = (((5 : ℕ) : ℝ) ^ 2) / 4 := by norm_num
    rw [hpt] at hper
    rw [← hper, hden]
    field_simp
  have hmid' : target < minorantP (-(5 : ℝ) / 2) / (-(5 : ℝ) / 2 - 0) ^ 2 := by
    have : (-(5 : ℝ) / 2 - 0) ^ 2 = (-(5 : ℝ) / 2) ^ 2 := by ring
    rw [this, hratio]
    exact hmid
  have hsin : ∀ t, -(5 : ℝ) / 2 ≤ t → t < 0 → ∀ c ∈ shellResidues,
      Real.sin (minorantKappa * (t - c)) ≠ 0 := by
    intro t ht0 ht1 c hc hzero
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hzero
    unfold minorantKappa at hn
    have hdiff : t - (c : ℝ) = (n : ℝ) * 36 := by
      field_simp [Real.pi_ne_zero] at hn
      linarith
    have hlow : -(36 : ℝ) < t - c := by
      have hc31 : (c : ℝ) ≤ 31 := by exact_mod_cast residue_le_31 hc
      linarith
    have hhigh : t - c < 0 := by
      have hc0 : 0 ≤ (c : ℝ) := by exact_mod_cast Nat.zero_le c
      linarith
    have hn0 : n = 0 := by
      rcases lt_trichotomy n 0 with hneg | rfl | hpos
      · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hneg)
        have : (n : ℝ) * 36 ≤ -36 := by nlinarith
        linarith
      · exact rfl
      · have hge : (1 : ℤ) ≤ n := Int.add_one_le_iff.mpr hpos
        have : (36 : ℝ) ≤ (n : ℝ) * 36 := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hge
          nlinarith
        linarith
    simp [hn0] at hdiff
    linarith
  have hsπ : ∀ t, -(5 : ℝ) / 2 ≤ t → t < 0 → minorantKappa * (0 - t) < Real.pi := by
    intro t ht0 ht1
    refine kappa_span ?_ ?_
    · linarith
    · linarith
  have hzeroCast : (0 : ℝ) = ((0 : ℕ) : ℝ) := by norm_num
  have hb : -(5 : ℝ) / 2 < ((0 : ℕ) : ℝ) := by norm_num
  have hs1' : s < ((0 : ℕ) : ℝ) := hs1
  have hsin' : ∀ t, -(5 : ℝ) / 2 ≤ t → t < ((0 : ℕ) : ℝ) → ∀ c ∈ shellResidues,
      Real.sin (minorantKappa * (t - c)) ≠ 0 := by
    intro t ht0 ht1
    have ht1' : t < 0 := by
      rw [← hzeroCast] at ht1
      exact ht1
    exact hsin t ht0 ht1'
  have hsπ' : ∀ t, -(5 : ℝ) / 2 ≤ t → t < ((0 : ℕ) : ℝ) →
      minorantKappa * (((0 : ℕ) : ℝ) - t) < Real.pi := by
    intro t ht0 ht1
    have ht1' : t < 0 := by
      rw [← hzeroCast] at ht1
      exact ht1
    have hπ := hsπ t ht0 ht1'
    rw [hzeroCast] at hπ
    exact hπ
  have hmid'' : target < minorantP (-(5 : ℝ) / 2) / (-(5 : ℝ) / 2 - ((0 : ℕ) : ℝ)) ^ 2 := by
    rw [← hzeroCast]
    exact hmid'
  have hbound := halfGap_lower_left (m := 0) (b := -(5 : ℝ) / 2) (by decide) hb hs1' hs0
    hsin' hsπ' (lt_trans htarget hQ) (lt_trans htarget hmid'')
  have hmid0 := hmid'
  rw [hzeroCast] at hmid0
  have hmin : target < minorantP s / (s - ((0 : ℕ) : ℝ)) ^ 2 :=
    lt_of_lt_of_le (lt_min hQ hmid0) hbound
  have hden : 0 < (s - ((0 : ℕ) : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs1.ne)
  exact (lt_div_iff₀ hden).mp hmin

lemma zero_of_residue {n : ℕ} (hn : n ∈ shellResidues) : isMinorantZero (n : ℝ) :=
  ⟨n, hn, 0, by simp⟩

lemma weaken_mid {r : ℝ} {p q : ℤ}
    (hcmp : ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) < ((p : ℤ) : ℝ) / ((q : ℤ) : ℝ))
    (hr : ((p : ℤ) : ℝ) / ((q : ℤ) : ℝ) < r) :
    ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) < r :=
  lt_trans hcmp hr

lemma weaken_three {r : ℝ} {p q : ℤ}
    (hcmp : (3 : ℝ) < ((p : ℤ) : ℝ) / ((q : ℤ) : ℝ))
    (hr : ((p : ℤ) : ℝ) / ((q : ℤ) : ℝ) < r) :
    (3 : ℝ) < r :=
  lt_trans hcmp hr

lemma goRight {n next : ℕ} {s : ℝ} (hn : n ∈ shellResidues) (hgap : n < next)
    (hnext : next ≤ 36) (hspan : next ≤ n + 5)
    (hcover : ∀ c ∈ shellResidues, c ≤ n ∨ next ≤ c)
    (hQ : (157 : ℝ) / 1000 < minorantQN n) {p q : ℤ}
    (hcmp : ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) < ((p : ℤ) : ℝ) / ((q : ℤ) : ℝ))
    (hmid : ((p : ℤ) : ℝ) / ((q : ℤ) : ℝ) <
      (4 : ℝ) * minorantP (((n : ℝ) + (next : ℝ)) / 2) / (((next - n : ℕ) : ℝ) ^ 2))
    (hs : (n : ℝ) < s) (hup : s ≤ ((n : ℝ) + (next : ℝ)) / 2) :
    ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) * (s - (n : ℝ)) ^ 2 < minorantP s :=
  rightHalf_gt hn hgap hnext hspan hcover floor_pos (floor_lt_Q hQ) (weaken_mid hcmp hmid) hs hup

lemma goLeft {prev n : ℕ} {s : ℝ} (hn : n ∈ shellResidues) (hgap : prev < n)
    (hnext : n ≤ 36) (hspan : n ≤ prev + 5)
    (hcover : ∀ c ∈ shellResidues, c ≤ prev ∨ n ≤ c)
    (hQ : (157 : ℝ) / 1000 < minorantQN n) {p q : ℤ}
    (hcmp : ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) < ((p : ℤ) : ℝ) / ((q : ℤ) : ℝ))
    (hmid : ((p : ℤ) : ℝ) / ((q : ℤ) : ℝ) <
      (4 : ℝ) * minorantP (((prev : ℝ) + (n : ℝ)) / 2) / (((n - prev : ℕ) : ℝ) ^ 2))
    (hlow : ((prev : ℝ) + (n : ℝ)) / 2 ≤ s) (hs : s < (n : ℝ)) :
    ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) * (s - (n : ℝ)) ^ 2 < minorantP s :=
  leftHalf_gt hn hgap hnext hspan hcover floor_pos (floor_lt_Q hQ) (weaken_mid hcmp hmid) hlow hs

lemma goRightFloor {n next : ℕ} {s : ℝ} (hn : n ∈ shellResidues) (hgap : n < next)
    (hnext : next ≤ 36) (hspan : next ≤ n + 5)
    (hcover : ∀ c ∈ shellResidues, c ≤ n ∨ next ≤ c)
    (hQ : (157 : ℝ) / 1000 < minorantQN n)
    (hmid : ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) <
      (4 : ℝ) * minorantP (((n : ℝ) + (next : ℝ)) / 2) / (((next - n : ℕ) : ℝ) ^ 2))
    (hs : (n : ℝ) < s) (hup : s ≤ ((n : ℝ) + (next : ℝ)) / 2) :
    ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) * (s - (n : ℝ)) ^ 2 < minorantP s :=
  rightHalf_gt hn hgap hnext hspan hcover floor_pos (floor_lt_Q hQ) hmid hs hup

lemma goLeftFloor {prev n : ℕ} {s : ℝ} (hn : n ∈ shellResidues) (hgap : prev < n)
    (hnext : n ≤ 36) (hspan : n ≤ prev + 5)
    (hcover : ∀ c ∈ shellResidues, c ≤ prev ∨ n ≤ c)
    (hQ : (157 : ℝ) / 1000 < minorantQN n)
    (hmid : ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) <
      (4 : ℝ) * minorantP (((prev : ℝ) + (n : ℝ)) / 2) / (((n - prev : ℕ) : ℝ) ^ 2))
    (hlow : ((prev : ℝ) + (n : ℝ)) / 2 ≤ s) (hs : s < (n : ℝ)) :
    ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) * (s - (n : ℝ)) ^ 2 < minorantP s :=
  leftHalf_gt hn hgap hnext hspan hcover floor_pos (floor_lt_Q hQ) hmid hlow hs

/-- Natural-number cast, so a literal node agrees with `(n : ℝ)`. -/
abbrev z (k : ℕ) : ℝ := k

theorem sine_barrier_node {n : ℕ} (hn : n ∈ shellResidues) {s : ℝ}
    (hnear : ∀ t, isMinorantZero t → |s - (n : ℝ)| ≤ |s - t|) (hs : s ≠ (n : ℝ)) :
    ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) * (s - (n : ℝ)) ^ 2 < minorantP s := by
  fin_cases hn
  · have hR := hnear (z 1) (zero_of_residue (n := 1) (by decide))
    have hL := hnear (-(5 : ℝ)) ⟨31, by decide, -1, by norm_num⟩
    rcases le_total (z 0) s with hs0 | hs0
    · have hs' : z 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 0 < z 1) hs0 hR
      exact goRight (n := 0) (next := 1) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_zero_range.1 (by norm_num) midRatio_0_1 hs' hup
    · have hs' : s < z 0 := lt_of_le_of_ne hs0 hs
      have hlow := nearest_ge_mid (by norm_num : -(5 : ℝ) < z 0) hs0 hL
      have hlow' : -(5 : ℝ) / 2 ≤ s := by
        have hz0 : z 0 = 0 := by simp [z]
        rw [hz0] at hlow
        have : (-(5 : ℝ) + 0) / 2 = -(5 : ℝ) / 2 := by ring
        rwa [this] at hlow
      exact leftZero_gt floor_pos (floor_lt_Q minorantQN_zero_range.1)
        (weaken_mid (by norm_num) midRatio_31_36) hlow' hs'
  · have hL := hnear (z 0) (zero_of_residue (n := 0) (by decide))
    have hR := hnear (z 3) (zero_of_residue (n := 3) (by decide))
    rcases le_total s (z 1) with hsle | hsge
    · have hs' : s < z 1 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 0 < z 1) hsle hL
      exact goLeft (prev := 0) (n := 1) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_one_range.1 (by norm_num) midRatio_0_1 hlow hs'
    · have hs' : z 1 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 1 < z 3) hsge hR
      exact goRight (n := 1) (next := 3) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_one_range.1 (by norm_num) midRatio_1_3 hs' hup
  · have hL := hnear (z 1) (zero_of_residue (n := 1) (by decide))
    have hR := hnear (z 4) (zero_of_residue (n := 4) (by decide))
    rcases le_total s (z 3) with hsle | hsge
    · have hs' : s < z 3 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 1 < z 3) hsle hL
      exact goLeft (prev := 1) (n := 3) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_three_range.1 (by norm_num) midRatio_1_3 hlow hs'
    · have hs' : z 3 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 3 < z 4) hsge hR
      exact goRightFloor (n := 3) (next := 4) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_three_range.1 midRatio_3_4 hs' hup
  · have hL := hnear (z 3) (zero_of_residue (n := 3) (by decide))
    have hR := hnear (z 7) (zero_of_residue (n := 7) (by decide))
    rcases le_total s (z 4) with hsle | hsge
    · have hs' : s < z 4 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 3 < z 4) hsle hL
      exact goLeftFloor (prev := 3) (n := 4) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_four_range.1 midRatio_3_4 hlow hs'
    · have hs' : z 4 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 4 < z 7) hsge hR
      exact goRight (n := 4) (next := 7) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_four_range.1 (by norm_num) midRatio_4_7 hs' hup
  · have hL := hnear (z 4) (zero_of_residue (n := 4) (by decide))
    have hR := hnear (z 9) (zero_of_residue (n := 9) (by decide))
    rcases le_total s (z 7) with hsle | hsge
    · have hs' : s < z 7 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 4 < z 7) hsle hL
      exact goLeft (prev := 4) (n := 7) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_seven_range.1 (by norm_num) midRatio_4_7 hlow hs'
    · have hs' : z 7 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 7 < z 9) hsge hR
      exact goRight (n := 7) (next := 9) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_seven_range.1 (by norm_num) midRatio_7_9 hs' hup
  · have hL := hnear (z 7) (zero_of_residue (n := 7) (by decide))
    have hR := hnear (z 12) (zero_of_residue (n := 12) (by decide))
    rcases le_total s (z 9) with hsle | hsge
    · have hs' : s < z 9 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 7 < z 9) hsle hL
      exact goLeft (prev := 7) (n := 9) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_nine_range.1 (by norm_num) midRatio_7_9 hlow hs'
    · have hs' : z 9 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 9 < z 12) hsge hR
      exact goRight (n := 9) (next := 12) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_nine_range.1 (by norm_num) midRatio_9_12 hs' hup
  · have hL := hnear (z 9) (zero_of_residue (n := 9) (by decide))
    have hR := hnear (z 13) (zero_of_residue (n := 13) (by decide))
    rcases le_total s (z 12) with hsle | hsge
    · have hs' : s < z 12 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 9 < z 12) hsle hL
      exact goLeft (prev := 9) (n := 12) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_twelve_range.1 (by norm_num) midRatio_9_12 hlow hs'
    · have hs' : z 12 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 12 < z 13) hsge hR
      exact goRight (n := 12) (next := 13) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_twelve_range.1 (by norm_num) midRatio_12_13 hs' hup
  · have hL := hnear (z 12) (zero_of_residue (n := 12) (by decide))
    have hR := hnear (z 16) (zero_of_residue (n := 16) (by decide))
    rcases le_total s (z 13) with hsle | hsge
    · have hs' : s < z 13 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 12 < z 13) hsle hL
      exact goLeft (prev := 12) (n := 13) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_thirteen_range.1 (by norm_num) midRatio_12_13 hlow hs'
    · have hs' : z 13 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 13 < z 16) hsge hR
      exact goRight (n := 13) (next := 16) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_thirteen_range.1 (by norm_num) midRatio_13_16 hs' hup
  · have hL := hnear (z 13) (zero_of_residue (n := 13) (by decide))
    have hR := hnear (z 19) (zero_of_residue (n := 19) (by decide))
    rcases le_total s (z 16) with hsle | hsge
    · have hs' : s < z 16 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 13 < z 16) hsle hL
      exact goLeft (prev := 13) (n := 16) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_sixteen_range.1 (by norm_num) midRatio_13_16 hlow hs'
    · have hs' : z 16 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 16 < z 19) hsge hR
      exact goRight (n := 16) (next := 19) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_sixteen_range.1 (by norm_num) midRatio_16_19 hs' hup
  · have hL := hnear (z 16) (zero_of_residue (n := 16) (by decide))
    have hR := hnear (z 21) (zero_of_residue (n := 21) (by decide))
    rcases le_total s (z 19) with hsle | hsge
    · have hs' : s < z 19 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 16 < z 19) hsle hL
      exact goLeft (prev := 16) (n := 19) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_nineteen_range.1 (by norm_num) midRatio_16_19 hlow hs'
    · have hs' : z 19 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 19 < z 21) hsge hR
      exact goRight (n := 19) (next := 21) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_nineteen_range.1 (by norm_num) midRatio_19_21 hs' hup
  · have hL := hnear (z 19) (zero_of_residue (n := 19) (by decide))
    have hR := hnear (z 25) (zero_of_residue (n := 25) (by decide))
    rcases le_total s (z 21) with hsle | hsge
    · have hs' : s < z 21 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 19 < z 21) hsle hL
      exact goLeft (prev := 19) (n := 21) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_twentyone_range.1 (by norm_num) midRatio_19_21 hlow hs'
    · have hs' : z 21 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 21 < z 25) hsge hR
      exact goRight (n := 21) (next := 25) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_twentyone_range.1 (by norm_num) midRatio_21_25 hs' hup
  · have hL := hnear (z 21) (zero_of_residue (n := 21) (by decide))
    have hR := hnear (z 27) (zero_of_residue (n := 27) (by decide))
    rcases le_total s (z 25) with hsle | hsge
    · have hs' : s < z 25 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 21 < z 25) hsle hL
      exact goLeft (prev := 21) (n := 25) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_twentyfive_range.1 (by norm_num) midRatio_21_25 hlow hs'
    · have hs' : z 25 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 25 < z 27) hsge hR
      exact goRight (n := 25) (next := 27) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_twentyfive_range.1 (by norm_num) midRatio_25_27 hs' hup
  · have hL := hnear (z 25) (zero_of_residue (n := 25) (by decide))
    have hR := hnear (z 28) (zero_of_residue (n := 28) (by decide))
    rcases le_total s (z 27) with hsle | hsge
    · have hs' : s < z 27 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 25 < z 27) hsle hL
      exact goLeft (prev := 25) (n := 27) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_twentyseven_range.1 (by norm_num) midRatio_25_27 hlow hs'
    · have hs' : z 27 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 27 < z 28) hsge hR
      exact goRight (n := 27) (next := 28) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_twentyseven_range.1 (by norm_num) midRatio_27_28 hs' hup
  · have hL := hnear (z 27) (zero_of_residue (n := 27) (by decide))
    have hR := hnear (z 31) (zero_of_residue (n := 31) (by decide))
    rcases le_total s (z 28) with hsle | hsge
    · have hs' : s < z 28 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 27 < z 28) hsle hL
      exact goLeft (prev := 27) (n := 28) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_twentyeight_range.1 (by norm_num) midRatio_27_28 hlow hs'
    · have hs' : z 28 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 28 < z 31) hsge hR
      exact goRight (n := 28) (next := 31) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_twentyeight_range.1 (by norm_num) midRatio_28_31 hs' hup
  · have hL := hnear (z 28) (zero_of_residue (n := 28) (by decide))
    have hR := hnear (z 36) ⟨0, by decide, 1, by norm_num⟩
    rcases le_total s (z 31) with hsle | hsge
    · have hs' : s < z 31 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 28 < z 31) hsle hL
      exact goLeft (prev := 28) (n := 31) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_thirtyone_range.1 (by norm_num) midRatio_28_31 hlow hs'
    · have hs' : z 31 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 31 < z 36) hsge hR
      exact goRight (n := 31) (next := 36) (by decide) (by decide) (by decide) (by decide)
        (by decide) minorantQN_thirtyone_range.1 (by norm_num) midRatio_31_36 hs' hup

/-- Every nearest zero controls `P` by the floor `0.054`. -/
theorem sine_barrier {s m : ℝ} (hz : isMinorantZero m)
    (hnear : ∀ t, isMinorantZero t → |s - m| ≤ |s - t|) (hs : s ≠ m) :
    ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) * (s - m) ^ 2 < minorantP s := by
  obtain ⟨n, hn, k, hk⟩ := hz
  set s' : ℝ := s - 36 * (k : ℝ)
  have hs' : s' ≠ (n : ℝ) := by
    intro heq
    apply hs
    rw [hk]
    have : s = s' + 36 * (k : ℝ) := by
      dsimp [s']
      ring
    rw [this, heq]
  have hnear' : ∀ t, isMinorantZero t → |s' - (n : ℝ)| ≤ |s' - t| := by
    intro t ht
    obtain ⟨n', hn', k', hk'⟩ := ht
    have htshift : isMinorantZero (t + 36 * (k : ℝ)) :=
      ⟨n', hn', k' + k, by rw [hk']; simp [Int.cast_add]; ring⟩
    have h := hnear _ htshift
    have hm : s - m = s' - (n : ℝ) := by rw [hk]; dsimp [s']; ring
    have ht' : s - (t + 36 * (k : ℝ)) = s' - t := by dsimp [s']; ring
    rw [hm, ht'] at h
    exact h
  have hnode := sine_barrier_node hn hnear' hs'
  have hdist : s - m = s' - (n : ℝ) := by rw [hk]; dsimp [s']; ring
  have hper : minorantP s' = minorantP s := by
    have harg : s' = s + 36 * ((-k : ℤ) : ℝ) := by
      dsimp [s']
      rw [Int.cast_neg]
      ring
    rw [harg]
    exact minorantP_period (-k) s
  rw [hdist, ← hper]
  exact hnode

/-- On `[14.5, 23]` a nearest node in `{16, 19, 21}` controls `P` by the floor `3`. -/
theorem sine_barrier_large {s : ℝ} (hsI : s ∈ Set.Icc (14.5 : ℝ) 23) {m : ℕ}
    (hm : m = 16 ∨ m = 19 ∨ m = 21)
    (hnear : ∀ t, isMinorantZero t → |s - (m : ℝ)| ≤ |s - t|) (hs : s ≠ (m : ℝ)) :
    3 * (s - (m : ℝ)) ^ 2 < minorantP s := by
  have hthreeQ16 : (3 : ℝ) < minorantQN 16 := by
    calc (3 : ℝ) < 16 := by norm_num
      _ < minorantQN 16 := minorantQN_sixteen_gt_sixteen
  have hthreeQ19 : (3 : ℝ) < minorantQN 19 := by
    calc (3 : ℝ) < 16 := by norm_num
      _ < minorantQN 19 := minorantQN_nineteen_gt_sixteen
  have hthreeQ21 : (3 : ℝ) < minorantQN 21 := by
    calc (3 : ℝ) < 16 := by norm_num
      _ < minorantQN 21 := minorantQN_twentyone_gt_sixteen
  rcases hm with rfl | rfl | rfl
  · have _hI := hsI
    have hL := hnear (z 13) (zero_of_residue (n := 13) (by decide))
    have hR := hnear (z 19) (zero_of_residue (n := 19) (by decide))
    rcases le_total s (z 16) with hsle | hsge
    · have hs' : s < z 16 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 13 < z 16) hsle hL
      exact leftHalf_gt (a0 := 13) (a1 := 16) (by decide) (by decide) (by decide) (by decide)
        (by decide) three_pos hthreeQ16 (weaken_three (by norm_num) midRatio_13_16) hlow hs'
    · have hs' : z 16 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 16 < z 19) hsge hR
      exact rightHalf_gt (a0 := 16) (a1 := 19) (by decide) (by decide) (by decide) (by decide)
        (by decide) three_pos hthreeQ16 (weaken_three (by norm_num) midRatio_16_19) hs' hup
  · have _hI := hsI
    have hL := hnear (z 16) (zero_of_residue (n := 16) (by decide))
    have hR := hnear (z 21) (zero_of_residue (n := 21) (by decide))
    rcases le_total s (z 19) with hsle | hsge
    · have hs' : s < z 19 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 16 < z 19) hsle hL
      exact leftHalf_gt (a0 := 16) (a1 := 19) (by decide) (by decide) (by decide) (by decide)
        (by decide) three_pos hthreeQ19 (weaken_three (by norm_num) midRatio_16_19) hlow hs'
    · have hs' : z 19 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 19 < z 21) hsge hR
      exact rightHalf_gt (a0 := 19) (a1 := 21) (by decide) (by decide) (by decide) (by decide)
        (by decide) three_pos hthreeQ19 (weaken_three (by norm_num) midRatio_19_21) hs' hup
  · have _hI := hsI
    have hL := hnear (z 19) (zero_of_residue (n := 19) (by decide))
    have hR := hnear (z 25) (zero_of_residue (n := 25) (by decide))
    rcases le_total s (z 21) with hsle | hsge
    · have hs' : s < z 21 := lt_of_le_of_ne hsle hs
      have hlow := nearest_ge_mid (by norm_num : z 19 < z 21) hsle hL
      exact leftHalf_gt (a0 := 19) (a1 := 21) (by decide) (by decide) (by decide) (by decide)
        (by decide) three_pos hthreeQ21 (weaken_three (by norm_num) midRatio_19_21) hlow hs'
    · have hs' : z 21 < s := lt_of_le_of_ne hsge (Ne.symm hs)
      have hup := nearest_le_mid (by norm_num : z 21 < z 25) hsge hR
      exact rightHalf_gt (a0 := 21) (a1 := 25) (by decide) (by decide) (by decide) (by decide)
        (by decide) three_pos hthreeQ21 (weaken_three (by norm_num) midRatio_21_25) hs' hup

end Hyperu.Minorant
