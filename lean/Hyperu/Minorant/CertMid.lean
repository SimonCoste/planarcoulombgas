module

public import Hyperu.Minorant.CertQ

@[expose] public section

/-!
# Midpoint values of `P(s) / (s - m)²`.

At the midpoint of a gap the distance to either endpoint is half the gap, so the
ratio is `4 P(s) / gap²`. Each sine is `sin(π k / 72)`, reached by four
double-angle steps from `π k / 1152`.
-/

open Finset

namespace Hyperu.Minorant

namespace Enclosure

/-- Enclosure of `π m / 1152`, the angle `π m / 72` after four halvings. -/
def anglePi72 (m k5 k239 : ℕ) : Enclosure :=
  ((piEnclosure k5 k239).mul (ofInt (m : ℤ))).div (ofInt 1152)
    (Or.inl (by simpa [ofInt] using mul_pos (by decide : (0 : ℤ) < 1152) scale_pos))

lemma anglePi72_holds (m k5 k239 : ℕ) :
    (anglePi72 m k5 k239).holds (Real.pi * m / 1152) := by
  have hπ := piEnclosure_holds k5 k239
  have hm := ofInt_holds (m : ℤ)
  have hden := ofInt_holds (1152 : ℤ)
  have hdiv := div_holds
    (Or.inl (by simpa [ofInt] using mul_pos (by decide : (0 : ℤ) < 1152) scale_pos))
    (mul_holds hπ hm) hden
  simpa [anglePi72, mul_comm, mul_div_assoc] using hdiv

lemma anglePi72_le {m : ℕ} (hhi : (anglePi72 m 4 2).hi * 4 ≤ scale) :
    Real.pi * m / 1152 ≤ 1 / 4 := by
  have hx := anglePi72_holds m 4 2
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hcast : ((anglePi72 m 4 2).hi : ℝ) * 4 ≤ scale := by exact_mod_cast hhi
  have hbound : ((anglePi72 m 4 2).hi : ℝ) / scale ≤ 1 / 4 := by
    rw [div_le_iff₀ hs]
    linarith
  exact hx.2.trans hbound

/-- Sine and cosine of `π m / 72`. -/
def sinCosPi72 (m k5 k239 k : ℕ) (hlo : 0 ≤ (anglePi72 m k5 k239).lo) : SinCos :=
  (SinCos.mk (sinTaylor (anglePi72 m k5 k239) hlo k)
    (cosTaylor (anglePi72 m k5 k239) hlo k)).iterate 4

theorem sinCosPi72_holds {m k5 k239 k : ℕ} (hlo : 0 ≤ (anglePi72 m k5 k239).lo)
    (hx4 : Real.pi * m / 1152 ≤ 1 / 4) (hm : 0 < m) :
    (sinCosPi72 m k5 k239 k hlo).sinEnc.holds (Real.sin (Real.pi * m / 72)) ∧
      (sinCosPi72 m k5 k239 k hlo).cosEnc.holds (Real.cos (Real.pi * m / 72)) := by
  have hy : 0 ≤ Real.pi * m / 1152 := by positivity
  have hsmall := sinTaylor_holds hlo (anglePi72_holds m k5 k239) hy hx4 k
  have hcos := cosTaylor_holds hlo (anglePi72_holds m k5 k239) hy hx4 k
  have hiter := SinCos.iterate_holds
    (p := ⟨sinTaylor (anglePi72 m k5 k239) hlo k, cosTaylor (anglePi72 m k5 k239) hlo k⟩)
    hsmall hcos 4
  have hangle : (2 : ℝ) ^ 4 * (Real.pi * m / 1152) = Real.pi * m / 72 := by ring
  simpa [sinCosPi72, hangle] using hiter

def sinSqPi72 (m : ℕ) (hlo : 0 ≤ (anglePi72 m 4 2).lo)
    (hhi : (anglePi72 m 4 2).hi * 4 ≤ scale) (hm : 0 < m) : Enclosure :=
  let s := (sinCosPi72 m 4 2 4 hlo).sinEnc
  s.mul s

lemma sinSqPi72_holds {m : ℕ} (hlo : 0 ≤ (anglePi72 m 4 2).lo)
    (hhi : (anglePi72 m 4 2).hi * 4 ≤ scale) (hm : 0 < m) :
    (sinSqPi72 m hlo hhi hm).holds (Real.sin (Real.pi * m / 72) ^ 2) := by
  have hx4 := anglePi72_le hhi
  have hs := (sinCosPi72_holds (k := 4) hlo hx4 hm).1
  simpa [sinSqPi72, pow_two] using mul_holds hs hs

def sinSqProd72 : (ms : List ℕ) → (∀ m ∈ ms, 0 ≤ (anglePi72 m 4 2).lo) →
    (∀ m ∈ ms, (anglePi72 m 4 2).hi * 4 ≤ scale) → (∀ m ∈ ms, 0 < m) → Enclosure
  | [], _, _, _ => ofInt 1
  | m :: ms, hlo, hhi, hm =>
      (sinSqPi72 m (hlo m (List.mem_cons_self : m ∈ m :: ms))
        (hhi m (List.mem_cons_self : m ∈ m :: ms))
        (hm m (List.mem_cons_self : m ∈ m :: ms))).mul
        (sinSqProd72 ms (fun m' hm' => hlo m' (List.mem_cons_of_mem _ hm'))
          (fun m' hm' => hhi m' (List.mem_cons_of_mem _ hm'))
          (fun m' hm' => hm m' (List.mem_cons_of_mem _ hm')))

lemma sinSqProd72_holds : ∀ (ms : List ℕ)
    (hlo : ∀ m ∈ ms, 0 ≤ (anglePi72 m 4 2).lo)
    (hhi : ∀ m ∈ ms, (anglePi72 m 4 2).hi * 4 ≤ scale)
    (hm : ∀ m ∈ ms, 0 < m),
    (sinSqProd72 ms hlo hhi hm).holds
      (List.map (fun m : ℕ => Real.sin (Real.pi * (m : ℝ) / 72) ^ 2) ms).prod
  | [], _, _, _ => by
      simp [sinSqProd72]
      simpa using ofInt_holds (1 : ℤ)
  | m :: ms, hlo, hhi, hm => by
      simp only [sinSqProd72, List.map_cons, List.prod_cons]
      exact mul_holds
        (sinSqPi72_holds (hlo m (List.mem_cons_self : m ∈ m :: ms))
          (hhi m (List.mem_cons_self : m ∈ m :: ms))
          (hm m (List.mem_cons_self : m ∈ m :: ms)))
        (sinSqProd72_holds ms (fun m' hm' => hlo m' (List.mem_cons_of_mem _ hm'))
          (fun m' hm' => hhi m' (List.mem_cons_of_mem _ hm'))
          (fun m' hm' => hm m' (List.mem_cons_of_mem _ hm')))

lemma gapSq_pos (gap : ℕ) (h : 0 < gap) : 0 < (ofInt ((gap : ℤ) ^ 2)).lo := by
  have hgap : (0 : ℤ) < gap := by exact_mod_cast h
  have hsq : (0 : ℤ) < (gap : ℤ) ^ 2 := pow_pos hgap 2
  simpa [ofInt] using mul_pos hsq scale_pos

/-- Enclosure of `4¹⁶ ∏ sin²(π k / 72) / gap²`. -/
def midEnc (ks : List ℕ)
    (hready : ∀ m ∈ ks, 0 ≤ (anglePi72 m 4 2).lo ∧
      (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m)
    (gap : ℕ) (hgap : 0 < gap) : Enclosure :=
  ((ofInt ((4 : ℤ) ^ 16)).mul
      (sinSqProd72 ks (fun m hm => (hready m hm).1)
        (fun m hm => (hready m hm).2.1) (fun m hm => (hready m hm).2.2))).div
    (ofInt ((gap : ℤ) ^ 2)) (Or.inl (gapSq_pos gap hgap))

lemma midEnc_holds (ks : List ℕ)
    (hready : ∀ m ∈ ks, 0 ≤ (anglePi72 m 4 2).lo ∧
      (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m)
    (gap : ℕ) (hgap : 0 < gap) :
    (midEnc ks hready gap hgap).holds
      (((4 : ℤ) ^ 16 : ℝ) *
        (List.map (fun m : ℕ => Real.sin (Real.pi * (m : ℝ) / 72) ^ 2) ks).prod /
        ((gap : ℤ) ^ 2 : ℝ)) := by
  have h4 := ofInt_holds ((4 : ℤ) ^ 16)
  have hprod := sinSqProd72_holds ks (fun m hm => (hready m hm).1)
    (fun m hm => (hready m hm).2.1) (fun m hm => (hready m hm).2.2)
  have hden := ofInt_holds ((gap : ℤ) ^ 2)
  have hnum : (4294967296 : ℝ) = ((4 : ℤ) ^ 16 : ℝ) := by norm_num
  simpa [midEnc, hnum] using
    div_holds (Or.inl (gapSq_pos gap hgap)) (mul_holds h4 hprod) hden

end Enclosure

open Enclosure

lemma sin_sq_mid (a0 a1 a : ℕ) :
    Real.sin (minorantKappa * ((((a0 : ℝ) + a1) / 2) - a)) ^ 2 =
      Real.sin (Real.pi * (Int.natAbs (((a0 : ℕ) : ℤ) + a1 - 2 * a) : ℝ) / 72) ^ 2 := by
  set z : ℤ := ((a0 : ℕ) : ℤ) + a1 - 2 * a
  have hz : ((((a0 : ℝ) + a1) / 2) - a) = (z : ℝ) / 2 := by
    simp only [z]
    push_cast
    ring
  have hκ : minorantKappa * ((((a0 : ℝ) + a1) / 2) - a) = Real.pi * (z : ℝ) / 72 := by
    rw [hz]
    unfold minorantKappa
    ring
  rw [hκ]
  have hnat : (z.natAbs : ℝ) = |(z : ℝ)| := by
    cases z with
    | ofNat k =>
      simp only [Int.natAbs, Int.ofNat_eq_natCast]
      exact (abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)).symm
    | negSucc k =>
      simp only [Int.natAbs, Int.cast_negSucc, abs_neg, Nat.cast_succ]
      exact (abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)).symm
  rw [hnat]
  rcases le_total (0 : ℝ) (z : ℝ) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    have : Real.pi * (-(z : ℝ)) / 72 = -(Real.pi * (z : ℝ) / 72) := by ring
    rw [this, Real.sin_neg]
    ring

lemma map_sin72 (a0 a1 : ℕ) (L : List ℕ) :
    (List.map (fun m : ℕ => Real.sin (Real.pi * (m : ℝ) / 72) ^ 2)
        (List.map (fun a : ℕ => Int.natAbs (((a0 : ℕ) : ℤ) + a1 - 2 * (a : ℤ))) L)).prod =
      (List.map (fun a : ℕ =>
          Real.sin (Real.pi * (Int.natAbs (((a0 : ℕ) : ℤ) + a1 - 2 * (a : ℤ)) : ℝ) / 72) ^ 2)
        L).prod := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, ih]

lemma minorantP_mid_prod (a0 a1 : ℕ) (ks : List ℕ)
    (hlist : ks = List.map (fun a : ℕ =>
        Int.natAbs (((a0 : ℕ) : ℤ) + a1 - 2 * (a : ℤ))) residueList) :
    minorantP ((((a0 : ℝ) + a1) / 2)) =
      (4 : ℝ) ^ 15 *
        (List.map (fun m : ℕ => Real.sin (Real.pi * (m : ℝ) / 72) ^ 2) ks).prod := by
  have hfactor : ∀ a ∈ shellResidues,
      (2 * Real.sin (minorantKappa * ((((a0 : ℝ) + a1) / 2) - a))) ^ 2 =
        4 * Real.sin (minorantKappa * ((((a0 : ℝ) + a1) / 2) - a)) ^ 2 := by
    intro a _
    ring
  unfold minorantP
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
    shellResidues_card]
  have hsin : ∀ a ∈ shellResidues,
      Real.sin (minorantKappa * ((((a0 : ℝ) + a1) / 2) - a)) ^ 2 =
        Real.sin (Real.pi * (Int.natAbs (((a0 : ℕ) : ℤ) + a1 - 2 * (a : ℤ)) : ℝ) / 72) ^ 2 :=
    fun a _ => sin_sq_mid a0 a1 a
  rw [Finset.prod_congr rfl hsin]
  have hf : (List.map (fun a : ℕ =>
      Real.sin (Real.pi * (Int.natAbs (((a0 : ℕ) : ℤ) + a1 - 2 * (a : ℤ)) : ℝ) / 72) ^ 2)
      residueList).prod =
    ∏ a ∈ shellResidues,
      Real.sin (Real.pi * (Int.natAbs (((a0 : ℕ) : ℤ) + a1 - 2 * (a : ℤ)) : ℝ) / 72) ^ 2 := by
    rw [← residueList_toFinset]
    exact nodup_map_prod residueList residueList_nodup _
  rw [← hf, ← map_sin72 a0 a1 residueList, ← hlist]

lemma ratio_match (a0 a1 gap : ℕ) (ks : List ℕ)
    (hlist : ks = List.map (fun a : ℕ =>
        Int.natAbs (((a0 : ℕ) : ℤ) + a1 - 2 * (a : ℤ))) residueList)
    (hgap : gap = a1 - a0) :
    (4 : ℝ) * minorantP ((((a0 : ℝ) + a1) / 2)) / (gap : ℝ) ^ 2 =
      ((4 : ℤ) ^ 16 : ℝ) *
        (List.map (fun m : ℕ => Real.sin (Real.pi * (m : ℝ) / 72) ^ 2) ks).prod /
        ((gap : ℤ) ^ 2 : ℝ) := by
  have hP := minorantP_mid_prod a0 a1 ks hlist
  have hpow : (4 : ℝ) * (4 : ℝ) ^ 15 = ((4 : ℤ) ^ 16 : ℝ) := by norm_num
  have hgs : (gap : ℝ) ^ 2 = ((gap : ℤ) ^ 2 : ℝ) := by norm_cast
  rw [hP, hgs, ← hpow]
  ring

theorem mid_gt {a0 a1 gap : ℕ} (ks : List ℕ)
    (hready : ∀ m ∈ ks, 0 ≤ (anglePi72 m 4 2).lo ∧
      (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m)
    (hlist : ks = List.map (fun a : ℕ =>
        Int.natAbs (((a0 : ℕ) : ℤ) + a1 - 2 * (a : ℤ))) residueList)
    (hgap : gap = a1 - a0) (hpos : 0 < gap) {p q : ℤ} (hq : 0 < q)
    (hcmp : p * scale < (midEnc ks hready gap hpos).lo * q) :
    (p : ℝ) / q <
      (4 : ℝ) * minorantP ((((a0 : ℝ) + a1) / 2)) / (gap : ℝ) ^ 2 := by
  rw [ratio_match a0 a1 gap ks hlist hgap]
  exact lt_rat_of_lo hq (midEnc_holds ks hready gap hpos) hcmp


def midKs_0_1 : List ℕ := [1, 1, 5, 7, 13, 17, 23, 25, 31, 37, 41, 49, 53, 55, 61]

theorem midReady_0_1 : ∀ m ∈ midKs_0_1,
    0 ≤ (anglePi72 m 4 2).lo ∧ (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem midPos_0_1 : 0 < 1 := by
  decide

theorem midCmp_0_1 : (165 : ℤ) * scale <
    (midEnc midKs_0_1 midReady_0_1 1 midPos_0_1).lo * 1000 := by
  decide +kernel

theorem midRatio_0_1 : ((165 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) <
    (4 : ℝ) * minorantP ((((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2) / (((1 : ℕ) : ℝ) ^ 2) :=
  mid_gt (a0 := 0) (a1 := 1) midKs_0_1 midReady_0_1
    (by decide : midKs_0_1 = List.map (fun a : ℕ =>
        Int.natAbs (((0 : ℕ) : ℤ) + 1 - 2 * (a : ℤ))) residueList)
    (by decide : 1 = 1 - 0) midPos_0_1 (by decide)
    midCmp_0_1

def midKs_1_3 : List ℕ := [4, 2, 2, 4, 10, 14, 20, 22, 28, 34, 38, 46, 50, 52, 58]

theorem midReady_1_3 : ∀ m ∈ midKs_1_3,
    0 ≤ (anglePi72 m 4 2).lo ∧ (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem midPos_1_3 : 0 < 2 := by
  decide

theorem midCmp_1_3 : (120 : ℤ) * scale <
    (midEnc midKs_1_3 midReady_1_3 2 midPos_1_3).lo * 1000 := by
  decide +kernel

theorem midRatio_1_3 : ((120 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) <
    (4 : ℝ) * minorantP ((((1 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) / (((2 : ℕ) : ℝ) ^ 2) :=
  mid_gt (a0 := 1) (a1 := 3) midKs_1_3 midReady_1_3
    (by decide : midKs_1_3 = List.map (fun a : ℕ =>
        Int.natAbs (((1 : ℕ) : ℤ) + 3 - 2 * (a : ℤ))) residueList)
    (by decide : 2 = 3 - 1) midPos_1_3 (by decide)
    midCmp_1_3

def midKs_3_4 : List ℕ := [7, 5, 1, 1, 7, 11, 17, 19, 25, 31, 35, 43, 47, 49, 55]

theorem midReady_3_4 : ∀ m ∈ midKs_3_4,
    0 ≤ (anglePi72 m 4 2).lo ∧ (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem midPos_3_4 : 0 < 1 := by
  decide

theorem midCmp_3_4 : (54 : ℤ) * scale <
    (midEnc midKs_3_4 midReady_3_4 1 midPos_3_4).lo * 1000 := by
  decide +kernel

theorem midRatio_3_4 : ((54 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) <
    (4 : ℝ) * minorantP ((((3 : ℕ) : ℝ) + ((4 : ℕ) : ℝ)) / 2) / (((1 : ℕ) : ℝ) ^ 2) :=
  mid_gt (a0 := 3) (a1 := 4) midKs_3_4 midReady_3_4
    (by decide : midKs_3_4 = List.map (fun a : ℕ =>
        Int.natAbs (((3 : ℕ) : ℤ) + 4 - 2 * (a : ℤ))) residueList)
    (by decide : 1 = 4 - 3) midPos_3_4 (by decide)
    midCmp_3_4

def midKs_4_7 : List ℕ := [11, 9, 5, 3, 3, 7, 13, 15, 21, 27, 31, 39, 43, 45, 51]

theorem midReady_4_7 : ∀ m ∈ midKs_4_7,
    0 ≤ (anglePi72 m 4 2).lo ∧ (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem midPos_4_7 : 0 < 3 := by
  decide

theorem midCmp_4_7 : (482 : ℤ) * scale <
    (midEnc midKs_4_7 midReady_4_7 3 midPos_4_7).lo * 1000 := by
  decide +kernel

theorem midRatio_4_7 : ((482 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) <
    (4 : ℝ) * minorantP ((((4 : ℕ) : ℝ) + ((7 : ℕ) : ℝ)) / 2) / (((3 : ℕ) : ℝ) ^ 2) :=
  mid_gt (a0 := 4) (a1 := 7) midKs_4_7 midReady_4_7
    (by decide : midKs_4_7 = List.map (fun a : ℕ =>
        Int.natAbs (((4 : ℕ) : ℤ) + 7 - 2 * (a : ℤ))) residueList)
    (by decide : 3 = 7 - 4) midPos_4_7 (by decide)
    midCmp_4_7

def midKs_7_9 : List ℕ := [16, 14, 10, 8, 2, 2, 8, 10, 16, 22, 26, 34, 38, 40, 46]

theorem midReady_7_9 : ∀ m ∈ midKs_7_9,
    0 ≤ (anglePi72 m 4 2).lo ∧ (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem midPos_7_9 : 0 < 2 := by
  decide

theorem midCmp_7_9 : (656 : ℤ) * scale <
    (midEnc midKs_7_9 midReady_7_9 2 midPos_7_9).lo * 1000 := by
  decide +kernel

theorem midRatio_7_9 : ((656 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) <
    (4 : ℝ) * minorantP ((((7 : ℕ) : ℝ) + ((9 : ℕ) : ℝ)) / 2) / (((2 : ℕ) : ℝ) ^ 2) :=
  mid_gt (a0 := 7) (a1 := 9) midKs_7_9 midReady_7_9
    (by decide : midKs_7_9 = List.map (fun a : ℕ =>
        Int.natAbs (((7 : ℕ) : ℤ) + 9 - 2 * (a : ℤ))) residueList)
    (by decide : 2 = 9 - 7) midPos_7_9 (by decide)
    midCmp_7_9

def midKs_9_12 : List ℕ := [21, 19, 15, 13, 7, 3, 3, 5, 11, 17, 21, 29, 33, 35, 41]

theorem midReady_9_12 : ∀ m ∈ midKs_9_12,
    0 ≤ (anglePi72 m 4 2).lo ∧ (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem midPos_9_12 : 0 < 3 := by
  decide

theorem midCmp_9_12 : (111 : ℤ) * scale <
    (midEnc midKs_9_12 midReady_9_12 3 midPos_9_12).lo * 100 := by
  decide +kernel

theorem midRatio_9_12 : ((111 : ℤ) : ℝ) / ((100 : ℤ) : ℝ) <
    (4 : ℝ) * minorantP ((((9 : ℕ) : ℝ) + ((12 : ℕ) : ℝ)) / 2) / (((3 : ℕ) : ℝ) ^ 2) :=
  mid_gt (a0 := 9) (a1 := 12) midKs_9_12 midReady_9_12
    (by decide : midKs_9_12 = List.map (fun a : ℕ =>
        Int.natAbs (((9 : ℕ) : ℤ) + 12 - 2 * (a : ℤ))) residueList)
    (by decide : 3 = 12 - 9) midPos_9_12 (by decide)
    midCmp_9_12

def midKs_12_13 : List ℕ := [25, 23, 19, 17, 11, 7, 1, 1, 7, 13, 17, 25, 29, 31, 37]

theorem midReady_12_13 : ∀ m ∈ midKs_12_13,
    0 ≤ (anglePi72 m 4 2).lo ∧ (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem midPos_12_13 : 0 < 1 := by
  decide

theorem midCmp_12_13 : (337 : ℤ) * scale <
    (midEnc midKs_12_13 midReady_12_13 1 midPos_12_13).lo * 1000 := by
  decide +kernel

theorem midRatio_12_13 : ((337 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) <
    (4 : ℝ) * minorantP ((((12 : ℕ) : ℝ) + ((13 : ℕ) : ℝ)) / 2) / (((1 : ℕ) : ℝ) ^ 2) :=
  mid_gt (a0 := 12) (a1 := 13) midKs_12_13 midReady_12_13
    (by decide : midKs_12_13 = List.map (fun a : ℕ =>
        Int.natAbs (((12 : ℕ) : ℤ) + 13 - 2 * (a : ℤ))) residueList)
    (by decide : 1 = 13 - 12) midPos_12_13 (by decide)
    midCmp_12_13

def midKs_13_16 : List ℕ := [29, 27, 23, 21, 15, 11, 5, 3, 3, 9, 13, 21, 25, 27, 33]

theorem midReady_13_16 : ∀ m ∈ midKs_13_16,
    0 ≤ (anglePi72 m 4 2).lo ∧ (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem midPos_13_16 : 0 < 3 := by
  decide

theorem midCmp_13_16 : (313 : ℤ) * scale <
    (midEnc midKs_13_16 midReady_13_16 3 midPos_13_16).lo * 100 := by
  decide +kernel

theorem midRatio_13_16 : ((313 : ℤ) : ℝ) / ((100 : ℤ) : ℝ) <
    (4 : ℝ) * minorantP ((((13 : ℕ) : ℝ) + ((16 : ℕ) : ℝ)) / 2) / (((3 : ℕ) : ℝ) ^ 2) :=
  mid_gt (a0 := 13) (a1 := 16) midKs_13_16 midReady_13_16
    (by decide : midKs_13_16 = List.map (fun a : ℕ =>
        Int.natAbs (((13 : ℕ) : ℤ) + 16 - 2 * (a : ℤ))) residueList)
    (by decide : 3 = 16 - 13) midPos_13_16 (by decide)
    midCmp_13_16

def midKs_16_19 : List ℕ := [35, 33, 29, 27, 21, 17, 11, 9, 3, 3, 7, 15, 19, 21, 27]

theorem midReady_16_19 : ∀ m ∈ midKs_16_19,
    0 ≤ (anglePi72 m 4 2).lo ∧ (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem midPos_16_19 : 0 < 3 := by
  decide

theorem midCmp_16_19 : (926 : ℤ) * scale <
    (midEnc midKs_16_19 midReady_16_19 3 midPos_16_19).lo * 100 := by
  decide +kernel

theorem midRatio_16_19 : ((926 : ℤ) : ℝ) / ((100 : ℤ) : ℝ) <
    (4 : ℝ) * minorantP ((((16 : ℕ) : ℝ) + ((19 : ℕ) : ℝ)) / 2) / (((3 : ℕ) : ℝ) ^ 2) :=
  mid_gt (a0 := 16) (a1 := 19) midKs_16_19 midReady_16_19
    (by decide : midKs_16_19 = List.map (fun a : ℕ =>
        Int.natAbs (((16 : ℕ) : ℤ) + 19 - 2 * (a : ℤ))) residueList)
    (by decide : 3 = 19 - 16) midPos_16_19 (by decide)
    midCmp_16_19

def midKs_19_21 : List ℕ := [40, 38, 34, 32, 26, 22, 16, 14, 8, 2, 2, 10, 14, 16, 22]

theorem midReady_19_21 : ∀ m ∈ midKs_19_21,
    0 ≤ (anglePi72 m 4 2).lo ∧ (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem midPos_19_21 : 0 < 2 := by
  decide

theorem midCmp_19_21 : (819 : ℤ) * scale <
    (midEnc midKs_19_21 midReady_19_21 2 midPos_19_21).lo * 100 := by
  decide +kernel

theorem midRatio_19_21 : ((819 : ℤ) : ℝ) / ((100 : ℤ) : ℝ) <
    (4 : ℝ) * minorantP ((((19 : ℕ) : ℝ) + ((21 : ℕ) : ℝ)) / 2) / (((2 : ℕ) : ℝ) ^ 2) :=
  mid_gt (a0 := 19) (a1 := 21) midKs_19_21 midReady_19_21
    (by decide : midKs_19_21 = List.map (fun a : ℕ =>
        Int.natAbs (((19 : ℕ) : ℤ) + 21 - 2 * (a : ℤ))) residueList)
    (by decide : 2 = 21 - 19) midPos_19_21 (by decide)
    midCmp_19_21

def midKs_21_25 : List ℕ := [46, 44, 40, 38, 32, 28, 22, 20, 14, 8, 4, 4, 8, 10, 16]

theorem midReady_21_25 : ∀ m ∈ midKs_21_25,
    0 ≤ (anglePi72 m 4 2).lo ∧ (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem midPos_21_25 : 0 < 4 := by
  decide

theorem midCmp_21_25 : (1908 : ℤ) * scale <
    (midEnc midKs_21_25 midReady_21_25 4 midPos_21_25).lo * 100 := by
  decide +kernel

theorem midRatio_21_25 : ((1908 : ℤ) : ℝ) / ((100 : ℤ) : ℝ) <
    (4 : ℝ) * minorantP ((((21 : ℕ) : ℝ) + ((25 : ℕ) : ℝ)) / 2) / (((4 : ℕ) : ℝ) ^ 2) :=
  mid_gt (a0 := 21) (a1 := 25) midKs_21_25 midReady_21_25
    (by decide : midKs_21_25 = List.map (fun a : ℕ =>
        Int.natAbs (((21 : ℕ) : ℤ) + 25 - 2 * (a : ℤ))) residueList)
    (by decide : 4 = 25 - 21) midPos_21_25 (by decide)
    midCmp_21_25

def midKs_25_27 : List ℕ := [52, 50, 46, 44, 38, 34, 28, 26, 20, 14, 10, 2, 2, 4, 10]

theorem midReady_25_27 : ∀ m ∈ midKs_25_27,
    0 ≤ (anglePi72 m 4 2).lo ∧ (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem midPos_25_27 : 0 < 2 := by
  decide

theorem midCmp_25_27 : (234 : ℤ) * scale <
    (midEnc midKs_25_27 midReady_25_27 2 midPos_25_27).lo * 100 := by
  decide +kernel

theorem midRatio_25_27 : ((234 : ℤ) : ℝ) / ((100 : ℤ) : ℝ) <
    (4 : ℝ) * minorantP ((((25 : ℕ) : ℝ) + ((27 : ℕ) : ℝ)) / 2) / (((2 : ℕ) : ℝ) ^ 2) :=
  mid_gt (a0 := 25) (a1 := 27) midKs_25_27 midReady_25_27
    (by decide : midKs_25_27 = List.map (fun a : ℕ =>
        Int.natAbs (((25 : ℕ) : ℤ) + 27 - 2 * (a : ℤ))) residueList)
    (by decide : 2 = 27 - 25) midPos_25_27 (by decide)
    midCmp_25_27

def midKs_27_28 : List ℕ := [55, 53, 49, 47, 41, 37, 31, 29, 23, 17, 13, 5, 1, 1, 7]

theorem midReady_27_28 : ∀ m ∈ midKs_27_28,
    0 ≤ (anglePi72 m 4 2).lo ∧ (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem midPos_27_28 : 0 < 1 := by
  decide

theorem midCmp_27_28 : (706 : ℤ) * scale <
    (midEnc midKs_27_28 midReady_27_28 1 midPos_27_28).lo * 1000 := by
  decide +kernel

theorem midRatio_27_28 : ((706 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) <
    (4 : ℝ) * minorantP ((((27 : ℕ) : ℝ) + ((28 : ℕ) : ℝ)) / 2) / (((1 : ℕ) : ℝ) ^ 2) :=
  mid_gt (a0 := 27) (a1 := 28) midKs_27_28 midReady_27_28
    (by decide : midKs_27_28 = List.map (fun a : ℕ =>
        Int.natAbs (((27 : ℕ) : ℤ) + 28 - 2 * (a : ℤ))) residueList)
    (by decide : 1 = 28 - 27) midPos_27_28 (by decide)
    midCmp_27_28

def midKs_28_31 : List ℕ := [59, 57, 53, 51, 45, 41, 35, 33, 27, 21, 17, 9, 5, 3, 3]

theorem midReady_28_31 : ∀ m ∈ midKs_28_31,
    0 ≤ (anglePi72 m 4 2).lo ∧ (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem midPos_28_31 : 0 < 3 := by
  decide

theorem midCmp_28_31 : (680 : ℤ) * scale <
    (midEnc midKs_28_31 midReady_28_31 3 midPos_28_31).lo * 100 := by
  decide +kernel

theorem midRatio_28_31 : ((680 : ℤ) : ℝ) / ((100 : ℤ) : ℝ) <
    (4 : ℝ) * minorantP ((((28 : ℕ) : ℝ) + ((31 : ℕ) : ℝ)) / 2) / (((3 : ℕ) : ℝ) ^ 2) :=
  mid_gt (a0 := 28) (a1 := 31) midKs_28_31 midReady_28_31
    (by decide : midKs_28_31 = List.map (fun a : ℕ =>
        Int.natAbs (((28 : ℕ) : ℤ) + 31 - 2 * (a : ℤ))) residueList)
    (by decide : 3 = 31 - 28) midPos_28_31 (by decide)
    midCmp_28_31

def midKs_31_36 : List ℕ := [67, 65, 61, 59, 53, 49, 43, 41, 35, 29, 25, 17, 13, 11, 5]

theorem midReady_31_36 : ∀ m ∈ midKs_31_36,
    0 ≤ (anglePi72 m 4 2).lo ∧ (anglePi72 m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem midPos_31_36 : 0 < 5 := by
  decide

theorem midCmp_31_36 : (141 : ℤ) * scale <
    (midEnc midKs_31_36 midReady_31_36 5 midPos_31_36).lo * 10 := by
  decide +kernel

theorem midRatio_31_36 : ((141 : ℤ) : ℝ) / ((10 : ℤ) : ℝ) <
    (4 : ℝ) * minorantP ((((31 : ℕ) : ℝ) + ((36 : ℕ) : ℝ)) / 2) / (((5 : ℕ) : ℝ) ^ 2) :=
  mid_gt (a0 := 31) (a1 := 36) midKs_31_36 midReady_31_36
    (by decide : midKs_31_36 = List.map (fun a : ℕ =>
        Int.natAbs (((31 : ℕ) : ℤ) + 36 - 2 * (a : ℤ))) residueList)
    (by decide : 5 = 36 - 31) midPos_31_36 (by decide)
    midCmp_31_36

end Hyperu.Minorant
