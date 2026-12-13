module

public import Hyperu.Minorant.CertQ

@[expose] public section

/-!
# The nodal slopes `D_n`.

`D_n = (π / 18) ∑_{a ≠ n} cot(π (n - a) / 36)`. Each cotangent is the quotient of
the sine and cosine enclosures already used for `Q_n`.
-/

open Finset

namespace Hyperu.Minorant

open Enclosure

def cotPi36 (m : ℕ) (hlo : 0 ≤ (quarterAngle m 4 2).lo)
    (hpos : 0 < (sinCosPi36 m 4 2 4 hlo).sinEnc.lo) : Enclosure :=
  ((sinCosPi36 m 4 2 4 hlo).cosEnc).div
    ((sinCosPi36 m 4 2 4 hlo).sinEnc) (Or.inl hpos)

lemma cotPi36_holds {m : ℕ} (hlo : 0 ≤ (quarterAngle m 4 2).lo)
    (hhi : (quarterAngle m 4 2).hi * 4 ≤ scale) (hm : 0 < m)
    (hpos : 0 < (sinCosPi36 m 4 2 4 hlo).sinEnc.lo) :
    (cotPi36 m hlo hpos).holds
      (Real.cos (Real.pi * (m : ℝ) / 36) / Real.sin (Real.pi * (m : ℝ) / 36)) := by
  have hx4 := quarter_le hhi
  have hs := sinCosPi36_holds (k := 4) hlo hx4 hm
  simpa [cotPi36] using div_holds (Or.inl hpos) hs.2 hs.1

/-- Positive or negative unit, according to the boolean. -/
def signReal (neg : Bool) : ℝ := if neg then -1 else 1

def applySign (neg : Bool) (I : Enclosure) : Enclosure :=
  if neg then I.neg else I

lemma applySign_holds {neg : Bool} {I : Enclosure} {x : ℝ} (hx : I.holds x) :
    (applySign neg I).holds (signReal neg * x) := by
  cases neg
  · simpa [applySign, signReal] using hx
  · simpa [applySign, signReal] using neg_holds hx

def sumEnc : List Enclosure → Enclosure
  | [] => ofInt 0
  | I :: Is => I.add (sumEnc Is)

lemma eighteen_pos : (0 : ℤ) < 18 := by decide

def piOver18 : Enclosure :=
  (piEnclosure 4 2).div (ofInt 18)
    (Or.inl (by simpa [ofInt] using mul_pos eighteen_pos scale_pos))

lemma piOver18_holds : piOver18.holds (Real.pi / 18) := by
  simpa [piOver18] using
    div_holds (Or.inl (by simpa [ofInt] using mul_pos eighteen_pos scale_pos))
      (piEnclosure_holds 4 2) (ofInt_holds 18)

/-- `D_n`, as the cotangent sum coming from the logarithmic derivative of `P`. -/
noncomputable def minorantDN (n : ℕ) : ℝ :=
  (Real.pi / 18) * ∑ a ∈ shellResidues.erase n,
    Real.cos (Real.pi * ((n : ℝ) - a) / 36) /
      Real.sin (Real.pi * ((n : ℝ) - a) / 36)


theorem cotReady1 : 0 ≤ (quarterAngle 1 4 2).lo ∧ (quarterAngle 1 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos1 : 0 < (sinCosPi36 1 4 2 4 cotReady1.1).sinEnc.lo := by
  decide +kernel

theorem cotReady3 : 0 ≤ (quarterAngle 3 4 2).lo ∧ (quarterAngle 3 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos3 : 0 < (sinCosPi36 3 4 2 4 cotReady3.1).sinEnc.lo := by
  decide +kernel

theorem cotReady4 : 0 ≤ (quarterAngle 4 4 2).lo ∧ (quarterAngle 4 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos4 : 0 < (sinCosPi36 4 4 2 4 cotReady4.1).sinEnc.lo := by
  decide +kernel

theorem cotReady7 : 0 ≤ (quarterAngle 7 4 2).lo ∧ (quarterAngle 7 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos7 : 0 < (sinCosPi36 7 4 2 4 cotReady7.1).sinEnc.lo := by
  decide +kernel

theorem cotReady9 : 0 ≤ (quarterAngle 9 4 2).lo ∧ (quarterAngle 9 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos9 : 0 < (sinCosPi36 9 4 2 4 cotReady9.1).sinEnc.lo := by
  decide +kernel

theorem cotReady12 : 0 ≤ (quarterAngle 12 4 2).lo ∧ (quarterAngle 12 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos12 : 0 < (sinCosPi36 12 4 2 4 cotReady12.1).sinEnc.lo := by
  decide +kernel

theorem cotReady13 : 0 ≤ (quarterAngle 13 4 2).lo ∧ (quarterAngle 13 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos13 : 0 < (sinCosPi36 13 4 2 4 cotReady13.1).sinEnc.lo := by
  decide +kernel

theorem cotReady16 : 0 ≤ (quarterAngle 16 4 2).lo ∧ (quarterAngle 16 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos16 : 0 < (sinCosPi36 16 4 2 4 cotReady16.1).sinEnc.lo := by
  decide +kernel

theorem cotReady19 : 0 ≤ (quarterAngle 19 4 2).lo ∧ (quarterAngle 19 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos19 : 0 < (sinCosPi36 19 4 2 4 cotReady19.1).sinEnc.lo := by
  decide +kernel

theorem cotReady21 : 0 ≤ (quarterAngle 21 4 2).lo ∧ (quarterAngle 21 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos21 : 0 < (sinCosPi36 21 4 2 4 cotReady21.1).sinEnc.lo := by
  decide +kernel

theorem cotReady25 : 0 ≤ (quarterAngle 25 4 2).lo ∧ (quarterAngle 25 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos25 : 0 < (sinCosPi36 25 4 2 4 cotReady25.1).sinEnc.lo := by
  decide +kernel

theorem cotReady27 : 0 ≤ (quarterAngle 27 4 2).lo ∧ (quarterAngle 27 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos27 : 0 < (sinCosPi36 27 4 2 4 cotReady27.1).sinEnc.lo := by
  decide +kernel

theorem cotReady28 : 0 ≤ (quarterAngle 28 4 2).lo ∧ (quarterAngle 28 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos28 : 0 < (sinCosPi36 28 4 2 4 cotReady28.1).sinEnc.lo := by
  decide +kernel

theorem cotReady31 : 0 ≤ (quarterAngle 31 4 2).lo ∧ (quarterAngle 31 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos31 : 0 < (sinCosPi36 31 4 2 4 cotReady31.1).sinEnc.lo := by
  decide +kernel


def cot1 : Enclosure := cotPi36 1 cotReady1.1 cotPos1

lemma cot1_holds : cot1.holds
    (Real.cos (Real.pi * ((1 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((1 : ℕ) : ℝ) / 36)) := by
  simpa [cot1] using cotPi36_holds cotReady1.1 cotReady1.2 (by decide) cotPos1

def cot3 : Enclosure := cotPi36 3 cotReady3.1 cotPos3

lemma cot3_holds : cot3.holds
    (Real.cos (Real.pi * ((3 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((3 : ℕ) : ℝ) / 36)) := by
  simpa [cot3] using cotPi36_holds cotReady3.1 cotReady3.2 (by decide) cotPos3

def cot4 : Enclosure := cotPi36 4 cotReady4.1 cotPos4

lemma cot4_holds : cot4.holds
    (Real.cos (Real.pi * ((4 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((4 : ℕ) : ℝ) / 36)) := by
  simpa [cot4] using cotPi36_holds cotReady4.1 cotReady4.2 (by decide) cotPos4

def cot7 : Enclosure := cotPi36 7 cotReady7.1 cotPos7

lemma cot7_holds : cot7.holds
    (Real.cos (Real.pi * ((7 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((7 : ℕ) : ℝ) / 36)) := by
  simpa [cot7] using cotPi36_holds cotReady7.1 cotReady7.2 (by decide) cotPos7

def cot9 : Enclosure := cotPi36 9 cotReady9.1 cotPos9

lemma cot9_holds : cot9.holds
    (Real.cos (Real.pi * ((9 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((9 : ℕ) : ℝ) / 36)) := by
  simpa [cot9] using cotPi36_holds cotReady9.1 cotReady9.2 (by decide) cotPos9

def cot12 : Enclosure := cotPi36 12 cotReady12.1 cotPos12

lemma cot12_holds : cot12.holds
    (Real.cos (Real.pi * ((12 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((12 : ℕ) : ℝ) / 36)) := by
  simpa [cot12] using cotPi36_holds cotReady12.1 cotReady12.2 (by decide) cotPos12

def cot13 : Enclosure := cotPi36 13 cotReady13.1 cotPos13

lemma cot13_holds : cot13.holds
    (Real.cos (Real.pi * ((13 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((13 : ℕ) : ℝ) / 36)) := by
  simpa [cot13] using cotPi36_holds cotReady13.1 cotReady13.2 (by decide) cotPos13

def cot16 : Enclosure := cotPi36 16 cotReady16.1 cotPos16

lemma cot16_holds : cot16.holds
    (Real.cos (Real.pi * ((16 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((16 : ℕ) : ℝ) / 36)) := by
  simpa [cot16] using cotPi36_holds cotReady16.1 cotReady16.2 (by decide) cotPos16

def cot19 : Enclosure := cotPi36 19 cotReady19.1 cotPos19

lemma cot19_holds : cot19.holds
    (Real.cos (Real.pi * ((19 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((19 : ℕ) : ℝ) / 36)) := by
  simpa [cot19] using cotPi36_holds cotReady19.1 cotReady19.2 (by decide) cotPos19

def cot21 : Enclosure := cotPi36 21 cotReady21.1 cotPos21

lemma cot21_holds : cot21.holds
    (Real.cos (Real.pi * ((21 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((21 : ℕ) : ℝ) / 36)) := by
  simpa [cot21] using cotPi36_holds cotReady21.1 cotReady21.2 (by decide) cotPos21

def cot25 : Enclosure := cotPi36 25 cotReady25.1 cotPos25

lemma cot25_holds : cot25.holds
    (Real.cos (Real.pi * ((25 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((25 : ℕ) : ℝ) / 36)) := by
  simpa [cot25] using cotPi36_holds cotReady25.1 cotReady25.2 (by decide) cotPos25

def cot27 : Enclosure := cotPi36 27 cotReady27.1 cotPos27

lemma cot27_holds : cot27.holds
    (Real.cos (Real.pi * ((27 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((27 : ℕ) : ℝ) / 36)) := by
  simpa [cot27] using cotPi36_holds cotReady27.1 cotReady27.2 (by decide) cotPos27

def cot28 : Enclosure := cotPi36 28 cotReady28.1 cotPos28

lemma cot28_holds : cot28.holds
    (Real.cos (Real.pi * ((28 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((28 : ℕ) : ℝ) / 36)) := by
  simpa [cot28] using cotPi36_holds cotReady28.1 cotReady28.2 (by decide) cotPos28

def cot31 : Enclosure := cotPi36 31 cotReady31.1 cotPos31

lemma cot31_holds : cot31.holds
    (Real.cos (Real.pi * ((31 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((31 : ℕ) : ℝ) / 36)) := by
  simpa [cot31] using cotPi36_holds cotReady31.1 cotReady31.2 (by decide) cotPos31

def d0Sum : Enclosure := sumEnc (cot1.neg :: cot3.neg :: cot4.neg :: cot7.neg :: cot9.neg :: cot12.neg :: cot13.neg :: cot16.neg :: cot19.neg :: cot21.neg :: cot25.neg :: cot27.neg :: cot28.neg :: cot31.neg :: [])

def d0Angles : List ℕ := [1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]

noncomputable def nestedCot : List ℕ → ℝ
  | [] => 0
  | m :: ms =>
      -(Real.cos (Real.pi * (m : ℝ) / 36) / Real.sin (Real.pi * (m : ℝ) / 36)) +
        nestedCot ms

lemma d0Sum_holds : d0Sum.holds (nestedCot d0Angles) := by
  unfold d0Sum nestedCot d0Angles sumEnc
  refine add_holds (neg_holds cot1_holds) ?_
  refine add_holds (neg_holds cot3_holds) ?_
  refine add_holds (neg_holds cot4_holds) ?_
  refine add_holds (neg_holds cot7_holds) ?_
  refine add_holds (neg_holds cot9_holds) ?_
  refine add_holds (neg_holds cot12_holds) ?_
  refine add_holds (neg_holds cot13_holds) ?_
  refine add_holds (neg_holds cot16_holds) ?_
  refine add_holds (neg_holds cot19_holds) ?_
  refine add_holds (neg_holds cot21_holds) ?_
  refine add_holds (neg_holds cot25_holds) ?_
  refine add_holds (neg_holds cot27_holds) ?_
  refine add_holds (neg_holds cot28_holds) ?_
  refine add_holds (neg_holds cot31_holds) ?_
  simp only [sumEnc]
  convert ofInt_holds (0 : ℤ) using 1
  simp [nestedCot]

lemma nestedCot_zero (L : List ℕ) (hL : L.Nodup) (hpos : ∀ a ∈ L, 0 < a) :
    nestedCot L = ∑ a ∈ L.toFinset,
      Real.cos (Real.pi * (((0 : ℕ) : ℝ) - a) / 36) /
        Real.sin (Real.pi * (((0 : ℕ) : ℝ) - a) / 36) := by
  induction L with
  | nil => simp [nestedCot]
  | cons a as ih =>
    have ha : a ∉ as.toFinset := by
      simpa [List.mem_toFinset] using (List.nodup_cons.mp hL).1
    have hcot : -(Real.cos (Real.pi * (a : ℝ) / 36) / Real.sin (Real.pi * (a : ℝ) / 36)) =
        Real.cos (Real.pi * (((0 : ℕ) : ℝ) - a) / 36) /
          Real.sin (Real.pi * (((0 : ℕ) : ℝ) - a) / 36) := by
      have hneg : (((0 : ℕ) : ℝ) - a) = - (a : ℝ) := by ring
      have harg : Real.pi * (-(a : ℝ)) / 36 = -(Real.pi * (a : ℝ) / 36) := by ring
      rw [hneg, harg, Real.cos_neg, Real.sin_neg]
      ring
    rw [nestedCot, List.toFinset_cons, Finset.sum_insert ha, hcot]
    exact congrArg _ (ih (List.nodup_cons.mp hL).2 (fun b hb => hpos b (List.mem_cons_of_mem _ hb)))

lemma d0Angles_eq : d0Angles = List.filter (fun a : ℕ => a ≠ 0) residueList := by
  decide

lemma minorantDN_zero_eq : minorantDN 0 = (Real.pi / 18) * nestedCot d0Angles := by
  have hnodup : d0Angles.Nodup := by decide
  have hpos : ∀ a ∈ d0Angles, 0 < a := by decide
  rw [minorantDN, nestedCot_zero d0Angles hnodup hpos]
  have hset : d0Angles.toFinset = shellResidues.erase 0 := by
    rw [d0Angles_eq, List.toFinset_filter, residueList_toFinset]
    ext a
    simp [Finset.mem_erase, and_comm]
  rw [hset]

def d0Enc : Enclosure := piOver18.mul d0Sum

lemma d0Enc_holds : d0Enc.holds (minorantDN 0) := by
  have hmul := mul_holds piOver18_holds d0Sum_holds
  simpa [d0Enc, minorantDN_zero_eq] using hmul

theorem d0Enc_abs : d0Enc.abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_zero_lt : |minorantDN 0| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds d0Enc_holds) d0Enc_abs


theorem cotReady2 : 0 ≤ (quarterAngle 2 4 2).lo ∧ (quarterAngle 2 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos2 : 0 < (sinCosPi36 2 4 2 4 cotReady2.1).sinEnc.lo := by
  decide +kernel

def cot2 : Enclosure := cotPi36 2 cotReady2.1 cotPos2

lemma cot2_holds : cot2.holds
    (Real.cos (Real.pi * ((2 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((2 : ℕ) : ℝ) / 36)) := by
  simpa [cot2] using cotPi36_holds cotReady2.1 cotReady2.2 (by decide) cotPos2

theorem cotReady5 : 0 ≤ (quarterAngle 5 4 2).lo ∧ (quarterAngle 5 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos5 : 0 < (sinCosPi36 5 4 2 4 cotReady5.1).sinEnc.lo := by
  decide +kernel

def cot5 : Enclosure := cotPi36 5 cotReady5.1 cotPos5

lemma cot5_holds : cot5.holds
    (Real.cos (Real.pi * ((5 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((5 : ℕ) : ℝ) / 36)) := by
  simpa [cot5] using cotPi36_holds cotReady5.1 cotReady5.2 (by decide) cotPos5

theorem cotReady6 : 0 ≤ (quarterAngle 6 4 2).lo ∧ (quarterAngle 6 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos6 : 0 < (sinCosPi36 6 4 2 4 cotReady6.1).sinEnc.lo := by
  decide +kernel

def cot6 : Enclosure := cotPi36 6 cotReady6.1 cotPos6

lemma cot6_holds : cot6.holds
    (Real.cos (Real.pi * ((6 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((6 : ℕ) : ℝ) / 36)) := by
  simpa [cot6] using cotPi36_holds cotReady6.1 cotReady6.2 (by decide) cotPos6

theorem cotReady8 : 0 ≤ (quarterAngle 8 4 2).lo ∧ (quarterAngle 8 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos8 : 0 < (sinCosPi36 8 4 2 4 cotReady8.1).sinEnc.lo := by
  decide +kernel

def cot8 : Enclosure := cotPi36 8 cotReady8.1 cotPos8

lemma cot8_holds : cot8.holds
    (Real.cos (Real.pi * ((8 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((8 : ℕ) : ℝ) / 36)) := by
  simpa [cot8] using cotPi36_holds cotReady8.1 cotReady8.2 (by decide) cotPos8

theorem cotReady10 : 0 ≤ (quarterAngle 10 4 2).lo ∧ (quarterAngle 10 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos10 : 0 < (sinCosPi36 10 4 2 4 cotReady10.1).sinEnc.lo := by
  decide +kernel

def cot10 : Enclosure := cotPi36 10 cotReady10.1 cotPos10

lemma cot10_holds : cot10.holds
    (Real.cos (Real.pi * ((10 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((10 : ℕ) : ℝ) / 36)) := by
  simpa [cot10] using cotPi36_holds cotReady10.1 cotReady10.2 (by decide) cotPos10

theorem cotReady11 : 0 ≤ (quarterAngle 11 4 2).lo ∧ (quarterAngle 11 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos11 : 0 < (sinCosPi36 11 4 2 4 cotReady11.1).sinEnc.lo := by
  decide +kernel

def cot11 : Enclosure := cotPi36 11 cotReady11.1 cotPos11

lemma cot11_holds : cot11.holds
    (Real.cos (Real.pi * ((11 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((11 : ℕ) : ℝ) / 36)) := by
  simpa [cot11] using cotPi36_holds cotReady11.1 cotReady11.2 (by decide) cotPos11

theorem cotReady14 : 0 ≤ (quarterAngle 14 4 2).lo ∧ (quarterAngle 14 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos14 : 0 < (sinCosPi36 14 4 2 4 cotReady14.1).sinEnc.lo := by
  decide +kernel

def cot14 : Enclosure := cotPi36 14 cotReady14.1 cotPos14

lemma cot14_holds : cot14.holds
    (Real.cos (Real.pi * ((14 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((14 : ℕ) : ℝ) / 36)) := by
  simpa [cot14] using cotPi36_holds cotReady14.1 cotReady14.2 (by decide) cotPos14

theorem cotReady15 : 0 ≤ (quarterAngle 15 4 2).lo ∧ (quarterAngle 15 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos15 : 0 < (sinCosPi36 15 4 2 4 cotReady15.1).sinEnc.lo := by
  decide +kernel

def cot15 : Enclosure := cotPi36 15 cotReady15.1 cotPos15

lemma cot15_holds : cot15.holds
    (Real.cos (Real.pi * ((15 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((15 : ℕ) : ℝ) / 36)) := by
  simpa [cot15] using cotPi36_holds cotReady15.1 cotReady15.2 (by decide) cotPos15

theorem cotReady17 : 0 ≤ (quarterAngle 17 4 2).lo ∧ (quarterAngle 17 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos17 : 0 < (sinCosPi36 17 4 2 4 cotReady17.1).sinEnc.lo := by
  decide +kernel

def cot17 : Enclosure := cotPi36 17 cotReady17.1 cotPos17

lemma cot17_holds : cot17.holds
    (Real.cos (Real.pi * ((17 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((17 : ℕ) : ℝ) / 36)) := by
  simpa [cot17] using cotPi36_holds cotReady17.1 cotReady17.2 (by decide) cotPos17

theorem cotReady18 : 0 ≤ (quarterAngle 18 4 2).lo ∧ (quarterAngle 18 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos18 : 0 < (sinCosPi36 18 4 2 4 cotReady18.1).sinEnc.lo := by
  decide +kernel

def cot18 : Enclosure := cotPi36 18 cotReady18.1 cotPos18

lemma cot18_holds : cot18.holds
    (Real.cos (Real.pi * ((18 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((18 : ℕ) : ℝ) / 36)) := by
  simpa [cot18] using cotPi36_holds cotReady18.1 cotReady18.2 (by decide) cotPos18

theorem cotReady20 : 0 ≤ (quarterAngle 20 4 2).lo ∧ (quarterAngle 20 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos20 : 0 < (sinCosPi36 20 4 2 4 cotReady20.1).sinEnc.lo := by
  decide +kernel

def cot20 : Enclosure := cotPi36 20 cotReady20.1 cotPos20

lemma cot20_holds : cot20.holds
    (Real.cos (Real.pi * ((20 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((20 : ℕ) : ℝ) / 36)) := by
  simpa [cot20] using cotPi36_holds cotReady20.1 cotReady20.2 (by decide) cotPos20

theorem cotReady22 : 0 ≤ (quarterAngle 22 4 2).lo ∧ (quarterAngle 22 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos22 : 0 < (sinCosPi36 22 4 2 4 cotReady22.1).sinEnc.lo := by
  decide +kernel

def cot22 : Enclosure := cotPi36 22 cotReady22.1 cotPos22

lemma cot22_holds : cot22.holds
    (Real.cos (Real.pi * ((22 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((22 : ℕ) : ℝ) / 36)) := by
  simpa [cot22] using cotPi36_holds cotReady22.1 cotReady22.2 (by decide) cotPos22

theorem cotReady23 : 0 ≤ (quarterAngle 23 4 2).lo ∧ (quarterAngle 23 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos23 : 0 < (sinCosPi36 23 4 2 4 cotReady23.1).sinEnc.lo := by
  decide +kernel

def cot23 : Enclosure := cotPi36 23 cotReady23.1 cotPos23

lemma cot23_holds : cot23.holds
    (Real.cos (Real.pi * ((23 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((23 : ℕ) : ℝ) / 36)) := by
  simpa [cot23] using cotPi36_holds cotReady23.1 cotReady23.2 (by decide) cotPos23

theorem cotReady24 : 0 ≤ (quarterAngle 24 4 2).lo ∧ (quarterAngle 24 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos24 : 0 < (sinCosPi36 24 4 2 4 cotReady24.1).sinEnc.lo := by
  decide +kernel

def cot24 : Enclosure := cotPi36 24 cotReady24.1 cotPos24

lemma cot24_holds : cot24.holds
    (Real.cos (Real.pi * ((24 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((24 : ℕ) : ℝ) / 36)) := by
  simpa [cot24] using cotPi36_holds cotReady24.1 cotReady24.2 (by decide) cotPos24

theorem cotReady26 : 0 ≤ (quarterAngle 26 4 2).lo ∧ (quarterAngle 26 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos26 : 0 < (sinCosPi36 26 4 2 4 cotReady26.1).sinEnc.lo := by
  decide +kernel

def cot26 : Enclosure := cotPi36 26 cotReady26.1 cotPos26

lemma cot26_holds : cot26.holds
    (Real.cos (Real.pi * ((26 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((26 : ℕ) : ℝ) / 36)) := by
  simpa [cot26] using cotPi36_holds cotReady26.1 cotReady26.2 (by decide) cotPos26

theorem cotReady30 : 0 ≤ (quarterAngle 30 4 2).lo ∧ (quarterAngle 30 4 2).hi * 4 ≤ scale := by
  decide +kernel

theorem cotPos30 : 0 < (sinCosPi36 30 4 2 4 cotReady30.1).sinEnc.lo := by
  decide +kernel

def cot30 : Enclosure := cotPi36 30 cotReady30.1 cotPos30

lemma cot30_holds : cot30.holds
    (Real.cos (Real.pi * ((30 : ℕ) : ℝ) / 36) / Real.sin (Real.pi * ((30 : ℕ) : ℝ) / 36)) := by
  simpa [cot30] using cotPi36_holds cotReady30.1 cotReady30.2 (by decide) cotPos30

def angleList : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31]

/-- Cotangent of `π m / 36` for every gap that occurs between residues. -/
def cotEnc : ℕ → Enclosure
  | 1 => cot1
  | 2 => cot2
  | 3 => cot3
  | 4 => cot4
  | 5 => cot5
  | 6 => cot6
  | 7 => cot7
  | 8 => cot8
  | 9 => cot9
  | 10 => cot10
  | 11 => cot11
  | 12 => cot12
  | 13 => cot13
  | 14 => cot14
  | 15 => cot15
  | 16 => cot16
  | 17 => cot17
  | 18 => cot18
  | 19 => cot19
  | 20 => cot20
  | 21 => cot21
  | 22 => cot22
  | 23 => cot23
  | 24 => cot24
  | 25 => cot25
  | 26 => cot26
  | 27 => cot27
  | 28 => cot28
  | 30 => cot30
  | 31 => cot31
  | _ => ofInt 0

noncomputable def cotReal (m : ℕ) : ℝ :=
  Real.cos (Real.pi * (m : ℝ) / 36) / Real.sin (Real.pi * (m : ℝ) / 36)

lemma cotEnc_holds {m : ℕ} (hm : m ∈ angleList) : (cotEnc m).holds (cotReal m) := by
  fin_cases hm
  · simpa [cotEnc, cotReal] using cot1_holds
  · simpa [cotEnc, cotReal] using cot2_holds
  · simpa [cotEnc, cotReal] using cot3_holds
  · simpa [cotEnc, cotReal] using cot4_holds
  · simpa [cotEnc, cotReal] using cot5_holds
  · simpa [cotEnc, cotReal] using cot6_holds
  · simpa [cotEnc, cotReal] using cot7_holds
  · simpa [cotEnc, cotReal] using cot8_holds
  · simpa [cotEnc, cotReal] using cot9_holds
  · simpa [cotEnc, cotReal] using cot10_holds
  · simpa [cotEnc, cotReal] using cot11_holds
  · simpa [cotEnc, cotReal] using cot12_holds
  · simpa [cotEnc, cotReal] using cot13_holds
  · simpa [cotEnc, cotReal] using cot14_holds
  · simpa [cotEnc, cotReal] using cot15_holds
  · simpa [cotEnc, cotReal] using cot16_holds
  · simpa [cotEnc, cotReal] using cot17_holds
  · simpa [cotEnc, cotReal] using cot18_holds
  · simpa [cotEnc, cotReal] using cot19_holds
  · simpa [cotEnc, cotReal] using cot20_holds
  · simpa [cotEnc, cotReal] using cot21_holds
  · simpa [cotEnc, cotReal] using cot22_holds
  · simpa [cotEnc, cotReal] using cot23_holds
  · simpa [cotEnc, cotReal] using cot24_holds
  · simpa [cotEnc, cotReal] using cot25_holds
  · simpa [cotEnc, cotReal] using cot26_holds
  · simpa [cotEnc, cotReal] using cot27_holds
  · simpa [cotEnc, cotReal] using cot28_holds
  · simpa [cotEnc, cotReal] using cot30_holds
  · simpa [cotEnc, cotReal] using cot31_holds

def pairOf (n a : ℕ) : ℕ × Bool :=
  (Int.natAbs (((n : ℕ) : ℤ) - (a : ℤ)), decide (n < a))

def dPairs (n : ℕ) : List (ℕ × Bool) :=
  (residueList.filter (fun a => a ≠ n)).map (pairOf n)

theorem angles_cover : ∀ n ∈ residueList, ∀ p ∈ dPairs n, p.1 ∈ angleList := by
  decide

lemma cot_of_diff (n a : ℕ) :
    Real.cos (Real.pi * ((n : ℝ) - a) / 36) / Real.sin (Real.pi * ((n : ℝ) - a) / 36) =
      signReal (decide (n < a)) * cotReal (Int.natAbs (((n : ℕ) : ℤ) - (a : ℤ))) := by
  set z : ℤ := ((n : ℕ) : ℤ) - (a : ℤ)
  have hz : ((n : ℝ) - a) = (z : ℝ) := by
    simp only [z]
    norm_cast
  have hangle : Real.pi * ((n : ℝ) - a) / 36 = Real.pi * (z : ℝ) / 36 := by
    rw [hz]
  rw [hangle]
  have hnat : (z.natAbs : ℝ) = |(z : ℝ)| := by
    cases z with
    | ofNat k =>
      simp only [Int.natAbs, Int.ofNat_eq_natCast]
      exact (abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)).symm
    | negSucc k =>
      simp only [Int.natAbs, Int.cast_negSucc, abs_neg, Nat.cast_succ]
      exact (abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)).symm
  cases hsign : decide (n < a) with
  | true =>
    have hna : n < a := of_decide_eq_true hsign
    have hzlt : z < 0 := by simpa [z, Int.ofNat_lt] using hna
    have hzlt' : (z : ℝ) < 0 := by exact_mod_cast hzlt
    simp only [signReal, ite_true]
    have habs : (z.natAbs : ℝ) = -(z : ℝ) := by
      rw [hnat]
      exact abs_of_neg hzlt'
    have harg : Real.pi * (z.natAbs : ℝ) / 36 = -(Real.pi * (z : ℝ) / 36) := by
      rw [habs]
      ring
    unfold cotReal
    rw [harg, Real.cos_neg, Real.sin_neg]
    ring
  | false =>
    have hna : ¬ n < a := of_decide_eq_false hsign
    have hzge : 0 ≤ z := by
      have hle : (a : ℤ) ≤ n := by simpa [Int.ofNat_le] using Nat.le_of_not_lt hna
      exact sub_nonneg.mpr hle
    have hzge' : (0 : ℝ) ≤ z := by exact_mod_cast hzge
    simp only [signReal, Bool.false_eq_true, ite_false]
    have habs : (z.natAbs : ℝ) = (z : ℝ) := by
      rw [hnat]
      exact abs_of_nonneg hzge'
    unfold cotReal
    rw [habs]
    ring

noncomputable def nestedSigned : List (ℕ × Bool) → ℝ
  | [] => 0
  | p :: ps => signReal p.2 * cotReal p.1 + nestedSigned ps

def signEnc (p : ℕ × Bool) : Enclosure := applySign p.2 (cotEnc p.1)

def signedSum (ps : List (ℕ × Bool)) : Enclosure := sumEnc (ps.map signEnc)

lemma signedSum_holds (ps : List (ℕ × Bool))
    (h : ∀ p ∈ ps, (cotEnc p.1).holds (cotReal p.1)) :
    (signedSum ps).holds (nestedSigned ps) := by
  induction ps with
  | nil =>
    simp [signedSum, nestedSigned, sumEnc]
    convert ofInt_holds (0 : ℤ) using 1
    simp
  | cons p ps ih =>
    have hp : (cotEnc p.1).holds (cotReal p.1) := h p (by simp)
    simp only [signedSum, nestedSigned, signEnc, List.map_cons, sumEnc]
    refine add_holds (applySign_holds hp) ?_
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

lemma nestedSigned_map (n : ℕ) (L : List ℕ) (hL : L.Nodup) :
    nestedSigned (L.map (pairOf n)) = ∑ a ∈ L.toFinset,
      Real.cos (Real.pi * ((n : ℝ) - a) / 36) /
        Real.sin (Real.pi * ((n : ℝ) - a) / 36) := by
  induction L with
  | nil => simp [nestedSigned]
  | cons a as ih =>
    have ha : a ∉ as.toFinset := by
      simpa [List.mem_toFinset] using (List.nodup_cons.mp hL).1
    rw [List.map_cons, nestedSigned, List.toFinset_cons, Finset.sum_insert ha, pairOf]
    rw [← cot_of_diff n a]
    exact congrArg (fun t =>
      Real.cos (Real.pi * ((n : ℝ) - a) / 36) / Real.sin (Real.pi * ((n : ℝ) - a) / 36) + t)
      (ih (List.nodup_cons.mp hL).2)

lemma minorantDN_eq_signed {n : ℕ} (hn : n ∈ shellResidues) :
    minorantDN n = (Real.pi / 18) * nestedSigned (dPairs n) := by
  have hL : (residueList.filter (fun a => a ≠ n)).Nodup := residueList_nodup.filter _
  rw [minorantDN, dPairs, nestedSigned_map n _ hL]
  have hset : (residueList.filter (fun a => a ≠ n)).toFinset = shellResidues.erase n := by
    rw [List.toFinset_filter, residueList_toFinset]
    ext a
    simp [Finset.mem_erase, and_comm]
  rw [hset]

def dNode (n : ℕ) : Enclosure := piOver18.mul (signedSum (dPairs n))

lemma dNode_holds {n : ℕ} (hn : n ∈ shellResidues) : (dNode n).holds (minorantDN n) := by
  have hmem : n ∈ residueList := by
    rwa [← List.mem_toFinset, residueList_toFinset]
  have hsum := signedSum_holds (dPairs n)
    (fun p hp => cotEnc_holds (angles_cover n hmem p hp))
  have hmul := mul_holds piOver18_holds hsum
  simpa [dNode, minorantDN_eq_signed hn] using hmul

theorem dNode_abs_0 : (dNode 0).abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_lt_0 : |minorantDN 0| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds (dNode_holds (by decide : 0 ∈ shellResidues)))
    dNode_abs_0

theorem dNode_abs_1 : (dNode 1).abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_lt_1 : |minorantDN 1| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds (dNode_holds (by decide : 1 ∈ shellResidues)))
    dNode_abs_1

theorem dNode_abs_3 : (dNode 3).abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_lt_3 : |minorantDN 3| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds (dNode_holds (by decide : 3 ∈ shellResidues)))
    dNode_abs_3

theorem dNode_abs_4 : (dNode 4).abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_lt_4 : |minorantDN 4| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds (dNode_holds (by decide : 4 ∈ shellResidues)))
    dNode_abs_4

theorem dNode_abs_7 : (dNode 7).abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_lt_7 : |minorantDN 7| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds (dNode_holds (by decide : 7 ∈ shellResidues)))
    dNode_abs_7

theorem dNode_abs_9 : (dNode 9).abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_lt_9 : |minorantDN 9| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds (dNode_holds (by decide : 9 ∈ shellResidues)))
    dNode_abs_9

theorem dNode_abs_12 : (dNode 12).abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_lt_12 : |minorantDN 12| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds (dNode_holds (by decide : 12 ∈ shellResidues)))
    dNode_abs_12

theorem dNode_abs_13 : (dNode 13).abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_lt_13 : |minorantDN 13| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds (dNode_holds (by decide : 13 ∈ shellResidues)))
    dNode_abs_13

theorem dNode_abs_16 : (dNode 16).abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_lt_16 : |minorantDN 16| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds (dNode_holds (by decide : 16 ∈ shellResidues)))
    dNode_abs_16

theorem dNode_abs_19 : (dNode 19).abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_lt_19 : |minorantDN 19| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds (dNode_holds (by decide : 19 ∈ shellResidues)))
    dNode_abs_19

theorem dNode_abs_21 : (dNode 21).abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_lt_21 : |minorantDN 21| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds (dNode_holds (by decide : 21 ∈ shellResidues)))
    dNode_abs_21

theorem dNode_abs_25 : (dNode 25).abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_lt_25 : |minorantDN 25| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds (dNode_holds (by decide : 25 ∈ shellResidues)))
    dNode_abs_25

theorem dNode_abs_27 : (dNode 27).abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_lt_27 : |minorantDN 27| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds (dNode_holds (by decide : 27 ∈ shellResidues)))
    dNode_abs_27

theorem dNode_abs_28 : (dNode 28).abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_lt_28 : |minorantDN 28| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds (dNode_holds (by decide : 28 ∈ shellResidues)))
    dNode_abs_28

theorem dNode_abs_31 : (dNode 31).abs.hi * 100 < 283 * scale := by
  decide +kernel

theorem minorantDN_lt_31 : |minorantDN 31| < (283 : ℝ) / 100 := by
  exact lt_rat_of_hi (by decide) (abs_holds (dNode_holds (by decide : 31 ∈ shellResidues)))
    dNode_abs_31

end Hyperu.Minorant
