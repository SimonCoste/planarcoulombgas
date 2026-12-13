module

public import Hyperu.Minorant.TrigEnc
public import Hyperu.Minorant.QIdentity
public import Hyperu.Minorant.FourierP

@[expose] public section

/-!
# The nodal constants `Q_n`.

`Q_n` is the second-order coefficient of `P` at a shell residue. It factors as a
square of `π` times a product of sines, and those sines are enclosed by the
Taylor-and-doubling map.
-/

open Finset

namespace Hyperu.Minorant

namespace Enclosure

lemma quarter_le {m k5 k239 : ℕ} (hhi : (quarterAngle m k5 k239).hi * 4 ≤ scale) :
    Real.pi * m / 576 ≤ 1 / 4 := by
  have hx := quarterAngle_holds m k5 k239
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hcast : ((quarterAngle m k5 k239).hi : ℝ) * 4 ≤ scale := by exact_mod_cast hhi
  have hbound : ((quarterAngle m k5 k239).hi : ℝ) / scale ≤ 1 / 4 := by
    rw [div_le_iff₀ hs]
    linarith
  exact hx.2.trans hbound

/-- Square of an enclosed sine of `π m / 36`. -/
def sinSqPi36 (m : ℕ) (hlo : 0 ≤ (quarterAngle m 4 2).lo)
    (hhi : (quarterAngle m 4 2).hi * 4 ≤ scale) (hm : 0 < m) : Enclosure :=
  let s := (sinCosPi36 m 4 2 4 hlo).sinEnc
  s.mul s

lemma sinSqPi36_holds {m : ℕ} (hlo : 0 ≤ (quarterAngle m 4 2).lo)
    (hhi : (quarterAngle m 4 2).hi * 4 ≤ scale) (hm : 0 < m) :
    (sinSqPi36 m hlo hhi hm).holds
      (Real.sin (Real.pi * m / 36) ^ 2) := by
  have hx4 := quarter_le hhi
  have hs := (sinCosPi36_holds (k := 4) hlo hx4 hm).1
  have hmul := mul_holds hs hs
  simpa [sinSqPi36, pow_two] using hmul

/-- Product of the squared sines along a list of positive numerators. -/
def sinSqProd : (ms : List ℕ) → (∀ m ∈ ms, 0 ≤ (quarterAngle m 4 2).lo) →
    (∀ m ∈ ms, (quarterAngle m 4 2).hi * 4 ≤ scale) → (∀ m ∈ ms, 0 < m) → Enclosure
  | [], _, _, _ => ofInt 1
  | m :: ms, hlo, hhi, hm =>
      (sinSqPi36 m (hlo m (List.mem_cons_self : m ∈ m :: ms))
        (hhi m (List.mem_cons_self : m ∈ m :: ms))
        (hm m (List.mem_cons_self : m ∈ m :: ms))).mul
        (sinSqProd ms (fun m' hm' => hlo m' (List.mem_cons_of_mem _ hm'))
          (fun m' hm' => hhi m' (List.mem_cons_of_mem _ hm'))
          (fun m' hm' => hm m' (List.mem_cons_of_mem _ hm')))

lemma sinSqProd_holds : ∀ (ms : List ℕ) (hlo : ∀ m ∈ ms, 0 ≤ (quarterAngle m 4 2).lo)
    (hhi : ∀ m ∈ ms, (quarterAngle m 4 2).hi * 4 ≤ scale) (hm : ∀ m ∈ ms, 0 < m),
    (sinSqProd ms hlo hhi hm).holds
      (List.map (fun m : ℕ => Real.sin (Real.pi * (m : ℝ) / 36) ^ 2) ms).prod
  | [], _, _, _ => by
      simp [sinSqProd]
      simpa using ofInt_holds (1 : ℤ)
  | m :: ms, hlo, hhi, hm => by
      simp only [sinSqProd, List.map_cons, List.prod_cons]
      exact mul_holds (sinSqPi36_holds (hlo m (List.mem_cons_self : m ∈ m :: ms))
          (hhi m (List.mem_cons_self : m ∈ m :: ms)) (hm m (List.mem_cons_self : m ∈ m :: ms)))
        (sinSqProd_holds ms (fun m' hm' => hlo m' (List.mem_cons_of_mem _ hm'))
          (fun m' hm' => hhi m' (List.mem_cons_of_mem _ hm'))
          (fun m' hm' => hm m' (List.mem_cons_of_mem _ hm')))

lemma q81_pos : (0 : ℤ) < 81 := by decide

/-- `π² · 2²⁶ / 81`. -/
def qConst : Enclosure :=
  ((piEnclosure 4 2).mul (piEnclosure 4 2)).mul (ofRat ((2 : ℤ) ^ 26) 81 q81_pos)

lemma qConst_holds : qConst.holds (Real.pi * Real.pi * (((2 : ℤ) ^ 26 : ℝ) / 81)) := by
  have hπ := piEnclosure_holds 4 2
  have hrat := ofRat_holds ((2 : ℤ) ^ 26) 81 q81_pos
  have hmul := mul_holds (mul_holds hπ hπ) hrat
  have hnum : (((2 : ℤ) ^ 26 : ℝ)) = 67108864 := by norm_num
  rw [hnum]
  simpa [qConst] using hmul

/-- Differences `|3 - a|` for `a ∈ I`, `a ≠ 3`. -/
def q3Diffs : List ℕ := [3, 2, 1, 4, 6, 9, 10, 13, 16, 18, 22, 24, 25, 28]

theorem q3Diffs_ready : ∀ m ∈ q3Diffs,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

/-- Enclosure of `Q_3`. -/
def q3Enc : Enclosure :=
  qConst.mul (sinSqProd q3Diffs (fun m hm => (q3Diffs_ready m hm).1)
    (fun m hm => (q3Diffs_ready m hm).2.1) (fun m hm => (q3Diffs_ready m hm).2.2))

/-- Enclosure of the sine product for an arbitrary difference list. -/
def nodeEnc (diffs : List ℕ)
    (hready : ∀ m ∈ diffs, 0 ≤ (quarterAngle m 4 2).lo ∧
      (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m) : Enclosure :=
  qConst.mul (sinSqProd diffs (fun m hm => (hready m hm).1)
    (fun m hm => (hready m hm).2.1) (fun m hm => (hready m hm).2.2))

end Enclosure

open Enclosure

/-- `Q_3` sine product, before identifying it with `minorantQN`. -/
theorem minorantQN_three_gt : (157 : ℝ) / 1000 <
    Real.pi * Real.pi * (((2 : ℤ) ^ 26 : ℝ) / 81) *
      (List.map (fun m : ℕ => Real.sin (Real.pi * (m : ℝ) / 36) ^ 2) q3Diffs).prod := by
  have hconst := qConst_holds
  have hprod := sinSqProd_holds q3Diffs (fun m hm => (q3Diffs_ready m hm).1)
    (fun m hm => (q3Diffs_ready m hm).2.1) (fun m hm => (q3Diffs_ready m hm).2.2)
  have henc := mul_holds hconst hprod
  have hcmp : (157 : ℤ) * scale < q3Enc.lo * 1000 := by decide +kernel
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hrat : (157 : ℝ) / 1000 < (q3Enc.lo : ℝ) / scale := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000) hs]
    exact_mod_cast hcmp
  have hlow : (q3Enc.lo : ℝ) / scale ≤
      Real.pi * Real.pi * (((2 : ℤ) ^ 26 : ℝ) / 81) *
        (List.map (fun m : ℕ => Real.sin (Real.pi * (m : ℝ) / 36) ^ 2) q3Diffs).prod := by
    rw [q3Enc]
    exact henc.1
  exact hrat.trans_le hlow

lemma nodup_map_prod (L : List ℕ) (hL : L.Nodup) (f : ℕ → ℝ) :
    (List.map f L).prod = ∏ a ∈ L.toFinset, f a := by
  induction L with
  | nil => simp
  | cons m ms ih =>
    rw [List.map_cons, List.prod_cons, List.toFinset_cons]
    have hm : m ∉ ms.toFinset := by
      simpa [List.mem_toFinset] using (List.nodup_cons.mp hL).1
    rw [Finset.prod_insert hm]
    exact congrArg (fun t => f m * t) (ih (List.nodup_cons.mp hL).2)

lemma map_sin_natAbs (n : ℕ) (L : List ℕ) :
    (List.map (fun m : ℕ => Real.sin (Real.pi * (m : ℝ) / 36) ^ 2)
        (List.map (fun a : ℕ => Int.natAbs ((n : ℤ) - (a : ℤ))) L)).prod =
      (List.map (fun a : ℕ =>
          Real.sin (Real.pi * (Int.natAbs ((n : ℤ) - (a : ℤ))) / 36) ^ 2) L).prod := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, ih]

lemma filtered_residue_prod (n : ℕ) :
    (List.map (fun a : ℕ => Real.sin (Real.pi * (Int.natAbs ((n : ℤ) - (a : ℤ))) / 36) ^ 2)
        (List.filter (fun a : ℕ => a ≠ n) residueList)).prod =
      ∏ a ∈ shellResidues.erase n,
        Real.sin (Real.pi * (Int.natAbs ((n : ℤ) - (a : ℤ))) / 36) ^ 2 := by
  have hnodup : (List.filter (fun a : ℕ => a ≠ n) residueList).Nodup :=
    List.Nodup.filter _ residueList_nodup
  rw [nodup_map_prod _ hnodup]
  have hset : (List.filter (fun a : ℕ => a ≠ n) residueList).toFinset = shellResidues.erase n := by
    ext a
    simp [List.mem_filter, Finset.mem_erase, residueList_toFinset, and_comm]
  rw [hset]

lemma q_const_match :
    Real.pi ^ 2 * ((2 : ℝ) ^ 26 / 81) =
      Real.pi * Real.pi * (((2 : ℤ) ^ 26 : ℝ) / 81) := by
  have hpow : ((2 : ℝ) ^ 26) = ((2 : ℤ) ^ 26 : ℝ) := by norm_num
  rw [hpow]
  ring

theorem minorantQN_in_range {n : ℕ} (diffs : List ℕ)
    (hready : ∀ m ∈ diffs, 0 ≤ (quarterAngle m 4 2).lo ∧
      (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m)
    (hlist : diffs = List.map (fun a : ℕ => Int.natAbs (((n : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ n) residueList))
    (hlo : (157 : ℤ) * scale < (nodeEnc diffs hready).lo * 1000)
    (hhi : (nodeEnc diffs hready).hi < 40 * scale) :
    (157 : ℝ) / 1000 < minorantQN n ∧ minorantQN n < 40 := by
  have hconst := qConst_holds
  have hprod := sinSqProd_holds diffs (fun m hm => (hready m hm).1)
    (fun m hm => (hready m hm).2.1) (fun m hm => (hready m hm).2.2)
  have henc := mul_holds hconst hprod
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hlow : (157 : ℝ) / 1000 < ((nodeEnc diffs hready).lo : ℝ) / scale := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000) hs]
    exact_mod_cast hlo
  have hval : ((nodeEnc diffs hready).lo : ℝ) / scale ≤
      Real.pi * Real.pi * (((2 : ℤ) ^ 26 : ℝ) / 81) *
        (List.map (fun m : ℕ => Real.sin (Real.pi * (m : ℝ) / 36) ^ 2) diffs).prod := by
    rw [nodeEnc]
    exact henc.1
  have hlistprod :
      (List.map (fun m : ℕ => Real.sin (Real.pi * (m : ℝ) / 36) ^ 2) diffs).prod =
        ∏ a ∈ shellResidues.erase n,
          Real.sin (Real.pi * (Int.natAbs (((n : ℕ) : ℤ) - (a : ℤ))) / 36) ^ 2 := by
    rw [hlist]
    exact (map_sin_natAbs n _).trans (filtered_residue_prod n)
  have hQ : minorantQN n =
      Real.pi * Real.pi * (((2 : ℤ) ^ 26 : ℝ) / 81) *
        (List.map (fun m : ℕ => Real.sin (Real.pi * (m : ℝ) / 36) ^ 2) diffs).prod := by
    unfold minorantQN
    rw [q_const_match, ← hlistprod]
  refine ⟨?_, ?_⟩
  · rw [hQ]
    exact hlow.trans_le hval
  · rw [hQ]
    exact lt_of_hi_lt henc hhi

theorem minorantQN_gt_of_lo {n : ℕ} {k : ℤ} (diffs : List ℕ)
    (hready : ∀ m ∈ diffs, 0 ≤ (quarterAngle m 4 2).lo ∧
      (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m)
    (hlist : diffs = List.map (fun a : ℕ => Int.natAbs (((n : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ n) residueList))
    (hlo : k * scale < (nodeEnc diffs hready).lo) :
    (k : ℝ) < minorantQN n := by
  have hconst := qConst_holds
  have hprod := sinSqProd_holds diffs (fun m hm => (hready m hm).1)
    (fun m hm => (hready m hm).2.1) (fun m hm => (hready m hm).2.2)
  have henc := mul_holds hconst hprod
  have hlistprod :
      (List.map (fun m : ℕ => Real.sin (Real.pi * (m : ℝ) / 36) ^ 2) diffs).prod =
        ∏ a ∈ shellResidues.erase n,
          Real.sin (Real.pi * (Int.natAbs (((n : ℕ) : ℤ) - (a : ℤ))) / 36) ^ 2 := by
    rw [hlist]
    exact (map_sin_natAbs n _).trans (filtered_residue_prod n)
  have hQ : minorantQN n =
      Real.pi * Real.pi * (((2 : ℤ) ^ 26 : ℝ) / 81) *
        (List.map (fun m : ℕ => Real.sin (Real.pi * (m : ℝ) / 36) ^ 2) diffs).prod := by
    unfold minorantQN
    rw [q_const_match, ← hlistprod]
  rw [hQ]
  exact lt_of_lo_lt henc hlo

/-- The certified product is `Q_3`. -/
theorem minorantQN_three_pos : (157 : ℝ) / 1000 < minorantQN 3 := by
  have hlist : q3Diffs =
      List.map (fun a : ℕ => Int.natAbs (((3 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 3) residueList) := by
    decide
  have hprod :
      (List.map (fun m : ℕ => Real.sin (Real.pi * (m : ℝ) / 36) ^ 2) q3Diffs).prod =
        ∏ a ∈ shellResidues.erase 3,
          Real.sin (Real.pi * (Int.natAbs (((3 : ℕ) : ℤ) - (a : ℤ))) / 36) ^ 2 := by
    rw [hlist]
    exact (map_sin_natAbs 3 _).trans (filtered_residue_prod 3)
  unfold minorantQN
  rw [← hprod, q_const_match]
  exact minorantQN_three_gt

theorem q3_cmp : (157 : ℤ) * scale < (nodeEnc q3Diffs q3Diffs_ready).lo * 1000 ∧
    (nodeEnc q3Diffs q3Diffs_ready).hi < 40 * scale := by
  decide +kernel

theorem minorantQN_three_range : (157 : ℝ) / 1000 < minorantQN 3 ∧ minorantQN 3 < 40 :=
  minorantQN_in_range q3Diffs q3Diffs_ready
    (by decide : q3Diffs = List.map (fun a : ℕ => Int.natAbs (((3 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 3) residueList))
    q3_cmp.1 q3_cmp.2

end Hyperu.Minorant
