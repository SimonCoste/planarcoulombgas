module

public import Hyperu.Minorant.ResolventBound

@[expose] public section

/-! # Inverting every real matrix in the two certified interval boxes

The approximate inverse is just a point of the output box; no assertion
about the individual steps of interval Gauss–Jordan elimination is needed.
Only the enclosure of the residual product and the column norm matter. -/

open Hyperu.Minorant.Enclosure
namespace Hyperu.Minorant

private abbrev Box := List (List Enclosure)
private abbrev Mat := Matrix (Fin 20) (Fin 20) ℝ
private def Square (a : Box) : Prop :=
  a.length = 20 ∧ ∀ i : Fin 20, (a.getD i.val []).length = 20

private lemma product_square {a b : Box} (ha : Square a) (hb : Square b) : Square (matMul a b) := by
  have h₀ := hb.2 0
  constructor
  · simpa only [matMul, List.length_map] using ha.1
  · intro i
    unfold matMul
    rw [getD_map _ _ _ _ [] (by rw [ha.1]; exact i.isLt), List.length_map, List.length_range]
    exact h₀

private def sumCol (rows : Box) (j : ℕ) :=
  rows.foldl (fun acc row => acc.add (row.getD j (ofInt 0)).abs) (ofInt 0)

private lemma sumCol_hi (rows : Box) (j : ℕ) (b : Enclosure) :
    (rows.foldl (fun acc row => acc.add (row.getD j (ofInt 0)).abs) b).hi =
      b.hi + (rows.map (fun row => (row.getD j (ofInt 0)).abs.hi)).sum := by
  induction rows generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    change (b.hi + _) + _ = b.hi + (_ + _)
    ring

private lemma sumCol_le (rows : Box) (j : ℕ) (hj : j < rows.length) :
    (sumCol rows j).hi ≤ (columnNorm rows).hi := by
  let step (b : Enclosure) (i : ℕ) := if b.hi < (sumCol rows i).hi then sumCol rows i else b
  have maxEq (b : Enclosure) (i : ℕ) : (step b i).hi = max b.hi (sumCol rows i).hi := by
    dsimp [step]
    split_ifs with h
    · exact (max_eq_right h.le).symm
    · exact (max_eq_left (le_of_not_gt h)).symm
  have eqf (xs : List ℕ) (b : Enclosure) : (xs.foldl step b).hi =
      xs.foldl (fun k i => max k (sumCol rows i).hi) b.hi := by
    induction xs generalizing b with
    | nil => rfl
    | cons i xs ih => simp only [List.foldl_cons, ih, maxEq]
  change _ ≤ ((List.range rows.length).foldl step (ofInt 0)).hi
  rw [eqf]
  exact foldl_ge_one _ (fun b i => le_max_left ..) _ _ j (List.mem_range.mpr hj) _
    (fun b => le_max_right ..)

private lemma norm_box {a : Box} {A : Mat} (hlen : a.length = 20) (hA : entryIn a A) :
    colSumNorm A ≤ ((columnNorm a).hi : ℝ) / scale := by
  apply Finset.sup'_le
  intro j _
  let nums := a.map (fun row => (row.getD j.val (ofInt 0)).abs.hi)
  have eqn : nums = List.ofFn (fun i : Fin 20 => ((a.getD i.val []).getD j.val (ofInt 0)).abs.hi) := by
    apply List.ext_getElem
    · simp [nums, hlen]
    · intro i hi _
      have hia : i < a.length := by simpa [nums] using hi
      simp only [nums, List.getElem_map, List.getElem_ofFn, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hia, Option.getD_some]
  have hsum : (sumCol a j.val).hi = ∑ i : Fin 20, ((a.getD i.val []).getD j.val (ofInt 0)).abs.hi := by
    rw [sumCol, sumCol_hi]
    change 0 * scale + nums.sum = _
    rw [eqn, List.sum_ofFn, zero_mul, zero_add]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => holds_abs_le (hA i j)
  rw [← Finset.sum_div, ← Int.cast_sum, ← hsum] at h
  exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast sumCol_le a j.val (by rw [hlen]; exact j.isLt))
    (by exact_mod_cast scale_pos.le))

private lemma gap_box {p : Box} {P : Mat} (hp : Square p) (hP : entryIn p P) :
    colSumNorm (1-P) ≤ 20 * ((identityGap p : ℝ) / scale) := by
  apply colSumNorm_of_entries
  intro i j
  have hi : i.val < p.length := by rw [hp.1]; exact i.isLt
  have hr : (p[i.val]).length = 20 := by simpa [List.getD_eq_getElem?_getD, hi] using hp.2 i
  have hj : j.val < (p[i.val]).length := by rw [hr]; exact j.isLt
  have hg := identityGap_entry p i j hi hj
  have h : p[i.val][j.val].holds (P i j) := by
    simpa [List.getD_eq_getElem?_getD, hi, hj] using hP i j
  have hs : (0:ℝ) ≤ scale := by exact_mod_cast scale_pos.le
  by_cases e : i = j
  · subst j
    simp [gapAt] at hg
    simpa [Matrix.sub_apply, Matrix.one_apply, abs_sub_comm] using
      (holds_dist_one h).trans (div_le_div_of_nonneg_right (by exact_mod_cast hg) hs)
  · have hne : i.val ≠ j.val := fun H => e (Fin.ext H)
    simp [gapAt, hne] at hg
    simpa [Matrix.sub_apply, Matrix.one_apply, e] using
      (holds_abs_le h).trans (div_le_div_of_nonneg_right (by exact_mod_cast hg) hs)

private theorem inverse_of_boxes {a b : Box} {A : Mat} (ha : Square a) (hb : Square b)
    (hA : entryIn a A) {N : ℝ} (hN : 0 < N)
    (hg : 20 * ((identityGap (matMul a b) : ℝ) / scale) < 1)
    (hslack : ((columnNorm b).hi : ℝ) / scale <
      N * (1 - 20 * ((identityGap (matMul a b) : ℝ) / scale))) :
    ∃ B : Mat, A * B = 1 ∧ B * A = 1 ∧ colSumNorm B < N := by
  let B := picked b
  have hp := matMul_holds hA (picked_in b) ha.1 hb.1 ha.2 hb.2
  have hg' := gap_box (product_square ha hb) hp
  have ht := hg'.trans_lt hg
  let V := invOfInj (A*B) (inj_of_residual _ ht)
  have hinv : A * (B * V) = 1 := by rw [← mul_assoc]; exact mul_invOfInj ..
  refine ⟨B*V, hinv, mul_eq_one_comm.mp hinv, (colSumNorm_mul ..).trans_lt ?_⟩
  have hnorm := norm_box hb.1 (picked_in b)
  have hpos : 0 < 1 - colSumNorm (1-A*B) := sub_pos.mpr ht
  calc
    colSumNorm B * colSumNorm V ≤ colSumNorm B * (1-colSumNorm (1-A*B))⁻¹ :=
      mul_le_mul_of_nonneg_left (colSumNorm_invOfInj _ _ ht) (colSumNorm_nonneg _)
    _ < N := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hpos]
      exact (hnorm.trans_lt hslack).trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hg' 1) hN.le)

private lemma scaled_slack {n g M : ℤ} (hg : 20 * g < scale)
    (hn : n * 100 < M * (scale-20*g)) :
    20 * ((g:ℝ) / scale) < 1 ∧
      (n:ℝ)/scale < ((M:ℝ)/100) * (1-20*((g:ℝ)/scale)) := by
  have hs : (0:ℝ) < scale := by exact_mod_cast scale_pos
  have h₁ : 20 * (g:ℝ) < scale := by exact_mod_cast hg
  have h₂ : (n:ℝ)*100 < (M:ℝ)*((scale:ℝ)-20*g) := by exact_mod_cast hn
  constructor
  · rw [← mul_div_assoc, div_lt_one hs]
    exact h₁
  · field_simp [hs] at ⊢
    linarith only [h₂]

private lemma minus_slack {n g : ℤ} (hg : 20*g < scale) (hn : n*100 < 1616*(scale-20*g)) :
    20 * ((g:ℝ)/scale) < 1 ∧ (n:ℝ)/scale < (1616/100) * (1-20*((g:ℝ)/scale)) := by
  simpa only [Int.cast_ofNat] using scaled_slack hg hn

private lemma plus_slack {n g : ℤ} (hg : 20*g < scale) (hn : n*100 < 389*(scale-20*g)) :
    20 * ((g:ℝ)/scale) < 1 ∧ (n:ℝ)/scale < (389/100) * (1-20*((g:ℝ)/scale)) := by
  simpa only [Int.cast_ofNat] using scaled_slack hg hn

private def Rect (n m : ℕ) (rows : Box) : Prop :=
  rows.length = n ∧ ∀ r ∈ rows, r.length = m

private lemma rect_square {a : Box} (h : Rect 20 20 a) : Square a := by
  refine ⟨h.1, fun i => ?_⟩
  have hi : i.val < a.length := by rw [h.1]; exact i.isLt
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] using
    h.2 _ (List.getElem_mem hi)

private lemma buildRows_length {α : Type} (f : α → Enclosure × Enclosure) (xs : List α)
    (u v : List Enclosure) :
    let rows := xs.foldl (fun (rc,rd) x => (rc ++ [(f x).1], rd ++ [(f x).2])) (u,v)
    rows.1.length = u.length + xs.length ∧ rows.2.length = v.length + xs.length := by
  induction xs generalizing u v with
  | nil => simp
  | cons x xs ih =>
    simpa [List.foldl_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (u ++ [(f x).1]) (v ++ [(f x).2])

private lemma rect_append_pairs {α : Type} (f : α → List Enclosure × List Enclosure) (m : ℕ)
    (hf : ∀ i, (f i).1.length = m ∧ (f i).2.length = m) (xs : List α) (a : Box)
    (ha : Rect a.length m a) :
    Rect (a.length + 2 * xs.length) m (xs.foldl (fun b i => b ++ [(f i).1,(f i).2]) a) := by
  induction xs generalizing a with
  | nil => simpa using ha
  | cons x xs ih =>
    let b := a ++ [(f x).1,(f x).2]
    have hb : Rect b.length m b := by
      refine ⟨rfl, ?_⟩
      intro r hr
      simp [b] at hr
      rcases hr with h|rfl|rfl
      · exact ha.2 r h
      · exact (hf x).1
      · exact (hf x).2
    simpa [b, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih b hb

private lemma matrixR_rect (pi : Enclosure) (qds : List (ℕ × Enclosure × Enclosure))
    (cols : List (List CEnclosure)) : Rect 20 cols.length (matrixR pi qds cols) := by
  let f (n : ℕ) := applyColumn pi (lookupQD qds n).2 (divOr (ofInt 1) (lookupQD qds n).1) n
    hLarge hLarge
  let row (n : ℕ) := cols.foldl (fun (rc,rd) col => (rc ++ [((f n) col).1], rd ++ [((f n) col).2])) ([],[])
  have h (n : ℕ) : (row n).1.length = cols.length ∧ (row n).2.length = cols.length := by
    simpa [row] using buildRows_length (f n) cols [] []
  exact rect_append_pairs row cols.length h fNodes [] (by simp [Rect])

private lemma shift_rect {a : Box} {n m : ℕ} (h : Rect n m a) (s : ℤ) :
    Rect n m (shiftIdentity s a) := by
  constructor
  · simp [shiftIdentity, zipIdx, h.1]
  · intro r hr
    obtain ⟨⟨i,row⟩,hi,rfl⟩ := List.mem_map.mp hr
    simp [zipIdx, h.2 row (List.of_mem_zip hi).2]

private lemma allCols_length (pi : Enclosure) (cs : List CEnclosure) (kappa : Enclosure) :
    ((allColumns pi cs kappa).drop 2).length = 20 := by
  let f := nodeColumns pi cs kappa
  have h (xs : List ℕ) (a : List (List CEnclosure)) :
      (xs.foldl (fun b n => b ++ [(f n).1,(f n).2]) a).length = a.length + 2 * xs.length := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons, ih]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  rw [List.length_drop]
  change (lNodes.foldl (fun b n => b ++ [(f n).1,(f n).2]) []).length - 2 = 20
  rw [h]; decide

private theorem shifted_shapes : Square resolventPack.minusA ∧ Square resolventPack.plusA := by
  have h (pi : Enclosure) (cs : List CEnclosure) (kappa : Enclosure)
      (qds : List (ℕ × Enclosure × Enclosure)) (s : ℤ) :
      Square (shiftIdentity s (matrixR pi qds ((allColumns pi cs kappa).drop 2))) := by
    apply rect_square
    have h := matrixR_rect pi qds ((allColumns pi cs kappa).drop 2)
    rw [allCols_length] at h
    exact shift_rect h s
  unfold resolventPack
  exact ⟨h _ _ _ _ _, h _ _ _ _ _⟩

private lemma rect_step {n m k : ℕ} {a : Box} (h : Rect n m a) (hk : k < n) :
    Rect n m (gjStep k a) := by
  have hka : k < a.length := by rwa [h.1]
  have hkrow : (a.getD k []).length = m := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka, Option.getD_some] using
      h.2 _ (List.getElem_mem hka)
  constructor
  · simp [gjStep, zipIdx, h.1]
  · intro r hr
    obtain ⟨⟨i,row⟩,hi,rfl⟩ := List.mem_map.mp hr
    have hrow := h.2 row (List.of_mem_zip hi).2
    by_cases e : i = k <;> simp [e,scaleTail,clearRow,zipIdx,hrow]
    simpa [List.getD_eq_getElem?_getD] using hkrow

private lemma rect_eliminate {n m : ℕ} (k : ℕ) (hk : k ≤ n) (a : Box) (h : Rect n m a) :
    Rect n m (gjAll.go n k a) := by
  induction k generalizing a with
  | zero => exact h
  | succ k ih =>
    exact ih (by omega) _ (rect_step h (by omega : n-(k+1) < n))

private lemma inverse_square {a : Box} (ha : Square a) : Square (inverseBlock a) := by
  let aug := a.mapIdx (fun i r => r ++ (List.range 20).map (fun j => if i=j then ofInt 1 else ofInt 0))
  have hau : Rect 20 40 aug := by
    constructor
    · simpa only [aug,List.length_mapIdx] using ha.1
    · intro r hr
      obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp hr
      have hi' : i < 20 := by rwa [← ha.1]
      have hrow := ha.2 ⟨i,hi'⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hrow
      simp [hrow]
  have he := rect_eliminate 20 (le_refl 20) aug hau
  change Rect 20 40 (gjAll 20 aug) at he
  have heq : inverseBlock a = (gjAll 20 aug).map (fun row => row.drop 20) := by
    simp only [inverseBlock, ha.1, aug]
  rw [heq]
  constructor
  · simpa only [List.length_map] using he.1
  · intro i
    have hi : i.val < (gjAll 20 aug).length := by rw [he.1]; exact i.isLt
    rw [getD_map _ _ _ _ [] hi, List.length_drop]
    have hrow := he.2 _ (List.getElem_mem hi)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hrow]

private theorem inverse_shapes : Square resolventPack.minusB ∧ Square resolventPack.plusB :=
  ⟨inverse_square (a := resolventPack.minusA) shifted_shapes.1,
   inverse_square (a := resolventPack.plusA) shifted_shapes.2⟩

-- Leave the (large) interval tables opaque when comparing the projections of
-- `resolventNorms`; their numerical contents have already been checked.
attribute [local irreducible] columnNorm identityGap matMul resolventPack

private def packNumbers (p : ResolventPack) : ℤ × ℤ × ℤ × ℤ :=
  ((columnNorm p.minusB).hi, (columnNorm p.plusB).hi,
    identityGap (matMul p.minusA p.minusB), identityGap (matMul p.plusA p.plusB))

private lemma pack_inverses (p : ResolventPack) (q : ℤ × ℤ × ℤ × ℤ) (e : q = packNumbers p)
    (hs : Square p.minusA ∧ Square p.plusA) (hb : Square p.minusB ∧ Square p.plusB)
    (hg : q.2.2.1 * 20 < scale ∧ q.2.2.2 * 20 < scale)
    (hn : q.1 * 100 < 1616 * (scale-20*q.2.2.1) ∧ q.2.1 * 100 < 389 * (scale-20*q.2.2.2)) :
    (∀ A : Mat, entryIn p.minusA A → ∃ B, A*B = 1 ∧ B*A = 1 ∧ colSumNorm B < 1616/100) ∧
    (∀ A : Mat, entryIn p.plusA A → ∃ B, A*B = 1 ∧ B*A = 1 ∧ colSumNorm B < 389/100) := by
  subst q
  constructor
  · intro A hA
    have h := minus_slack (g := (packNumbers p).2.2.1) (by rw [mul_comm]; exact hg.1) hn.1
    exact inverse_of_boxes hs.1 hb.1 hA (by norm_num) h.1 h.2
  · intro A hA
    have h := plus_slack (g := (packNumbers p).2.2.2) (by rw [mul_comm]; exact hg.2) hn.2
    exact inverse_of_boxes hs.2 hb.2 hA (by norm_num) h.1 h.2

private theorem actual_inverses :
    (∀ A : Mat, entryIn resolventPack.minusA A → ∃ B, A*B = 1 ∧ B*A = 1 ∧ colSumNorm B < 1616/100) ∧
    (∀ A : Mat, entryIn resolventPack.plusA A → ∃ B, A*B = 1 ∧ B*A = 1 ∧ colSumNorm B < 389/100) :=
  pack_inverses resolventPack resolventNorms rfl shifted_shapes inverse_shapes
    resolvent_norms_lt.2.2 resolvent_slack

/-- Every real matrix in the enclosure of `I − R`, not merely a matrix
selected by the verifier, has a two-sided inverse of norm less than `16.16`. -/
theorem certified_minus_inverse {A : Matrix (Fin 20) (Fin 20) ℝ}
    (hA : entryIn resolventPack.minusA A) :
    ∃ B, A*B = 1 ∧ B*A = 1 ∧ colSumNorm B < 1616/100 := actual_inverses.1 A hA

/-- The opposite sign has the smaller norm ceiling `3.89`. -/
theorem certified_plus_inverse {A : Matrix (Fin 20) (Fin 20) ℝ}
    (hA : entryIn resolventPack.plusA A) :
    ∃ B, A*B = 1 ∧ B*A = 1 ∧ colSumNorm B < 389/100 := actual_inverses.2 A hA

end Hyperu.Minorant
