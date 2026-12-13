module

public import Hyperu.Minorant.CertR
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-!
# From the residual certificate to a real inverse bound.

Every real matrix whose entries lie in the enclosed `I - R` has an `ℓ¹` inverse of
column-sum norm strictly less than `16.16`. The same argument with the opposite sign
gives the bound `3.89`. The comparison itself is the integer certificate.
-/

open Function
open Hyperu.Minorant.Enclosure
open scoped Matrix

namespace Hyperu.Minorant

lemma dotAcc_holds {ys : ℕ → Enclosure} {vy : ℕ → ℝ} {acc : Enclosure} {va : ℝ}
    {xs : List Enclosure} {vx : ℕ → ℝ} (hacc : acc.holds va) (start : ℕ)
    (hx : ∀ k, k < xs.length → (xs.getD k (ofInt 0)).holds (vx (start + k)))
    (hy : ∀ k, k < xs.length → (ys (start + k)).holds (vy (start + k))) :
    (dotAcc ys acc start xs).holds (va + ∑ k ∈ Finset.range xs.length, vx (start + k) * vy (start + k)) := by
  induction xs generalizing acc va start with
  | nil =>
    simp only [dotAcc, List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero]
    exact hacc
  | cons x xs ih =>
    rw [dotAcc]
    have hx0 : x.holds (vx start) := by
      simpa [List.getD] using hx 0 (by simp)
    have hy0 : (ys start).holds (vy start) := hy 0 (by simp)
    have hadd := Enclosure.add_holds hacc (Enclosure.mul_holds hx0 hy0)
    have htail := ih hadd (start + 1)
      (fun k hk => by
        have h := hx (k + 1) (by simp [List.length_cons, hk])
        have hidx : start + (k + 1) = start + 1 + k := by omega
        simpa [List.getD, hidx] using h)
      (fun k hk => by
        have h := hy (k + 1) (by simp [List.length_cons, hk])
        have hidx : start + (k + 1) = start + 1 + k := by omega
        simpa [hidx] using h)
    have hsum :
        va + vx start * vy start +
          ∑ k ∈ Finset.range xs.length, vx (start + 1 + k) * vy (start + 1 + k) =
        va + ∑ k ∈ Finset.range (xs.length + 1), vx (start + k) * vy (start + k) := by
      rw [Finset.sum_range_succ']
      ring_nf
    have hlen : xs.length + 1 = (x :: xs).length := by simp
    rw [← hlen, ← hsum]
    exact htail

/-- A `20 × 20` real matrix sits in a list of enclosures. -/
def entryIn (rows : List (List Enclosure)) (A : Matrix (Fin 20) (Fin 20) ℝ) : Prop :=
  ∀ i j : Fin 20, ((rows.getD i.val []).getD j.val (ofInt 0)).holds (A i j)

/-- The lower corner of every enclosure. -/
noncomputable def picked (rows : List (List Enclosure)) : Matrix (Fin 20) (Fin 20) ℝ :=
  fun i j => ((rows.getD i.val []).getD j.val (ofInt 0)).lo / scale

lemma picked_in (rows : List (List Enclosure)) : entryIn rows (picked rows) := by
  intro i j
  refine ⟨?_, ?_⟩
  · simp [picked]
  · have hs : (0 : ℝ) ≤ scale := by exact_mod_cast scale_pos.le
    simpa [picked] using div_le_div_of_nonneg_right (by exact_mod_cast
      ((rows.getD i.val []).getD j.val (ofInt 0)).lo_le_hi) hs

def colSumNorm (A : Matrix (Fin 20) (Fin 20) ℝ) : ℝ :=
  (Finset.univ : Finset (Fin 20)).sup'
    ⟨0, by simp⟩ (fun j => ∑ i : Fin 20, |A i j|)

lemma colSumNorm_mulVec (A : Matrix (Fin 20) (Fin 20) ℝ) (x : Fin 20 → ℝ) :
    ∑ i : Fin 20, |(A *ᵥ x) i| ≤ colSumNorm A * ∑ j : Fin 20, |x j| := by
  have hrow : ∀ i, |(A *ᵥ x) i| ≤ ∑ j : Fin 20, |A i j| * |x j| := by
    intro i
    rw [Matrix.mulVec_apply_eq_sum]
    calc
      |∑ j, A i j * x j| ≤ ∑ j, |A i j * x j| :=
        Finset.abs_sum_le_sum_abs (s := Finset.univ) _
      _ = ∑ j, |A i j| * |x j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul]
  have hsum : ∑ i, |(A *ᵥ x) i| ≤ ∑ i, ∑ j, |A i j| * |x j| :=
    Finset.sum_le_sum fun i _ => hrow i
  have hinter : ∑ i, ∑ j, |A i j| * |x j| = ∑ j, (∑ i, |A i j|) * |x j| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  have hcol : ∀ j, ∑ i, |A i j| ≤ colSumNorm A := fun j => Finset.le_sup' (fun j => ∑ i, |A i j|)
    (Finset.mem_univ j)
  calc
    ∑ i, |(A *ᵥ x) i| ≤ ∑ i, ∑ j, |A i j| * |x j| := hsum
    _ = ∑ j, (∑ i, |A i j|) * |x j| := hinter
    _ ≤ ∑ j, colSumNorm A * |x j| := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hcol j) (abs_nonneg _)
    _ = colSumNorm A * ∑ j, |x j| := by rw [Finset.mul_sum]

lemma range_zero_cons (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map Nat.succ := by
  induction n with
  | zero => simp [List.range_succ, List.range_zero]
  | succ n ih =>
    conv_lhs => rw [List.range_succ]
    conv_lhs => rw [ih]
    rw [List.cons_append]
    congr 1
    conv_rhs => rw [List.range_succ]
    rw [List.map_append]
    simp

lemma zipIdx_cons {α : Type} (x : α) (xs : List α) :
    zipIdx (x :: xs) = (0, x) :: (zipIdx xs).map (fun p => (p.1 + 1, p.2)) := by
  unfold zipIdx
  rw [List.length_cons, range_zero_cons]
  simp [List.zip_cons_cons, List.zip_map_left]

lemma getD_map {α β : Type} (f : α → β) (xs : List α) (i : ℕ) (dβ : β) (dα : α)
    (hi : i < xs.length) : (xs.map f).getD i dβ = f (xs.getD i dα) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  simp [hi, List.getD_eq_getElem?_getD]

lemma matMul_holds {a b : List (List Enclosure)} {A B : Matrix (Fin 20) (Fin 20) ℝ}
    (ha : entryIn a A) (hb : entryIn b B) (ha20 : a.length = 20) (hb20 : b.length = 20)
    (hrowa : ∀ i : Fin 20, (a.getD i.val []).length = 20)
    (hrowb : ∀ i : Fin 20, (b.getD i.val []).length = 20) (i j : Fin 20) :
    (((matMul a b).getD i.val []).getD j.val (ofInt 0)).holds ((A * B) i j) := by
  have hcols : (b.getD 0 []).length = 20 := by simpa using hrowb 0
  have hi : i.val < a.length := by rw [ha20]; exact i.isLt
  have hrowEq : ((matMul a b).getD i.val []) =
      (List.range (b.getD 0 []).length).map fun t =>
        dotAcc (fun k => (b.getD k []).getD t (ofInt 0)) (ofInt 0) 0 (a.getD i.val []) := by
    unfold matMul
    exact getD_map _ a i.val [] [] hi
  simp only [hcols] at hrowEq
  have hj : j.val < (List.range 20).length := by simpa using j.isLt
  have hentry := getD_map
    (fun t => dotAcc (fun k => (b.getD k []).getD t (ofInt 0)) (ofInt 0) 0 (a.getD i.val []))
    (List.range 20) j.val (ofInt 0) 0 hj
  rw [hrowEq, hentry]
  have hidx : (List.range 20).getD j.val 0 = j.val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_range]
    simp
    exact j.isLt
  rw [hidx]
  let vx : ℕ → ℝ := fun k => if h : k < 20 then A i ⟨k, h⟩ else 0
  let vy : ℕ → ℝ := fun k => if h : k < 20 then B ⟨k, h⟩ j else 0
  have hzero : (ofInt 0).holds (0 : ℝ) := by simpa using Enclosure.ofInt_holds (0 : ℤ)
  have hdot := dotAcc_holds (xs := a.getD i.val []) (acc := ofInt 0) (va := (0 : ℝ))
    (ys := fun k => (b.getD k []).getD j.val (ofInt 0)) (vy := vy) (vx := vx) hzero 0
    (fun k hk => by
      have hk20 : k < 20 := by rwa [hrowa i] at hk
      simpa [vx, hk20] using ha i ⟨k, hk20⟩)
    (fun k hk => by
      have hk20 : k < 20 := by rwa [hrowa i] at hk
      simpa [vy, hk20] using hb ⟨k, hk20⟩ j)
  have hlen : (a.getD i.val []).length = 20 := hrowa i
  rw [hlen] at hdot
  have heq : (A * B) i j = 0 + ∑ k ∈ Finset.range 20, vx (0 + k) * vy (0 + k) := by
    rw [Matrix.mul_apply, zero_add]
    have hsum := Fin.sum_univ_eq_sum_range (fun k => vx (0 + k) * vy (0 + k)) 20
    simp only [vx, vy, Fin.is_lt, dite_true, Nat.zero_add] at hsum
    exact hsum
  rw [← heq] at hdot
  exact hdot

lemma colSumNorm_nonneg (A : Matrix (Fin 20) (Fin 20) ℝ) : 0 ≤ colSumNorm A := by
  refine le_trans ?_ (Finset.le_sup' (fun j => ∑ i, |A i j|) (Finset.mem_univ 0))
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma colSumNorm_mul (A B : Matrix (Fin 20) (Fin 20) ℝ) :
    colSumNorm (A * B) ≤ colSumNorm A * colSumNorm B := by
  refine Finset.sup'_le _ _ ?_
  intro j _
  have h := colSumNorm_mulVec A (fun k => B k j)
  have hcol : ∀ i, (A *ᵥ fun k => B k j) i = (A * B) i j := by
    intro i
    rw [Matrix.mulVec_apply_eq_sum, Matrix.mul_apply]
  simp only [hcol] at h
  exact le_trans h <| mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun t => ∑ i, |B i t|) (Finset.mem_univ j)) (colSumNorm_nonneg A)

lemma mulVec_sub (P : Matrix (Fin 20) (Fin 20) ℝ) (x : Fin 20 → ℝ) :
    P *ᵥ x = x - (1 - P) *ᵥ x := by
  ext i
  rw [Pi.sub_apply, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
  have h1 : ∑ j, (1 : Matrix (Fin 20) (Fin 20) ℝ) i j * x j = x i := by
    simp [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ]
  have hsub : ∀ j, ((1 : Matrix (Fin 20) (Fin 20) ℝ) - P) i j =
      (1 : Matrix (Fin 20) (Fin 20) ℝ) i j - P i j :=
    fun j => Matrix.sub_apply _ _ i j
  simp only [hsub]
  have hlin : ∀ j, ((1 : Matrix (Fin 20) (Fin 20) ℝ) i j - P i j) * x j =
      (1 : Matrix (Fin 20) (Fin 20) ℝ) i j * x j - P i j * x j := fun j => by ring
  simp only [hlin, Finset.sum_sub_distrib, h1]
  ring

def gapAt (i j : ℕ) (x : Enclosure) : ℤ :=
  if i = j then (x.sub (ofInt 1)).abs.hi else x.abs.hi

lemma max_fold_start (acc : ℤ) (xs : List ℤ) : acc ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl]
    exact le_trans (le_max_left acc x) (ih _)

lemma max_fold_mem (acc : ℤ) (xs : List ℤ) {z : ℤ} (hz : z ∈ xs) : z ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => simp at hz
  | cons x xs ih =>
    simp only [List.mem_cons, List.foldl] at hz ⊢
    rcases hz with rfl | hz
    · exact le_trans (le_max_right acc z) (max_fold_start _ _)
    · exact ih _ hz

lemma zipIdx_get {α : Type} (xs : List α) (j : ℕ) (hj : j < xs.length) :
    (j, xs[j]) ∈ zipIdx xs := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    rw [zipIdx_cons]
    cases j with
    | zero =>
      simp
    | succ j =>
      have hj' : j < xs.length := by
        simp [List.length_cons] at hj
        omega
      refine List.mem_cons_of_mem _ ?_
      exact List.mem_map.mpr ⟨(j, xs[j]), ih j hj', by simp⟩

lemma foldl_ge_start {α : Type} (f : ℤ → α → ℤ) (hf : ∀ b a, b ≤ f b a) :
    ∀ (xs : List α) (best : ℤ), best ≤ xs.foldl f best := by
  intro xs
  induction xs with
  | nil => intro; rfl
  | cons x xs ih =>
    intro best
    simp only [List.foldl]
    exact le_trans (hf best x) (ih _)

lemma foldl_ge_one {α : Type} (f : ℤ → α → ℤ) (hf : ∀ b a, b ≤ f b a)
    (xs : List α) (best : ℤ) (a : α) (ha : a ∈ xs) (bound : ℤ)
    (hb : ∀ b, bound ≤ f b a) : bound ≤ xs.foldl f best := by
  induction xs generalizing best with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    simp only [List.foldl]
    rcases ha with rfl | ha
    · exact le_trans (hb best) (foldl_ge_start f hf xs _)
    · exact ih _ ha

lemma identityGap_entry (p : List (List Enclosure)) (i j : ℕ)
    (hi : i < p.length) (hj : j < (p[i]).length) :
    gapAt i j (p[i][j]) ≤ identityGap p := by
  unfold identityGap
  have hrow : (j, (p[i])[j]) ∈ zipIdx (p[i]) := zipIdx_get _ j hj
  have hinner : ∀ best, gapAt i j (p[i][j]) ≤
      (zipIdx (p[i])).foldl (fun best (q : ℕ × Enclosure) => max best (gapAt i q.1 q.2)) best := by
    intro best
    exact foldl_ge_one (fun best (q : ℕ × Enclosure) => max best (gapAt i q.1 q.2))
      (fun best q => le_max_left _ _) (zipIdx (p[i])) best (j, (p[i])[j]) hrow _
      (fun best => le_max_right _ _)
  have houter : (i, p[i]) ∈ zipIdx p := zipIdx_get p i hi
  exact foldl_ge_one
    (fun best (q : ℕ × List Enclosure) =>
      (zipIdx q.2).foldl (fun best (r : ℕ × Enclosure) => max best (gapAt q.1 r.1 r.2)) best)
    (fun best q => foldl_ge_start
      (fun best (r : ℕ × Enclosure) => max best (gapAt q.1 r.1 r.2))
      (fun best r => le_max_left _ _) _ _)
    (zipIdx p) 0 (i, p[i]) houter _ hinner

lemma max_fold_fun {α : Type} (acc : ℤ) (xs : List α) (f : α → ℤ) :
    acc ≤ xs.foldl (fun b p => max b (f p)) acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl]
    exact le_trans (le_max_left _ _) (ih _)

lemma holds_abs_le {I : Enclosure} {x : ℝ} (hx : I.holds x) :
    |x| ≤ (I.abs.hi : ℝ) / scale :=
  (Enclosure.abs_holds hx).2

lemma holds_dist_one {I : Enclosure} {x : ℝ} (hx : I.holds x) :
    |x - 1| ≤ ((I.sub (ofInt 1)).abs.hi : ℝ) / scale := by
  have h := Enclosure.sub_holds hx (Enclosure.ofInt_holds 1)
  have hone : ((1 : ℤ) : ℝ) = 1 := by norm_num
  simpa [hone] using holds_abs_le h

lemma colSumNorm_of_entries (A : Matrix (Fin 20) (Fin 20) ℝ) {ε : ℝ}
    (h : ∀ i j, |A i j| ≤ ε) : colSumNorm A ≤ 20 * ε := by
  refine Finset.sup'_le _ _ ?_
  intro j _
  have hsum : ∑ i, |A i j| ≤ ∑ _ : Fin 20, ε :=
    Finset.sum_le_sum fun i _ => h i j
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hsum

lemma col_lower (P : Matrix (Fin 20) (Fin 20) ℝ) (x : Fin 20 → ℝ) :
    ∑ i, |x i| - colSumNorm (1 - P) * ∑ i, |x i| ≤ ∑ i, |(P *ᵥ x) i| := by
  have hF := colSumNorm_mulVec (1 - P) x
  have hsub : ∀ i, |(P *ᵥ x) i| ≥ |x i| - |((1 - P) *ᵥ x) i| := by
    intro i
    rw [mulVec_sub]
    simpa using abs_sub_abs_le_abs_sub (x i) (((1 - P) *ᵥ x) i)
  have hsum : ∑ i, |(P *ᵥ x) i| ≥ ∑ i, |x i| - ∑ i, |((1 - P) *ᵥ x) i| := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsub i
    -- h : ∑ (|x| - |Fx|) ≤ ∑ |Px|
    simpa [Finset.sum_sub_distrib] using h
  linarith

lemma inj_of_residual (P : Matrix (Fin 20) (Fin 20) ℝ)
    (hε : colSumNorm (1 - P) < 1) : Injective (Matrix.toLin' P) := by
  intro x y hxy
  have hvec : P *ᵥ (x - y) = 0 := by
    rw [← Matrix.toLin'_apply, map_sub, hxy, sub_self]
  have hlow := col_lower P (x - y)
  have hzero : ∑ i, |(P *ᵥ (x - y)) i| = 0 := by simp [hvec]
  have hle : ∑ i, |(x - y) i| ≤ colSumNorm (1 - P) * ∑ i, |(x - y) i| := by
    have := hlow
    rw [hzero] at this
    linarith
  have hfac : (1 - colSumNorm (1 - P)) * ∑ i, |(x - y) i| ≤ 0 := by
    have hmul : (1 - colSumNorm (1 - P)) * ∑ i, |(x - y) i| =
        ∑ i, |(x - y) i| - colSumNorm (1 - P) * ∑ i, |(x - y) i| := by ring
    linarith
  have hpos : 0 < 1 - colSumNorm (1 - P) := by linarith
  have hsum0 : ∑ i, |(x - y) i| = 0 := by
    have hs : 0 ≤ ∑ i, |(x - y) i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hle0 : ∑ i, |(x - y) i| ≤ 0 := by
      have hzeroMul : (1 - colSumNorm (1 - P)) * 0 = 0 := by ring
      rw [← hzeroMul] at hfac
      exact le_of_mul_le_mul_of_pos_left hfac hpos
    linarith
  ext i
  have hi : |(x - y) i| = 0 := by
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ |(x - y) k| := fun k _ => abs_nonneg _
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
  exact sub_eq_zero.mp (abs_eq_zero.mp hi)

noncomputable def invOfInj (P : Matrix (Fin 20) (Fin 20) ℝ)
    (hinj : Injective (Matrix.toLin' P)) : Matrix (Fin 20) (Fin 20) ℝ :=
  Matrix.toLin'.symm (LinearEquiv.ofBijective (Matrix.toLin' P)
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).symm.toLinearMap

lemma mul_invOfInj (P : Matrix (Fin 20) (Fin 20) ℝ) (hinj : Injective (Matrix.toLin' P)) :
    P * invOfInj P hinj = 1 := by
  let e := LinearEquiv.ofBijective (Matrix.toLin' P)
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hS : Matrix.toLin' (invOfInj P hinj) = e.symm.toLinearMap := by
    unfold invOfInj
    exact LinearEquiv.apply_symm_apply Matrix.toLin' e.symm.toLinearMap
  apply (Matrix.toLin' (m := Fin 20) (n := Fin 20)).injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_one, hS]
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  exact e.apply_symm_apply v

lemma colSumNorm_invOfInj (P : Matrix (Fin 20) (Fin 20) ℝ)
    (hinj : Injective (Matrix.toLin' P)) (hε : colSumNorm (1 - P) < 1) :
    colSumNorm (invOfInj P hinj) ≤ (1 - colSumNorm (1 - P))⁻¹ := by
  have hmul := mul_invOfInj P hinj
  refine Finset.sup'_le _ _ ?_
  intro j _
  let col : Fin 20 → ℝ := fun i => invOfInj P hinj i j
  have hcol : P *ᵥ col = fun i => if i = j then 1 else 0 := by
    funext i
    have hmulij : (P * invOfInj P hinj) i j = if i = j then 1 else 0 := by
      simpa [Matrix.one_apply] using congr_fun (congr_fun hmul i) j
    simpa [col, Matrix.mulVec_apply_eq_sum, Matrix.mul_apply] using hmulij
  have hlow := col_lower P col
  have hright : ∑ i : Fin 20, |(P *ᵥ col) i| = 1 := by
    have hpt : ∀ i, |(P *ᵥ col) i| = if i = j then (1 : ℝ) else 0 := by
      intro i
      rw [hcol]
      by_cases h : i = j
      · simp [h, abs_one]
      · simp [h, abs_zero]
    have hsum : ∑ i : Fin 20, (if i = j then (1 : ℝ) else (0 : ℝ)) = 1 := by
      have hsingle := Finset.sum_eq_single
        (f := fun i : Fin 20 => if i = j then (1 : ℝ) else (0 : ℝ)) j
        (by intro i _ hne; simp [hne])
        (by intro hj; exact absurd (Finset.mem_univ j) hj)
      simpa using hsingle
    have hrewrite : ∑ i : Fin 20, |(P *ᵥ col) i| =
        ∑ i : Fin 20, (if i = j then (1 : ℝ) else (0 : ℝ)) :=
      Finset.sum_congr rfl fun i _ => hpt i
    rw [hrewrite, hsum]
  have hpos : 0 < 1 - colSumNorm (1 - P) := by linarith
  have hle : (1 - colSumNorm (1 - P)) * ∑ i, |col i| ≤ 1 := by
    have hmul' : (1 - colSumNorm (1 - P)) * ∑ i, |col i| =
        ∑ i, |col i| - colSumNorm (1 - P) * ∑ i, |col i| := by ring
    linarith
  have hbound : ∑ i, |col i| ≤ (1 - colSumNorm (1 - P))⁻¹ := by
    rw [← mul_one ((1 - colSumNorm (1 - P))⁻¹)]
    exact (le_inv_mul_iff₀ hpos).mpr hle
  simpa [col] using hbound

lemma invOfInj_mul (P : Matrix (Fin 20) (Fin 20) ℝ) (hinj : Injective (Matrix.toLin' P)) :
    invOfInj P hinj * P = 1 := by
  let e := LinearEquiv.ofBijective (Matrix.toLin' P)
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hS : Matrix.toLin' (invOfInj P hinj) = e.symm.toLinearMap := by
    unfold invOfInj
    exact LinearEquiv.apply_symm_apply Matrix.toLin' e.symm.toLinearMap
  apply (Matrix.toLin' (m := Fin 20) (n := Fin 20)).injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_one, hS]
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  have hmap : (Matrix.toLin' P) v = e v := rfl
  rw [hmap]
  exact e.symm_apply_apply v

lemma picked_abs_le (rows : List (List Enclosure)) (i j : Fin 20) :
    |picked rows i j| ≤ ((rows.getD i.val []).getD j.val (ofInt 0)).abs.hi / scale :=
  holds_abs_le (picked_in rows i j)

lemma residual_eps_lt :
    (resolventNorms.2.2.1 : ℝ) / scale * 20 < 1 := by
  have h := resolvent_norms_lt.2.2.1
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hnum : (resolventNorms.2.2.1 : ℝ) * 20 < scale := by exact_mod_cast h
  have hrewrite : (resolventNorms.2.2.1 : ℝ) / scale * 20 =
      (resolventNorms.2.2.1 : ℝ) * 20 / scale := by ring
  rw [hrewrite, div_lt_iff₀ hs, one_mul]
  exact hnum

lemma colSumNorm_one_sub_product (A B : Matrix (Fin 20) (Fin 20) ℝ)
    (hε : colSumNorm (1 - A * B) < 1) : colSumNorm (invOfInj (A * B) (inj_of_residual (A * B) hε)) ≤
    (1 - colSumNorm (1 - A * B))⁻¹ :=
  colSumNorm_invOfInj (A * B) (inj_of_residual (A * B) hε) hε

end Hyperu.Minorant
