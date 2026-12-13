module

public import Hyperu.Minorant.TailNodalJets
public import Hyperu.Minorant.ColumnMassSoundness
public import Hyperu.Minorant.JetEnvSoundness
public import Hyperu.Minorant.JetMatrix
public import Hyperu.Minorant.SignCertificate

@[expose] public section

/-!
# Soundness of `CertR`: `cexp`, column masses, `R`, `R₀`, `Y_f`, `inverseBlock`, `A₁`, `A₂`.

Proves that the interval enclosures in `CertR` contain the exact real wave-jet
matrices `realR`, `realR0`, `realYf`, the exact real inverses `(I ∓ realR)⁻¹`,
and the exact real interpolation matrices `realA1`, `realA2`.
-/

open Complex (I)
open Hyperu.Minorant.Enclosure
open scoped BigOperators Matrix

namespace Hyperu.Minorant

/-! ### 1. Soundness of `cosSinAny` and `cexp` -/

theorem twoPiEnc_holds : twoPiEnc.holds (2 * Real.pi) := by
  unfold twoPiEnc
  simpa using mul_holds (ofInt_holds 2) (piEnclosure_holds 30 8)

theorem reducedPos_holds {I : Enclosure} {x : ℝ} (hx : I.holds x) :
    ∃ k : ℤ, (reducedPos I).holds (x + k * (2 * Real.pi)) := by
  unfold reducedPos
  dsimp only
  let p := periodIndex I
  have hr : (I.sub ((ofInt p).mul twoPiEnc)).holds (x - p * (2 * Real.pi)) :=
    sub_holds hx (mul_holds (ofInt_holds p) twoPiEnc_holds)
  set r := I.sub ((ofInt p).mul twoPiEnc)
  have ha : ∃ k₁ : ℤ, (if r.lo < 0 then r.add twoPiEnc else r).holds (x + k₁ * (2 * Real.pi)) := by
    split_ifs
    · refine ⟨1 - p, ?_⟩
      convert add_holds hr twoPiEnc_holds using 1
      push_cast; ring
    · refine ⟨-p, ?_⟩
      convert hr using 1
      push_cast; ring
  obtain ⟨k₁, ha⟩ := ha
  set a := if r.lo < 0 then r.add twoPiEnc else r
  by_cases ha0 : a.lo < 0
  · rw [if_pos ha0]
    refine ⟨k₁ + 1, ?_⟩
    convert add_holds ha twoPiEnc_holds using 1
    push_cast; ring
  · rw [if_neg ha0]
    exact ⟨k₁, ha⟩

theorem cosSinAny_holds {I : Enclosure} {x : ℝ} (hx : I.holds x)
    (hlo : 0 ≤ (halved (reducedPos I) 6).lo)
    (hhi : (halved (reducedPos I) 6).hi * 4 ≤ scale) :
    (cosSinAny I).sinEnc.holds (Real.sin x) ∧ (cosSinAny I).cosEnc.holds (Real.cos x) := by
  obtain ⟨k, hk⟩ := reducedPos_holds hx
  have hq := halved_holds hk 6
  have hy0 : 0 ≤ (x + (k : ℝ) * (2 * Real.pi)) / 2 ^ 6 := by
    have h0 : (0 : ℝ) ≤ ((halved (reducedPos I) 6).lo : ℝ) / scale :=
      div_nonneg (by exact_mod_cast hlo) (by exact_mod_cast scale_pos.le)
    exact le_trans h0 hq.1
  have hy4 : (x + (k : ℝ) * (2 * Real.pi)) / 2 ^ 6 ≤ 1 / 4 := by
    have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
    have hhiR : ((halved (reducedPos I) 6).hi : ℝ) / scale ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hs (by norm_num : (0 : ℝ) < 4)]
      have h' : ((halved (reducedPos I) 6).hi : ℝ) * 4 ≤ scale := by exact_mod_cast hhi
      linarith
    exact le_trans hq.2 hhiR
  unfold cosSinAny
  simp only [hlo, ↓reduceDIte]
  have hsin := sinTaylor_holds hlo hq hy0 hy4 10
  have hcos := cosTaylor_holds hlo hq hy0 hy4 10
  set p : SinCos := ⟨(halved (reducedPos I) 6).sinTaylor hlo 10,
    (halved (reducedPos I) 6).cosTaylor hlo 10⟩
  have hit := SinCos.iterate_holds (p := p) hsin hcos 6
  have harg : (2 : ℝ) ^ 6 * ((x + (k : ℝ) * (2 * Real.pi)) / 2 ^ 6) =
      x + (k : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi] at hit
  exact hit

def cexpReady (z : CEnclosure) : Bool :=
  decide (z.re.hi.natAbs ≤ scale.natAbs * 2 ^ 8 ∧
    z.re.lo.natAbs ≤ scale.natAbs * 2 ^ 8 ∧
    0 ≤ (halved (reducedPos z.im) 6).lo ∧
    (halved (reducedPos z.im) 6).hi * 4 ≤ scale)

theorem cexp_holds {z : CEnclosure} {w : ℂ} (hw : z.holds w) (hr : cexpReady z = true) :
    (cexp z).holds (Complex.exp w) := by
  simp only [cexpReady, decide_eq_true_eq] at hr
  obtain ⟨hhi, hlo, hslo, hshi⟩ := hr
  have he := expEnc_holds hw.1 hhi hlo
  have ⟨hsin, hcos⟩ := cosSinAny_holds hw.2 hslo hshi
  unfold cexp
  have hsc : (⟨(cosSinAny z.im).cosEnc, (cosSinAny z.im).sinEnc⟩ : CEnclosure).holds
      (Complex.cos w.im + Complex.sin w.im * I) := by
    have hre : (Complex.cos w.im + Complex.sin w.im * I).re = Real.cos w.im := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him : (Complex.cos w.im + Complex.sin w.im * I).im = Real.sin w.im := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    exact ⟨by rwa [hre], by rwa [him]⟩
  have hsm := CEnclosure.smul_holds he hsc
  have hexp : ((Real.exp w.re : ℝ) : ℂ) * (Complex.cos w.im + Complex.sin w.im * I) =
      Complex.exp w := by
    rw [Complex.exp_eq_exp_re_mul_sin_add_cos]
    simp [Complex.ofReal_exp, Complex.ofReal_cos, Complex.ofReal_sin]
  rwa [hexp] at hsm

/-! ### 2. Soundness of `slotColumns`, `allColumns`, `vColumn`, `mAbsCols`, `vAbsCol` -/

private lemma slotColumns_accum_holds (n j : ℕ) :
    ∀ (fuel ell : ℕ) (sc sd : CEnclosure) (scR sdR : ℂ),
      sc.holds scR → sd.holds sdR →
      j ≤ ell → 16 ≤ ell + fuel →
      let res := slotColumns.accum coeffList n j fuel ell sc sd
      res.1.holds (scR + ∑ ℓ ∈ Finset.Icc (ell : ℤ) 15,
          ((ℓ - j : ℤ) : ℂ) * minorantPCoeff ℓ * columnPhase ℓ (j : ℤ) n) ∧
      res.2.holds (sdR + ∑ ℓ ∈ Finset.Icc (ell : ℤ) 15,
          minorantPCoeff ℓ * columnPhase ℓ (j : ℤ) n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ell sc sd scR sdR hsc hsd _ hge
    have h16 : (15 : ℤ) < (ell : ℤ) := by omega
    simp only [slotColumns.accum, Finset.Icc_eq_empty_of_lt h16, Finset.sum_empty, add_zero]
    exact ⟨hsc, hsd⟩
  | succ fuel ih =>
    intro ell sc sd scR sdR hsc hsd hjle hge
    unfold slotColumns.accum
    split_ifs with h16
    · have h16' : (15 : ℤ) < (ell : ℤ) := by omega
      simp only [Finset.Icc_eq_empty_of_lt h16', Finset.sum_empty, add_zero]
      exact ⟨hsc, hsd⟩
    · have hell : ell < 16 := by omega
      have hP : (coeffList.getD ell zeroC).holds (minorantPCoeff (ell : ℤ)) := by
        simpa using coeffList_holds ⟨ell, hell⟩
      have hph := phase_holds_columnPhase ell j n hjle
      have hterm := CEnclosure.mul_holds hP hph
      have htermC := CEnclosure.smul_holds (ofInt_holds ((ell : ℤ) - (j : ℤ))) hterm
      have hsc' := CEnclosure.add_holds hsc htermC
      have hsd' := CEnclosure.add_holds hsd hterm
      have hrec := ih (ell + 1) _ _ _ _ hsc' hsd' (by omega) (by omega)
      have hsplit : Finset.Icc (ell : ℤ) 15 = insert (ell : ℤ) (Finset.Icc ((ell + 1 : ℕ) : ℤ) 15) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (ell : ℤ) ∉ Finset.Icc ((ell + 1 : ℕ) : ℤ) 15 := by
        simp [Finset.mem_Icc]
      rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot]
      constructor
      · convert hrec.1 using 1
        push_cast; ring
      · convert hrec.2 using 1
        ring

theorem slotColumns_holds (n j : ℕ) :
    (slotColumns piTight coeffList certKappa n j).1.holds (columnCsc (j : ℤ) n) ∧
    (slotColumns piTight coeffList certKappa n j).2.holds (columnCot (j : ℤ) n) := by
  unfold slotColumns
  have hacc := slotColumns_accum_holds n j 16 (j + 1) zeroC zeroC 0 0 zeroC_holds zeroC_holds
    (by omega) (by omega)
  simp only [zero_add] at hacc
  have hbf := bFold_holds_foldWeight j
  have hk := certKappa_holds
  have hfw : (foldWeight (j : ℤ)) = (((if j = 0 then (1 : ℝ) else 2) : ℝ) : ℂ) := by
    by_cases hj0 : j = 0
    · simp [foldWeight, hj0]
    · have hj0' : (j : ℤ) ≠ 0 := by omega
      simp [foldWeight, hj0, hj0']
  constructor
  · have hfac := mul_holds (mul_holds (ofInt_holds (-4)) (mul_holds hk hk)) hbf
    have h := CEnclosure.smul_holds hfac hacc.1
    convert h using 1
    unfold columnCsc
    rw [hfw]; push_cast; ring
  · have hP : (coeffList.getD j zeroC).holds (minorantPCoeff (j : ℤ)) := by
      by_cases hj : j < 16
      · simpa using coeffList_holds ⟨j, hj⟩
      · have hgt : 15 < (j : ℤ).natAbs := by omega
        have hget : coeffList.getD j zeroC = zeroC := by
          have hlen : coeffList.length = 16 := by decide +kernel
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : coeffList.length ≤ j)]
        rw [hget, minorantPCoeff_supported (j : ℤ) hgt]
        exact zeroC_holds
    have hinner := CEnclosure.add_holds hP (CEnclosure.smul_holds (ofInt_holds 2) hacc.2)
    have hmulI : (⟨(CEnclosure.add (coeffList.getD j zeroC)
          ((slotColumns.accum coeffList n j 16 (j + 1) zeroC zeroC).2.smul (ofInt 2))).im.neg,
        (CEnclosure.add (coeffList.getD j zeroC)
          ((slotColumns.accum coeffList n j 16 (j + 1) zeroC zeroC).2.smul (ofInt 2))).re⟩ :
        CEnclosure).holds
        (I * (minorantPCoeff (j : ℤ) +
          2 * ∑ ℓ ∈ Finset.Icc ((j + 1 : ℕ) : ℤ) 15,
            minorantPCoeff ℓ * columnPhase ℓ (j : ℤ) n)) := by
      constructor
      · simpa [Complex.mul_re] using neg_holds hinner.2
      · simpa [Complex.mul_im] using hinner.1
    have h := CEnclosure.smul_holds (mul_holds hk hbf) hmulI
    convert h using 1
    unfold columnCot
    rw [hfw]; push_cast; ring

theorem massCscSoundness_holds : MassCscSoundness where
  holds j n := by
    unfold nodeColumns
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt]
    exact (slotColumns_holds n j.val).1

theorem massCotSoundness_holds : MassCotSoundness where
  holds j n := by
    unfold nodeColumns
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt]
    exact (slotColumns_holds n j.val).2

theorem vColumn_holds (j : Fin 16) :
    ((vColumn coeffList).getD j.val zeroC).holds
      (foldWeight (j.val : ℤ) * minorantPCoeff (j.val : ℤ)) := by
  unfold vColumn
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt,
    Option.map_some, Option.getD_some]
  have h := CEnclosure.smul_holds (bFold_holds_foldWeight j.val) (coeffList_holds j)
  have hfw : foldWeight (j.val : ℤ) = (((if j.val = 0 then (1 : ℝ) else 2) : ℝ) : ℂ) := by
    by_cases hj0 : j.val = 0
    · simp [foldWeight, hj0]
    · have hj0' : (j.val : ℤ) ≠ 0 := by omega
      simp [foldWeight, hj0, hj0']
  rwa [hfw]

theorem vAbsCol_holds (j : Fin 16) :
    (vAbsCol.getD j.val (ofInt 0)).holds
      ‖foldWeight (j.val : ℤ) * minorantPCoeff (j.val : ℤ)‖ := by
  unfold vAbsCol
  have hlen : (vColumn coeffList).length = 16 := by simp [vColumn]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  have hget : (vColumn coeffList)[j.val]? = some ((vColumn coeffList).getD j.val zeroC) := by
    rw [List.getD_eq_getElem?_getD]
    have hlt : j.val < (vColumn coeffList).length := by omega
    rw [List.getElem?_eq_getElem hlt]
    rfl
  rw [hget]
  exact CEnclosure.norm_holds (vColumn_holds j)

/-! Structural list-fold lemmas so matrix indexing never unfolds heavy enclosures. -/

private lemma list_getElem?_eq_some_getD {α : Type} (xs : List α) (d : α) (i : ℕ) (hi : i < xs.length) :
    xs[i]? = some (xs.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private lemma list_map_getD {α β : Type} (f : α → β) (xs : List α) (a0 : α) (b0 : β) (i : ℕ)
    (hi : i < xs.length) :
    (xs.map f).getD i b0 = f (xs.getD i a0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, list_getElem?_eq_some_getD xs a0 i hi]
  rfl

private lemma zipIdx_map_getD {α β : Type} (xs : List α) (f : ℕ × α → β) (a0 : α) (b0 : β)
    (i : ℕ) (hi : i < xs.length) :
    ((zipIdx xs).map f).getD i b0 = f (i, xs.getD i a0) := by
  unfold zipIdx
  have hlen : ((List.range xs.length).zip xs).length = xs.length := by simp
  rw [list_map_getD f _ (0, a0) b0 i (by omega)]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getElem_zip, List.getElem_range]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private lemma fin_sum_lt_succ {n : ℕ} (f : Fin n → ℝ) (N : ℕ) (hN : N < n) :
    (∑ j : Fin n, if j.val < N + 1 then f j else 0) =
      (∑ j : Fin n, if j.val < N then f j else 0) + f ⟨N, hN⟩ := by
  let idxN : Fin n := ⟨N, hN⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxN)]
  have hL : (if idxN.val < N + 1 then f idxN else 0) = f idxN := if_pos (Nat.lt_succ_self N)
  rw [hL, add_comm]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxN)]
  have hL0 : (if idxN.val < N then f idxN else 0) = 0 := if_neg (lt_irrefl N)
  rw [hL0, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjne : j.val ≠ N := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  by_cases hlt : j.val < N
  · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
  · have hnot : ¬ j.val < N + 1 := by omega
    rw [if_neg hnot, if_neg hlt]

private lemma foldl_append_pair {α β : Type} (f : α → β × β) :
    ∀ (xs : List α) (acc : List β),
      xs.foldl (fun a x => a ++ [(f x).1, (f x).2]) acc =
        acc ++ xs.flatMap fun x => [(f x).1, (f x).2]
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [foldl_append_pair f xs (acc ++ [(f x).1, (f x).2]), List.append_assoc]

private lemma flatMap_pair_length {α β : Type} (f : α → β × β) :
    ∀ (xs : List α), (xs.flatMap fun x => [(f x).1, (f x).2]).length = 2 * xs.length
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      flatMap_pair_length f xs]
    omega

private lemma flatMap_pair_getD {α β : Type} (f : α → β × β) (a0 : α) (b0 : β) :
    ∀ (xs : List α) (i : ℕ), i < 2 * xs.length →
      (xs.flatMap fun x => [(f x).1, (f x).2]).getD i b0 =
        if i % 2 = 0 then (f (xs.getD (i / 2) a0)).1 else (f (xs.getD (i / 2) a0)).2
  | [], i, hi => by simp at hi
  | x :: xs, 0, _ => by simp
  | x :: xs, 1, _ => by simp
  | x :: xs, i + 2, hi => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ]
    have hi' : i < 2 * xs.length := by simp at hi; omega
    rw [flatMap_pair_getD f a0 b0 xs i hi']
    have hmod : (i + 2) % 2 = i % 2 := by omega
    have hdiv : (i + 2) / 2 = i / 2 + 1 := by omega
    simp [hmod, hdiv]

private lemma foldl_append_cols {α β : Type} (f : α → β × β) :
    ∀ (xs : List α) (rc rd : List β),
      xs.foldl (fun (a, b) x => (a ++ [(f x).1], b ++ [(f x).2])) (rc, rd) =
        (rc ++ xs.map (fun x => (f x).1), rd ++ xs.map (fun x => (f x).2))
  | [], rc, rd => by simp
  | x :: xs, rc, rd => by
    simp only [List.foldl_cons, List.map_cons]
    rw [foldl_append_cols f xs (rc ++ [(f x).1]) (rd ++ [(f x).2])]
    simp [List.append_assoc]

/-- The 22 real atomic columns indexed by `Fin 22`: `(0, csc), (0, cot), (1, csc), (1, cot), ...`. -/
noncomputable def realLCol (idx : Fin 22) (j : Fin 16) : ℂ :=
  let n := lNodes.getD (idx.val / 2) 0
  if idx.val % 2 = 0 then columnCsc (j.val : ℤ) n else columnCot (j.val : ℤ) n

private lemma allColumns_eq_flatMap_gen (pi : Enclosure) (cs : List CEnclosure) (kappa : Enclosure) :
    allColumns pi cs kappa =
      lNodes.flatMap fun n =>
        [(nodeColumns pi cs kappa n).1, (nodeColumns pi cs kappa n).2] := by
  unfold allColumns
  rw [foldl_append_pair (fun n => nodeColumns pi cs kappa n) lNodes [], List.nil_append]

private lemma allColumns_length : (allColumns piTight coeffList certKappa).length = 22 := by
  rw [allColumns_eq_flatMap_gen, flatMap_pair_length]
  decide

private lemma allColumns_getD (idx : Fin 22) :
    (allColumns piTight coeffList certKappa).getD idx.val [] =
      let n := lNodes.getD (idx.val / 2) 0
      if idx.val % 2 = 0 then (nodeColumns piTight coeffList certKappa n).1
      else (nodeColumns piTight coeffList certKappa n).2 := by
  rw [allColumns_eq_flatMap_gen]
  have hlt : idx.val < 2 * lNodes.length := by
    have h11 : lNodes.length = 11 := by decide
    have h22 : idx.val < 22 := idx.isLt
    omega
  exact flatMap_pair_getD (fun n => nodeColumns piTight coeffList certKappa n) 0 [] lNodes idx.val hlt

theorem allColumns_holds (idx : Fin 22) (j : Fin 16) :
    (((allColumns piTight coeffList certKappa).getD idx.val []).getD j.val zeroC).holds
      (realLCol idx j) := by
  rw [allColumns_getD idx]
  unfold realLCol
  split_ifs
  · exact massCscSoundness_holds.holds j _
  · exact massCotSoundness_holds.holds j _

theorem mAbsCols_holds (idx : Fin 22) (j : Fin 16) :
    ((mAbsCols.getD idx.val []).getD j.val (ofInt 0)).holds ‖realLCol idx j‖ := by
  unfold mAbsCols
  have hlen1 : (allColumns piTight coeffList certKappa).length = 22 := allColumns_length
  have hlen2 : ((allColumns piTight coeffList certKappa).getD idx.val []).length = 16 := by
    rw [allColumns_getD idx]
    split_ifs <;> simp [nodeColumns]
  rw [list_map_getD (fun col => col.map CEnclosure.norm) _ [] [] idx.val (by rw [hlen1]; exact idx.isLt),
    list_map_getD CEnclosure.norm _ zeroC (ofInt 0) j.val (by rw [hlen2]; exact j.isLt)]
  exact CEnclosure.norm_holds (allColumns_holds idx j)

/-! ### 3. Soundness of `applyColumn`, `matrixR`, `matrixR0`, `yfBlock` -/

theorem sqrt3Enc_holds : sqrt3Enc.holds (Real.sqrt 3) := by
  unfold sqrt3Enc
  exact sqrt_holds _ (ofInt_holds 3)

theorem bEnc_holds : bEnc.holds triB := by
  unfold bEnc triB
  have h := mul_holds sqrt3Enc_holds (ofRat_holds 1 2 (by decide))
  convert h using 1
  ring

/-- Real wave-jet pair matching `applyColumn`. -/
noncomputable def realApplyColumn (D Q : ℝ) (n : ℕ) (k v : ℝ) (col : Fin 16 → ℂ) : ℝ × ℝ :=
  let s1 := ∑ j : Fin 16,
    (waveLambda k (minorantAtom (j.val : ℤ)) *
      Complex.exp (I * Real.pi * waveZeta k v (minorantAtom (j.val : ℤ)) * n) * col j).re
  let s2 := ∑ j : Fin 16,
    (((D : ℂ) - I * Real.pi * waveZeta k v (minorantAtom (j.val : ℤ))) *
      (waveLambda k (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta k v (minorantAtom (j.val : ℤ)) * n) * col j)).re
  ((-s1) * Q⁻¹, s2 * Q⁻¹)

/-- Decidable check that every `divOr` and `cexp` inside `applyColumn` is valid. -/
def applyColumnStepReady (n : ℕ) (k v : Enclosure) (j : ℕ) : Bool :=
  let t := tFreq j
  let denom := (k.mul k).add (t.mul t)
  let Xk := divOr bConst denom
  let zetaRe := (t.mul Xk).neg
  let zetaIm := (k.mul Xk).sub v
  let zArg : CEnclosure :=
    ⟨((piTight.mul zetaIm).mul (ofInt (n : ℤ))).neg,
      (piTight.mul zetaRe).mul (ofInt (n : ℤ))⟩
  decide (0 < denom.lo ∧ 0 < (bEnc.mul denom).lo) && cexpReady zArg

def applyColumnReady (n : ℕ) (k v : Enclosure) : Bool :=
  (List.range 16).all (applyColumnStepReady n k v)

private lemma applyColumn_step_holds (dEnc kEnc vEnc : Enclosure) (n : ℕ)
    {D k v : ℝ} (hD : dEnc.holds D) (hk : kEnc.holds k) (hv : vEnc.holds v)
    (col : List CEnclosure) (colR : Fin 16 → ℂ)
    (hcol : ∀ j : Fin 16, (col.getD j.val zeroC).holds (colR j))
    (hready : applyColumnReady n kEnc vEnc = true) :
    ∀ N : ℕ, N ≤ 16 →
      let res := (List.range N).foldl (fun (rc, rd) j =>
        let t := tFreq j
        let denom := (kEnc.mul kEnc).add (t.mul t)
        let Xk := divOr bConst denom
        let lam : CEnclosure := ⟨divOr kEnc (bEnc.mul denom), divOr t (bEnc.mul denom)⟩
        let zetaRe := (t.mul Xk).neg
        let zetaIm := (kEnc.mul Xk).sub vEnc
        let phase := cexp ⟨((piTight.mul zetaIm).mul (ofInt (n : ℤ))).neg,
          (piTight.mul zetaRe).mul (ofInt (n : ℤ))⟩
        let base := (lam.mul phase).mul (col.getD j zeroC)
        let fac : CEnclosure := ⟨dEnc.add (piTight.mul zetaIm), (piTight.mul zetaRe).neg⟩
        (rc.sub base.re, rd.add (fac.mul base).re)) (ofInt 0, ofInt 0)
      res.1.holds (-∑ j : Fin 16, if j.val < N then
          (waveLambda k (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta k v (minorantAtom (j.val : ℤ)) * n) * colR j).re
        else 0) ∧
      res.2.holds (∑ j : Fin 16, if j.val < N then
          (((D : ℂ) - I * Real.pi * waveZeta k v (minorantAtom (j.val : ℤ))) *
            (waveLambda k (minorantAtom (j.val : ℤ)) *
              Complex.exp (I * Real.pi * waveZeta k v (minorantAtom (j.val : ℤ)) * n) * colR j)).re
        else 0) := by
  intro N
  induction N with
  | zero =>
    intro _
    simp only [List.range_zero, List.foldl_nil, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero,
      neg_zero]
    exact ⟨by simpa using ofInt_holds 0, by simpa using ofInt_holds 0⟩
  | succ N ih =>
    intro hN
    have ih' := ih (by omega)
    have hstep := List.all_eq_true.mp hready N (List.mem_range.mpr (by omega))
    simp only [applyColumnStepReady, Bool.and_eq_true, decide_eq_true_eq] at hstep
    obtain ⟨⟨hden, hbden⟩, hcexp⟩ := hstep
    have ht := tFreq_holds N
    have hdenom := add_holds (mul_holds hk hk) (mul_holds ht ht)
    have hXk : (divOr bConst ((kEnc.mul kEnc).add ((tFreq N).mul (tFreq N)))).holds
        (waveX k (minorantAtom (N : ℤ))) := by
      unfold divOr waveX
      simp only [hden, ↓reduceDIte]
      simpa [pow_two] using div_holds (Or.inl hden) bConst_holds hdenom
    have hlam : (⟨divOr kEnc (bEnc.mul ((kEnc.mul kEnc).add ((tFreq N).mul (tFreq N)))),
        divOr (tFreq N) (bEnc.mul ((kEnc.mul kEnc).add ((tFreq N).mul (tFreq N))))⟩ : CEnclosure).holds
        (waveLambda k (minorantAtom (N : ℤ))) := by
      have hbd := mul_holds bEnc_holds hdenom
      unfold divOr
      simp only [hbden, ↓reduceDIte]
      have hre := div_holds (Or.inl hbden) hk hbd
      have him := div_holds (Or.inl hbden) ht hbd
      constructor
      · convert hre using 1
        unfold waveLambda
        have hdenR : (triB * (k ^ 2 + minorantAtom (N : ℤ) ^ 2) : ℝ) ≠ 0 := by
          have : (0 : ℝ) < ((bEnc.mul ((kEnc.mul kEnc).add ((tFreq N).mul (tFreq N)))).lo : ℝ) / scale :=
            div_pos (by exact_mod_cast hbden) (by exact_mod_cast scale_pos)
          have hpos : 0 < triB * (k * k + minorantAtom (N : ℤ) * minorantAtom (N : ℤ)) :=
            lt_of_lt_of_le this hbd.1
          nlinarith
        rw [show (triB : ℂ) * ((k : ℂ) ^ 2 + (minorantAtom (N : ℤ) : ℂ) ^ 2) =
            ((triB * (k ^ 2 + minorantAtom (N : ℤ) ^ 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.div_ofReal_re]
        simp [pow_two]
      · convert him using 1
        unfold waveLambda
        rw [show (triB : ℂ) * ((k : ℂ) ^ 2 + (minorantAtom (N : ℤ) : ℂ) ^ 2) =
            ((triB * (k ^ 2 + minorantAtom (N : ℤ) ^ 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.div_ofReal_im]
        simp [pow_two]
    have hzr := neg_holds (mul_holds ht hXk)
    have hzi := sub_holds (mul_holds hk hXk) hv
    have hzArg : (⟨((piTight.mul ((kEnc.mul (divOr bConst ((kEnc.mul kEnc).add ((tFreq N).mul (tFreq N))))).sub vEnc)).mul (ofInt (n : ℤ))).neg,
        (piTight.mul ((tFreq N).mul (divOr bConst ((kEnc.mul kEnc).add ((tFreq N).mul (tFreq N))))).neg).mul (ofInt (n : ℤ))⟩ : CEnclosure).holds
        (I * Real.pi * waveZeta k v (minorantAtom (N : ℤ)) * n) := by
      have hre := neg_holds (mul_holds (mul_holds piTight_holds hzi) (ofInt_holds (n : ℤ)))
      have him := mul_holds (mul_holds piTight_holds hzr) (ofInt_holds (n : ℤ))
      constructor
      · convert hre using 1
        unfold waveZeta
        simp [Complex.mul_re, Complex.mul_im]
      · convert him using 1
        unfold waveZeta
        simp [Complex.mul_re, Complex.mul_im]
    have hph := cexp_holds hzArg hcexp
    have hbase := CEnclosure.mul_holds (CEnclosure.mul_holds hlam hph) (hcol ⟨N, by omega⟩)
    have hfac : (⟨dEnc.add (piTight.mul ((kEnc.mul (divOr bConst ((kEnc.mul kEnc).add ((tFreq N).mul (tFreq N))))).sub vEnc)),
        (piTight.mul ((tFreq N).mul (divOr bConst ((kEnc.mul kEnc).add ((tFreq N).mul (tFreq N))))).neg).neg⟩ : CEnclosure).holds
        ((D : ℂ) - I * Real.pi * waveZeta k v (minorantAtom (N : ℤ))) := by
      have hre := add_holds hD (mul_holds piTight_holds hzi)
      have him := neg_holds (mul_holds piTight_holds hzr)
      constructor
      · convert hre using 1
        unfold waveZeta; simp [Complex.mul_re, Complex.mul_im]
      · convert him using 1
        unfold waveZeta; simp [Complex.mul_re, Complex.mul_im]
    have hfb := CEnclosure.mul_holds hfac hbase
    have hstep1 := sub_holds ih'.1 hbase.1
    have hstep2 := add_holds ih'.2 hfb.1
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    constructor
    · convert hstep1 using 1
      rw [fin_sum_lt_succ _ N (by omega)]; ring
    · convert hstep2 using 1
      rw [fin_sum_lt_succ _ N (by omega)]

theorem applyColumn_holds (dEnc qEnc kEnc vEnc : Enclosure) (n : ℕ)
    {D Q k v : ℝ} (hD : dEnc.holds D) (hQ : qEnc.holds Q) (hQpos : 0 < qEnc.lo)
    (hk : kEnc.holds k) (hv : vEnc.holds v)
    (col : List CEnclosure) (colR : Fin 16 → ℂ)
    (hcol : ∀ j : Fin 16, (col.getD j.val zeroC).holds (colR j))
    (hready : applyColumnReady n kEnc vEnc = true) :
    let res := applyColumn piTight dEnc (divOr (ofInt 1) qEnc) n kEnc vEnc col
    res.1.holds (realApplyColumn D Q n k v colR).1 ∧
    res.2.holds (realApplyColumn D Q n k v colR).2 := by
  have h16 := applyColumn_step_holds dEnc kEnc vEnc n hD hk hv col colR hcol hready 16 le_rfl
  simp only [Fin.is_lt, ↓reduceIte] at h16
  have hqInv : (divOr (ofInt 1) qEnc).holds Q⁻¹ := by
    unfold divOr
    simp only [hQpos, ↓reduceDIte]
    simpa [one_div] using div_holds (Or.inl hQpos) (ofInt_holds 1) hQ
  unfold applyColumn realApplyColumn
  refine ⟨?_, ?_⟩
  · exact mul_holds h16.1 hqInv
  · exact mul_holds h16.2 hqInv

/-! ### 4. Exact real matrices `realR`, `realR0`, `realYf`, `realGamma1`, `realGamma2` -/

/-- The `i`-th finite node in increasing order (`i : Fin 10`). -/
def fNodeAt (i : Fin 10) : ℕ := fNodes.getD i.val 1

lemma fNodeAt_mem_shellResidues (i : Fin 10) : fNodeAt i ∈ shellResidues := by
  fin_cases i <;> decide

lemma fNodeAt_mem_minorantNodes (i : Fin 10) : fNodeAt i ∈ minorantNodes := by
  fin_cases i <;> decide

/-- Exact real `20 × 20` opposite-side finite matrix `R`. -/
noncomputable def realR : Matrix (Fin 20) (Fin 20) ℝ := fun i j =>
  let n := fNodeAt ⟨i.val / 2, by omega⟩
  let col : Fin 16 → ℂ := realLCol ⟨j.val + 2, by omega⟩
  let p := realApplyColumn (minorantDN n) (minorantQN n) n minorantHH minorantHH col
  if i.val % 2 = 0 then p.1 else p.2

/-- Exact real `20 × 3` fixed-column matrix `R₀`. -/
noncomputable def realR0 : Matrix (Fin 20) (Fin 3) ℝ := fun i j =>
  let n := fNodeAt ⟨i.val / 2, by omega⟩
  let p := match j.val with
    | 0 => realApplyColumn (minorantDN n) (minorantQN n) n minorantHH minorantHH (realLCol ⟨0, by decide⟩)
    | 1 => realApplyColumn (minorantDN n) (minorantQN n) n minorantHH minorantHH (realLCol ⟨1, by decide⟩)
    | _ => realApplyColumn (minorantDN n) (minorantQN n) n minorantH minorantHH
        (fun l => foldWeight (l.val : ℤ) * minorantPCoeff (l.val : ℤ))
  if i.val % 2 = 0 then p.1 else p.2

/-- Exact real `20 × 8` target matrix `Y_f` on `{1, 3, 4, 7}`. -/
noncomputable def realYf : Matrix (Fin 20) (Fin 8) ℝ := fun i j =>
  let pos := i.val / 2
  if hpos : pos < 4 then
    let n := fNodeAt ⟨pos, by omega⟩
    let fac := (minorantQN 1 / minorantQN n) * Real.exp (Real.pi * (minorantEta : ℝ) * n)
    if i.val % 2 = 0 then
      if j.val = 2 * pos then fac else 0
    else
      if j.val = 2 * pos then fac * (Real.pi * (minorantEta : ℝ) - minorantDN n)
      else if j.val = 2 * pos + 1 then -fac
      else 0
  else 0

noncomputable def realGamma1 : Matrix (Fin 3) (Fin 8) ℝ := fun i j =>
  if j.val = 1 then
    if i.val = 0 then (minorantC0 : ℝ) else if i.val = 2 then (minorantC1 : ℝ) else 0
  else 0

noncomputable def realGamma2 : Matrix (Fin 3) (Fin 8) ℝ := fun i j =>
  if j.val = 1 then
    if i.val = 0 then (minorantC0 : ℝ) else if i.val = 2 then (minorantC2 : ℝ) else 0
  else 0

/-! ### 5. Decidable readiness checks for `matrixR`, `matrixR0`, `yfBlock`, and Gauss–Jordan -/

def certRReady : Bool :=
  fNodes.all (fun n => applyColumnReady n hLarge hLarge && applyColumnReady n hSmall hLarge) &&
  [(0, 1), (1, 3), (2, 4), (3, 7)].all (fun (_, n) =>
    let arg := (piTight.mul etaEnc).mul (ofInt (n : ℤ))
    decide (arg.hi.natAbs ≤ scale.natAbs * 2 ^ 8 ∧ arg.lo.natAbs ≤ scale.natAbs * 2 ^ 8))

set_option maxHeartbeats 0 in
theorem certR_ready : certRReady = true := by
  unfold certRReady
  have hpi : piTight = piLit := piEnc_eq
  rw [hpi]
  decide +kernel

private lemma lookupQD_holds {n : ℕ} (hn : n ∈ shellResidues) :
    let qds := nodesI.map fun m => (m, qAt piTight coeffList m, dAt piTight coeffList m)
    (lookupQD qds n).1.holds (minorantQN n) ∧
    (lookupQD qds n).2.holds (minorantDN n) ∧
    0 < (lookupQD qds n).1.lo := by
  have hnI : n ∈ nodesI := (by decide : ∀ k ∈ shellResidues, k ∈ nodesI) n hn
  have hfind : (nodesI.map fun m => (m, qAt piTight coeffList m, dAt piTight coeffList m)).find?
      (fun p => p.1 = n) = some (n, qAt piTight coeffList n, dAt piTight coeffList n) := by
    have : ∀ m ∈ shellResidues,
        (nodesI.map fun k => (k, k)).find? (fun p => p.1 = m) = some (m, m) := by decide
    -- Direct case split on the 15 elements of shellResidues
    fin_cases hn <;> rfl
  simp only [lookupQD, hfind]
  exact ⟨qAt_holds_minorantQN n hn, dAt_holds_minorantDN hn,
    lt_of_lt_of_le Int.zero_lt_one (qAt_lo_ge_one_of_mem n hnI)⟩

private lemma fNodeAt_mem_fNodes (k : Fin 10) : fNodeAt k ∈ fNodes := by
  fin_cases k <;> decide

def certQds := nodesI.map fun n => (n, qAt piTight coeffList n, dAt piTight coeffList n)
def certRMat := matrixR piTight certQds ((allColumns piTight coeffList certKappa).drop 2)

private lemma matrixR_eq_flatMap_gen (pi : Enclosure) (qds : List (ℕ × Enclosure × Enclosure))
    (cols : List (List CEnclosure)) :
    matrixR pi qds cols = fNodes.flatMap fun n =>
      let p : List Enclosure × List Enclosure :=
        (cols.map (fun col => (applyColumn pi (lookupQD qds n).2 (divOr (ofInt 1) (lookupQD qds n).1) n hLarge hLarge col).1),
         cols.map (fun col => (applyColumn pi (lookupQD qds n).2 (divOr (ofInt 1) (lookupQD qds n).1) n hLarge hLarge col).2))
      [p.1, p.2] := by
  unfold matrixR
  rw [foldl_append_pair (fun n =>
    let qd := lookupQD qds n
    let qInv := divOr (ofInt 1) qd.1
    cols.foldl (fun (rc, rd) col =>
      let e := applyColumn pi qd.2 qInv n hLarge hLarge col
      (rc ++ [e.1], rd ++ [e.2])) ([], [])) fNodes [], List.nil_append]
  congr 1; funext n
  have h := foldl_append_cols
    (fun col => applyColumn pi (lookupQD qds n).2 (divOr (ofInt 1) (lookupQD qds n).1) n hLarge hLarge col)
    cols [] []
  rw [h]; rfl

private lemma certRMat_length : certRMat.length = 20 := by
  unfold certRMat
  rw [matrixR_eq_flatMap_gen, flatMap_pair_length]
  decide

private lemma certRMat_row_length (i : ℕ) (hi : i < 20) : (certRMat.getD i []).length = 20 := by
  unfold certRMat
  rw [matrixR_eq_flatMap_gen]
  have h10 : fNodes.length = 10 := by decide
  rw [flatMap_pair_getD _ 1 [] fNodes i (by omega)]
  split_ifs <;> simp [allColumns_length]

theorem certRMat_holds : entryIn certRMat realR := by
  have hready := certR_ready
  simp only [certRReady, Bool.and_eq_true] at hready
  have hf_ready := List.all_eq_true.mp hready.1
  intro i j
  let k : Fin 10 := ⟨i.val / 2, by omega⟩
  have hqd := lookupQD_holds (fNodeAt_mem_shellResidues k)
  have hm : fNodeAt k ∈ fNodes := fNodeAt_mem_fNodes k
  have hrk : applyColumnReady (fNodeAt k) hLarge hLarge = true :=
    (Bool.and_eq_true _ _ |>.mp (hf_ready _ hm)).1
  have hcol_get : ((allColumns piTight coeffList certKappa).drop 2)[j.val]? =
      some ((allColumns piTight coeffList certKappa).getD (j.val + 2) []) := by
    have hjlt : j.val < 20 := j.isLt
    rw [List.getElem?_drop, Nat.add_comm 2 j.val, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [allColumns_length]; omega)]
    rfl
  have hqd_pos : 0 < (lookupQD certQds (fNodeAt k)).1.lo := hqd.2.2
  have hap := applyColumn_holds (lookupQD certQds (fNodeAt k)).2 (lookupQD certQds (fNodeAt k)).1
    hLarge hLarge (fNodeAt k) hqd.2.1 hqd.1 hqd_pos hLarge_holds hLarge_holds
    ((allColumns piTight coeffList certKappa).getD (j.val + 2) [])
    (realLCol ⟨j.val + 2, by omega⟩)
    (fun l => allColumns_holds ⟨j.val + 2, by omega⟩ l) hrk
  unfold certRMat
  rw [matrixR_eq_flatMap_gen]
  have h10 : fNodes.length = 10 := by decide
  rw [flatMap_pair_getD _ 1 [] fNodes i.val (by have := i.isLt; omega)]
  unfold realR
  dsimp only [fNodeAt] at hap ⊢
  by_cases hev : i.val % 2 = 0
  · simp only [hev, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, hcol_get,
      Option.map_some, Option.getD_some]
    exact hap.1
  · simp only [hev, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, hcol_get,
      Option.map_some, Option.getD_some]
    exact hap.2

theorem shiftedBox_holds (plus : Bool) :
    entryIn (shiftedBox plus) (if plus then (1 : Matrix (Fin 20) (Fin 20) ℝ) - realR else 1 + realR) := by
  intro i j
  have hR := certRMat_holds i j
  have hshift (s : ℤ) :
      ((shiftIdentity s certRMat).getD i.val []).getD j.val (ofInt 0) =
        (if i.val = j.val then ofInt 1 else ofInt 0).add
          ((ofInt s).mul ((certRMat.getD i.val []).getD j.val (ofInt 0))) := by
    unfold shiftIdentity
    rw [zipIdx_map_getD certRMat _ [] [] i.val (by rw [certRMat_length]; exact i.isLt),
      zipIdx_map_getD (certRMat.getD i.val []) _ (ofInt 0) (ofInt 0) j.val
        (by rw [certRMat_row_length i.val i.isLt]; exact j.isLt)]
  cases plus
  · -- plus = false: I + R
    simp only [shiftedBox, Bool.false_eq_true, ↓reduceIte, resolventPack]
    change ((shiftIdentity 1 certRMat).getD i.val []).getD j.val (ofInt 0) |>.holds _
    rw [hshift 1]
    have hd : (if i.val = j.val then ofInt 1 else ofInt 0).holds
        ((1 : Matrix (Fin 20) (Fin 20) ℝ) i j) := by
      simp only [Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simpa using ofInt_holds 1
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simpa [hij, hne] using ofInt_holds 0
    simpa [Matrix.add_apply] using add_holds hd (mul_holds (ofInt_holds 1) hR)
  · -- plus = true: I - R
    simp only [shiftedBox, ↓reduceIte, resolventPack]
    change ((shiftIdentity (-1) certRMat).getD i.val []).getD j.val (ofInt 0) |>.holds _
    rw [hshift (-1)]
    have hd : (if i.val = j.val then ofInt 1 else ofInt 0).holds
        ((1 : Matrix (Fin 20) (Fin 20) ℝ) i j) := by
      simp only [Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simpa using ofInt_holds 1
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simpa [hij, hne] using ofInt_holds 0
    have h := add_holds hd (mul_holds (ofInt_holds (-1)) hR)
    convert h using 1
    simp [Matrix.sub_apply]; ring

/-! ### 6. Exact real inverses `(I - realR)⁻¹` and `(I + realR)⁻¹` -/

theorem real_minus_inv_exists :
    ∃ B : Matrix (Fin 20) (Fin 20) ℝ,
      ((1 : Matrix (Fin 20) (Fin 20) ℝ) - realR) * B = 1 ∧
      B * ((1 : Matrix (Fin 20) (Fin 20) ℝ) - realR) = 1 ∧
      colSumNorm B < 1616 / 100 :=
  certified_minus_inverse (by simpa [shiftedBox] using shiftedBox_holds true)

theorem real_plus_inv_exists :
    ∃ B : Matrix (Fin 20) (Fin 20) ℝ,
      ((1 : Matrix (Fin 20) (Fin 20) ℝ) + realR) * B = 1 ∧
      B * ((1 : Matrix (Fin 20) (Fin 20) ℝ) + realR) = 1 ∧
      colSumNorm B < 389 / 100 :=
  certified_plus_inverse (by simpa [shiftedBox] using shiftedBox_holds false)

noncomputable def realInvMinus : Matrix (Fin 20) (Fin 20) ℝ :=
  Classical.choose real_minus_inv_exists

noncomputable def realInvPlus : Matrix (Fin 20) (Fin 20) ℝ :=
  Classical.choose real_plus_inv_exists

lemma realInvMinus_spec :
    ((1 : Matrix (Fin 20) (Fin 20) ℝ) - realR) * realInvMinus = 1 ∧
    realInvMinus * ((1 : Matrix (Fin 20) (Fin 20) ℝ) - realR) = 1 ∧
    colSumNorm realInvMinus < 1616 / 100 :=
  Classical.choose_spec real_minus_inv_exists

lemma realInvPlus_spec :
    ((1 : Matrix (Fin 20) (Fin 20) ℝ) + realR) * realInvPlus = 1 ∧
    realInvPlus * ((1 : Matrix (Fin 20) (Fin 20) ℝ) + realR) = 1 ∧
    colSumNorm realInvPlus < 389 / 100 :=
  Classical.choose_spec real_plus_inv_exists

/-! ### 7. Soundness of Gauss–Jordan `inverseBlock` -/

def gjPivotsOk (n : ℕ) (a : List (List Enclosure)) : Bool :=
  let aug := a.mapIdx fun i row =>
    row ++ (List.range n).map fun j => if i = j then ofInt 1 else ofInt 0
  let rec go (k : ℕ) (cur : List (List Enclosure)) : Bool :=
    match k with
    | 0 => true
    | k + 1 =>
      let idx := n - (k + 1)
      let piv := (cur.getD idx []).getD idx (ofInt 0)
      decide (0 < piv.lo ∨ piv.hi < 0) && go k (gjStep idx cur)
  go n aug

private lemma gjPivotsOk_go_step {n k : ℕ} {cur nxt : List (List Enclosure)}
    (hstep : gjStep (n - (k + 1)) cur = nxt)
    (hpiv : decide (0 < ((cur.getD (n - (k + 1)) []).getD (n - (k + 1)) (ofInt 0)).lo ∨
      ((cur.getD (n - (k + 1)) []).getD (n - (k + 1)) (ofInt 0)).hi < 0) = true)
    (hrest : gjPivotsOk.go n k nxt = true) :
    gjPivotsOk.go n (k + 1) cur = true := by
  rw [gjPivotsOk.go, hstep, hpiv, hrest]
  rfl

set_option maxHeartbeats 0 in
theorem resolvent_pivots_ok :
    gjPivotsOk 20 resolventPack.minusA = true ∧ gjPivotsOk 20 resolventPack.plusA = true := by
  rw [resolventPack_eq]
  constructor
  · unfold gjPivotsOk
    dsimp only
    rw [show (List.range 20) = List.range minusALit.length from rfl, minus_aug_eq]
    refine gjPivotsOk_go_step minus_step_0 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_1 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_2 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_3 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_4 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_5 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_6 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_7 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_8 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_9 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_10 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_11 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_12 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_13 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_14 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_15 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_16 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_17 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_18 (by decide +kernel) ?_
    refine gjPivotsOk_go_step minus_step_19 (by decide +kernel) rfl
  · unfold gjPivotsOk
    dsimp only
    rw [show (List.range 20) = List.range plusALit.length from rfl, plus_aug_eq]
    refine gjPivotsOk_go_step plus_step_0 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_1 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_2 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_3 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_4 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_5 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_6 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_7 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_8 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_9 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_10 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_11 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_12 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_13 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_14 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_15 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_16 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_17 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_18 (by decide +kernel) ?_
    refine gjPivotsOk_go_step plus_step_19 (by decide +kernel) rfl

/-- Entrywise enclosure for rectangular `m × n` matrices. -/
def rectEntryIn {m n : ℕ} (box : List (List Enclosure)) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, ((box.getD i.val []).getD j.val (ofInt 0)).holds (A i j)

private lemma gjStep_holds {n : ℕ} (k : ℕ) (hk : k < n)
    (cur : List (List Enclosure)) (hlenR : cur.length = n)
    (hlenC : ∀ i < n, (cur.getD i []).length = 2 * n)
    (A B : Matrix (Fin n) (Fin n) ℝ) (E : Matrix (Fin n) (Fin n) ℝ)
    (hAB : ∀ i : Fin n, ∀ j : Fin n,
      ((cur.getD i.val []).getD j.val (ofInt 0)).holds ((E * A) i j) ∧
      ((cur.getD i.val []).getD (n + j.val) (ofInt 0)).holds (E i j))
    (hcol : ∀ i : Fin n, ∀ j : Fin n, j.val < k →
      (E * A) i j = if i = j then 1 else 0)
    (hpiv : 0 < ((cur.getD k []).getD k (ofInt 0)).lo ∨
      ((cur.getD k []).getD k (ofInt 0)).hi < 0) :
    ∃ E' : Matrix (Fin n) (Fin n) ℝ,
      (∀ i : Fin n, ∀ j : Fin n,
        (((gjStep k cur).getD i.val []).getD j.val (ofInt 0)).holds ((E' * A) i j) ∧
        (((gjStep k cur).getD i.val []).getD (n + j.val) (ofInt 0)).holds (E' i j)) ∧
      (∀ i : Fin n, ∀ j : Fin n, j.val < k + 1 →
        (E' * A) i j = if i = j then 1 else 0) ∧
      (gjStep k cur).length = n ∧
      (∀ i < n, ((gjStep k cur).getD i []).length = 2 * n) := by
  let kf : Fin n := ⟨k, hk⟩
  let p := (E * A) kf kf
  have hp_holds : ((cur.getD k []).getD k (ofInt 0)).holds p := (hAB kf kf).1
  have hp_ne : p ≠ 0 := by
    rcases hpiv with hpos | hneg
    · have : (0 : ℝ) < ((cur.getD k []).getD k (ofInt 0)).lo / scale :=
        div_pos (by exact_mod_cast hpos) (by exact_mod_cast scale_pos)
      exact (lt_of_lt_of_le this hp_holds.1).ne'
    · have : (((cur.getD k []).getD k (ofInt 0)).hi : ℝ) / scale < 0 :=
        div_neg_of_neg_of_pos (by exact_mod_cast hneg) (by exact_mod_cast scale_pos)
      exact (lt_of_le_of_lt hp_holds.2 this).ne
  have hinvP : (divOr (ofInt 1) ((cur.getD k []).getD k (ofInt 0))).holds p⁻¹ := by
    unfold divOr
    rcases hpiv with hpos | hneg
    · simp only [hpos, ↓reduceDIte]
      simpa [one_div] using div_holds (Or.inl hpos) (ofInt_holds 1) hp_holds
    · have hnot : ¬ (0 < ((cur.getD k []).getD k (ofInt 0)).lo) := by
        have := ((cur.getD k []).getD k (ofInt 0)).lo_le_hi; omega
      simp only [hnot, hneg, ↓reduceDIte]
      simpa [one_div] using div_holds (Or.inr hneg) (ofInt_holds 1) hp_holds
  -- Elementary row operation matrix L: scales row k by p⁻¹, subtracts (E*A)_{i,k} * new row k from row i ≠ k
  let E' : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if i = kf then p⁻¹ * E kf j
    else E i j - (E * A) i kf * (p⁻¹ * E kf j)
  have hEA' (i j : Fin n) :
      (E' * A) i j = if i = kf then p⁻¹ * (E * A) kf j
        else (E * A) i j - (E * A) i kf * (p⁻¹ * (E * A) kf j) := by
    by_cases hik : i = kf
    · rw [if_pos hik, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [E']; rw [if_pos hik]; ring
    · rw [if_neg hik, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
      have hterm (r : Fin n) : E' i r * A r j =
          E i r * A r j - (E * A) i kf * (p⁻¹ * (E kf r * A r j)) := by
        dsimp only [E']; rw [if_neg hik]; ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl
  refine ⟨E', ?_, ?_, ?_, ?_⟩
  · -- Enclosure for both blocks
    have hget_piv (c : ℕ) (hc : c < 2 * n) :
        (scaleTail (divOr (ofInt 1) ((cur.getD k []).getD k (ofInt 0))) k (cur.getD k [])).getD c (ofInt 0) =
          if c < k then (cur.getD k []).getD c (ofInt 0)
          else ((cur.getD k []).getD c (ofInt 0)).mul (divOr (ofInt 1) ((cur.getD k []).getD k (ofInt 0))) := by
      unfold scaleTail
      rw [zipIdx_map_getD (cur.getD k []) _ (ofInt 0) (ofInt 0) c (by rw [hlenC k hk]; exact hc)]
    have hget_gj (i : Fin n) (c : ℕ) (hc : c < 2 * n) :
        ((gjStep k cur).getD i.val []).getD c (ofInt 0) =
          if i.val = k then
            (scaleTail (divOr (ofInt 1) ((cur.getD k []).getD k (ofInt 0))) k (cur.getD k [])).getD c (ofInt 0)
          else if c < k then (cur.getD i.val []).getD c (ofInt 0)
          else ((cur.getD i.val []).getD c (ofInt 0)).sub
            (((cur.getD i.val []).getD k (ofInt 0)).mul
              ((scaleTail (divOr (ofInt 1) ((cur.getD k []).getD k (ofInt 0))) k (cur.getD k [])).getD c (ofInt 0))) := by
      unfold gjStep
      rw [zipIdx_map_getD cur _ [] [] i.val (by rw [hlenR]; exact i.isLt)]
      by_cases hik : i.val = k
      · simp only [hik, ↓reduceIte]
      · simp only [hik, ↓reduceIte]
        unfold clearRow
        rw [zipIdx_map_getD (cur.getD i.val []) _ (ofInt 0) (ofInt 0) c (by rw [hlenC i.val i.isLt]; exact hc)]
    intro i j
    constructor
    · rw [hget_gj i j.val (by omega), hEA' i j]
      by_cases hik : i = kf
      · subst hik
        have hval : kf.val = k := rfl
        simp only [hval, ↓reduceIte, hget_piv j.val (by omega)]
        by_cases hjk : j.val < k
        · rw [if_pos hjk]
          have hz : (E * A) kf j = 0 := by
            rw [hcol kf j hjk, if_neg (fun h => by have := congrArg Fin.val h; change k = j.val at this; omega)]
          have h0 : p⁻¹ * (E * A) kf j = 0 := by rw [hz, mul_zero]
          rw [h0]
          have hkj := (hAB kf j).1
          rw [hz] at hkj
          exact hkj
        · rw [if_neg hjk]
          have h1 := mul_holds (hAB kf j).1 hinvP
          rw [mul_comm ((E * A) kf j) p⁻¹] at h1
          exact h1
      · have hval : i.val ≠ k := fun h => hik (Fin.ext h)
        simp only [hik, hval, ↓reduceIte]
        by_cases hjk : j.val < k
        · rw [if_pos hjk]
          have hz : (E * A) kf j = 0 := by
            rw [hcol kf j hjk, if_neg (fun h => by have := congrArg Fin.val h; change k = j.val at this; omega)]
          rw [hz, mul_zero, mul_zero, sub_zero]
          exact (hAB i j).1
        · rw [if_neg hjk, hget_piv j.val (by omega), if_neg hjk]
          have h1 := mul_holds (hAB kf j).1 hinvP
          rw [mul_comm] at h1
          exact sub_holds (hAB i j).1 (mul_holds (hAB i kf).1 h1)
    · rw [hget_gj i (n + j.val) (by omega)]
      have hnotk : ¬ (n + j.val < k) := by omega
      simp only [E', hnotk, ↓reduceIte]
      by_cases hik : i = kf
      · subst hik
        have hval : kf.val = k := rfl
        simp only [hval, ↓reduceIte, hget_piv (n + j.val) (by omega), hnotk]
        have h1 := mul_holds (hAB kf j).2 hinvP
        rw [mul_comm (E kf j) p⁻¹] at h1
        exact h1
      · have hval : i.val ≠ k := fun h => hik (Fin.ext h)
        simp only [hik, hval, ↓reduceIte, hget_piv (n + j.val) (by omega), hnotk]
        have h1 := mul_holds (hAB kf j).2 hinvP
        rw [mul_comm] at h1
        exact sub_holds (hAB i j).2 (mul_holds (hAB i kf).1 h1)
  · -- First k+1 columns of E' * A are identity
    intro i j hj
    rw [hEA' i j]
    by_cases hjk : j.val < k
    · have hkf : (E * A) kf j = 0 := by
        rw [hcol kf j hjk, if_neg (fun h => by have := congrArg Fin.val h; change k = j.val at this; omega)]
      rw [hkf, mul_zero, mul_zero, sub_zero]
      by_cases hik : i = kf
      · subst hik
        rw [if_pos rfl, if_neg (fun h => by have := congrArg Fin.val h; change k = j.val at this; omega)]
      · rw [if_neg hik]; exact hcol i j hjk
    · have hjeq : j = kf := Fin.ext (by change j.val = k; omega)
      subst hjeq
      by_cases hik : i = kf
      · subst hik; rw [if_pos rfl, if_pos rfl]; exact inv_mul_cancel₀ hp_ne
      · rw [if_neg hik, if_neg hik]
        have h1 : p⁻¹ * (E * A) kf kf = 1 := inv_mul_cancel₀ hp_ne
        rw [h1, mul_one, sub_self]
  · unfold gjStep zipIdx; simp [hlenR]
  · intro i hi
    unfold gjStep
    rw [zipIdx_map_getD cur _ [] [] i (by rw [hlenR]; exact hi)]
    dsimp only
    by_cases hik : i = k
    · rw [if_pos hik]; unfold scaleTail zipIdx; simp [hlenC k hk]
      exact hlenC k hk
    · rw [if_neg hik]; unfold clearRow zipIdx; simp [hlenC i hi]
      exact hlenC i hi

theorem inverseBlock_holds {n : ℕ} (box : List (List Enclosure))
    (hlenR : box.length = n) (hlenC : ∀ i < n, (box.getD i []).length = n)
    (A Ainv : Matrix (Fin n) (Fin n) ℝ)
    (hA : rectEntryIn box A) (hinv : A * Ainv = 1)
    (hpiv : gjPivotsOk n box = true) :
    rectEntryIn (inverseBlock box) Ainv ∧
      (inverseBlock box).length = n ∧
      (∀ i < n, ((inverseBlock box).getD i []).length = n) := by
  let aug0 := box.mapIdx fun i row =>
    row ++ (List.range n).map fun j => if i = j then ofInt 1 else ofInt 0
  have haug0_R : aug0.length = n := by simp [aug0, hlenR]
  have haug0_C : ∀ i < n, (aug0.getD i []).length = 2 * n := by
    intro i hi
    have hrow := list_getElem?_eq_some_getD box [] i (by omega)
    have hget : aug0.getD i [] = box.getD i [] ++
        (List.range n).map fun j => if i = j then ofInt 1 else ofInt 0 := by
      simp [aug0, List.getD_eq_getElem?_getD, hlenR, hi, hrow]
    rw [hget, List.length_append, hlenC i hi, List.length_map, List.length_range, two_mul]
  have haug0_holds : ∀ i : Fin n, ∀ j : Fin n,
      ((aug0.getD i.val []).getD j.val (ofInt 0)).holds (((1 : Matrix (Fin n) (Fin n) ℝ) * A) i j) ∧
      ((aug0.getD i.val []).getD (n + j.val) (ofInt 0)).holds ((1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
    intro i j
    have hrow : box[i.val]? = some (box.getD i.val []) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hri : aug0.getD i.val [] = box.getD i.val [] ++
        (List.range n).map fun c => if i.val = c then ofInt 1 else ofInt 0 := by
      simp [aug0, List.getD_eq_getElem?_getD, hlenR, i.isLt, hrow]
    rw [hri, Matrix.one_mul]
    constructor
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlenC i.val i.isLt]; exact j.isLt)]
      simpa [List.getD_eq_getElem?_getD] using hA i j
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlenC i.val i.isLt]; omega)]
      simp only [hlenC i.val i.isLt, Nat.add_sub_cancel_left, List.getElem?_map,
        List.getElem?_range j.isLt, Option.map_some, Option.getD_some, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simpa using ofInt_holds 1
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simpa [hij, hne] using ofInt_holds 0
  have hgo : ∀ (rem : ℕ) (hrem : rem ≤ n) (cur : List (List Enclosure))
      (E : Matrix (Fin n) (Fin n) ℝ),
      cur.length = n → (∀ i < n, (cur.getD i []).length = 2 * n) →
      (∀ i j : Fin n, ((cur.getD i.val []).getD j.val (ofInt 0)).holds ((E * A) i j) ∧
        ((cur.getD i.val []).getD (n + j.val) (ofInt 0)).holds (E i j)) →
      (∀ i j : Fin n, j.val < n - rem → (E * A) i j = if i = j then 1 else 0) →
      gjPivotsOk.go n rem cur = true →
      ∃ E' : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j : Fin n,
          (((gjAll.go n rem cur).getD i.val []).getD (n + j.val) (ofInt 0)).holds (E' i j)) ∧
        E' * A = 1 ∧ (gjAll.go n rem cur).length = n ∧
        (∀ i < n, ((gjAll.go n rem cur).getD i []).length = 2 * n) := by
    intro rem
    induction rem with
    | zero =>
      intro _ cur E hR hC hholds hcol _
      refine ⟨E, fun i j => (hholds i j).2, ?_, hR, hC⟩
      ext i j
      simpa [Matrix.one_apply] using hcol i j (by omega)
    | succ rem ih =>
      intro hrem cur E hR hC hholds hcol hok
      simp only [gjPivotsOk.go, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hidx : n - (rem + 1) < n := by omega
      obtain ⟨E1, hholds1, hcol1, hR1, hC1⟩ :=
        gjStep_holds (n - (rem + 1)) hidx cur hR hC A Ainv E hholds hcol hok.1
      have hcol1' : ∀ i j : Fin n, j.val < n - rem → (E1 * A) i j = if i = j then 1 else 0 := by
        intro i j hj; exact hcol1 i j (by omega)
      exact ih (by omega) (gjStep (n - (rem + 1)) cur) E1 hR1 hC1 hholds1 hcol1' hok.2
  obtain ⟨E', hE'_holds, hE'A, hlen_out, hlen_outC⟩ :=
    hgo n le_rfl aug0 1 haug0_R haug0_C haug0_holds (fun _ _ h => by omega) hpiv
  have hE'_eq : E' = Ainv := by
    calc E' = E' * 1 := (Matrix.mul_one E').symm
    _ = E' * (A * Ainv) := by rw [hinv]
    _ = (E' * A) * Ainv := (Matrix.mul_assoc E' A Ainv).symm
    _ = 1 * Ainv := by rw [hE'A]
    _ = Ainv := Matrix.one_mul Ainv
  subst hE'_eq
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold inverseBlock gjAll
    rw [hlenR, list_map_getD (fun row => row.drop n) _ [] [] i.val (by rw [hlen_out]; exact i.isLt)]
    have hdrop : (((gjAll.go n n aug0).getD i.val []).drop n).getD j.val (ofInt 0) =
        ((gjAll.go n n aug0).getD i.val []).getD (n + j.val) (ofInt 0) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hdrop]
    exact hE'_holds i j
  · unfold inverseBlock gjAll
    rw [hlenR, List.length_map]
    exact hlen_out
  · intro i hi
    unfold inverseBlock gjAll
    rw [hlenR, list_map_getD (fun row => row.drop n) _ [] [] i (by rw [hlen_out]; exact hi),
      List.length_drop, hlen_outC i hi]
    omega

private lemma shiftIdentity_length (s : ℤ) (rows : List (List Enclosure)) :
    (shiftIdentity s rows).length = rows.length := by
  unfold shiftIdentity zipIdx; simp

private lemma shiftIdentity_row_length (s : ℤ) (rows : List (List Enclosure)) (i : ℕ)
    (hi : i < rows.length) :
    ((shiftIdentity s rows).getD i []).length = (rows.getD i []).length := by
  unfold shiftIdentity
  rw [zipIdx_map_getD rows _ [] [] i hi]
  unfold zipIdx; simp

theorem resolventMinus_holds_full :
    rectEntryIn resolventPack.minusB realInvMinus ∧
      resolventPack.minusB.length = 20 ∧
      (∀ i < 20, (resolventPack.minusB.getD i []).length = 20) := by
  have hlenR : resolventPack.minusA.length = 20 := by
    change (shiftIdentity (-1) certRMat).length = 20
    rw [shiftIdentity_length, certRMat_length]
  have hlenC : ∀ i < 20, (resolventPack.minusA.getD i []).length = 20 := by
    intro i hi
    change ((shiftIdentity (-1) certRMat).getD i []).length = 20
    rw [shiftIdentity_row_length (-1) certRMat i (by rw [certRMat_length]; exact hi),
      certRMat_row_length i hi]
  exact inverseBlock_holds resolventPack.minusA hlenR hlenC
    ((1 : Matrix (Fin 20) (Fin 20) ℝ) - realR) realInvMinus
    (fun i j => by simpa [shiftedBox] using shiftedBox_holds true i j)
    realInvMinus_spec.1 resolvent_pivots_ok.1

theorem resolventPlus_holds_full :
    rectEntryIn resolventPack.plusB realInvPlus ∧
      resolventPack.plusB.length = 20 ∧
      (∀ i < 20, (resolventPack.plusB.getD i []).length = 20) := by
  have hlenR : resolventPack.plusA.length = 20 := by
    change (shiftIdentity 1 certRMat).length = 20
    rw [shiftIdentity_length, certRMat_length]
  have hlenC : ∀ i < 20, (resolventPack.plusA.getD i []).length = 20 := by
    intro i hi
    change ((shiftIdentity 1 certRMat).getD i []).length = 20
    rw [shiftIdentity_row_length 1 certRMat i (by rw [certRMat_length]; exact hi),
      certRMat_row_length i hi]
  exact inverseBlock_holds resolventPack.plusA hlenR hlenC
    ((1 : Matrix (Fin 20) (Fin 20) ℝ) + realR) realInvPlus
    (fun i j => by simpa [shiftedBox] using shiftedBox_holds false i j)
    realInvPlus_spec.1 resolvent_pivots_ok.2

theorem resolventMinus_holds : rectEntryIn resolventPack.minusB realInvMinus :=
  resolventMinus_holds_full.1

theorem resolventPlus_holds : rectEntryIn resolventPack.plusB realInvPlus :=
  resolventPlus_holds_full.1

/-! ### 8. Exact real interpolation matrices `realA1`, `realA2` and `a1Matrix`, `a2Matrix` soundness -/

noncomputable def realUp : Matrix (Fin 20) (Fin 8) ℝ :=
  realInvMinus * (realYf + realR0 * (realGamma2 + realGamma1))

noncomputable def realUm : Matrix (Fin 20) (Fin 8) ℝ :=
  realInvPlus * (realYf + realR0 * (realGamma2 - realGamma1))

noncomputable def realA1f : Matrix (Fin 20) (Fin 8) ℝ := (1 / 2 : ℝ) • (realUp + realUm)
noncomputable def realA2f : Matrix (Fin 20) (Fin 8) ℝ := (1 / 2 : ℝ) • (realUp - realUm)

noncomputable def realA1 : Matrix (Fin 23) (Fin 8) ℝ := fun i j =>
  if h0 : i.val < 2 then realGamma1 ⟨i.val, by omega⟩ j
  else if h1 : i.val < 22 then realA1f ⟨i.val - 2, by omega⟩ j
  else realGamma1 ⟨2, by decide⟩ j

noncomputable def realA2 : Matrix (Fin 23) (Fin 8) ℝ := fun i j =>
  if h0 : i.val < 2 then realGamma2 ⟨i.val, by omega⟩ j
  else if h1 : i.val < 22 then realA2f ⟨i.val - 2, by omega⟩ j
  else realGamma2 ⟨2, by decide⟩ j

/-! Basic matrix-enclosure combinators matching `CertR`. -/

private lemma rect_dotAcc_holds {k : ℕ} (ys : ℕ → Enclosure) (ysR : Fin k → ℝ)
    (hys : ∀ i : Fin k, (ys i.val).holds (ysR i)) :
    ∀ (xs : List Enclosure) (xsR : ℕ → ℝ) (start : ℕ) (acc : Enclosure) (accR : ℝ),
      start + xs.length = k →
      acc.holds accR →
      (∀ t (ht : t < xs.length), (xs.getD t (ofInt 0)).holds (xsR (start + t))) →
      (dotAcc ys acc start xs).holds
        (accR + ∑ i : Fin k, if start ≤ i.val then xsR i.val * ysR i else 0) := by
  intro xs
  induction xs with
  | nil =>
    intro xsR start acc accR hlen hacc _
    simp only [List.length_nil, add_zero] at hlen
    have hzero : ∀ i : Fin k, ¬ (start ≤ i.val) := fun i => by omega
    simp [dotAcc, hzero, hacc]
  | cons x xs ih =>
    intro xsR start acc accR hlen hacc hxs
    simp only [List.length_cons] at hlen
    have hx : x.holds (xsR start) := by simpa using hxs 0 (Nat.zero_lt_succ _)
    have hy : (ys start).holds (ysR ⟨start, by omega⟩) := hys ⟨start, by omega⟩
    have hacc' : (acc.add (x.mul (ys start))).holds (accR + xsR start * ysR ⟨start, by omega⟩) :=
      add_holds hacc (mul_holds hx hy)
    have hxs' : ∀ t (ht : t < xs.length), (xs.getD t (ofInt 0)).holds (xsR (start + 1 + t)) := by
      intro t ht
      have h := hxs (t + 1) (Nat.succ_lt_succ ht)
      simpa [add_assoc, add_comm, add_left_comm] using h
    have hrec := ih xsR (start + 1) (acc.add (x.mul (ys start)))
      (accR + xsR start * ysR ⟨start, by omega⟩) (by omega) hacc' hxs'
    unfold dotAcc
    convert hrec using 1
    rw [add_assoc]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨start, by omega⟩ : Fin k))]
    simp only [le_refl, ↓reduceIte]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨start, by omega⟩ : Fin k))]
    have hnot : ¬ (start + 1 ≤ start) := by omega
    simp only [hnot, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i.val ≠ start := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    by_cases hle : start ≤ i.val
    · have hle' : start + 1 ≤ i.val := by omega
      simp [hle, hle']
    · have hle' : ¬ (start + 1 ≤ i.val) := by omega
      simp [hle, hle']

theorem rect_matMul_holds {m k n : ℕ} (a b : List (List Enclosure))
    (haR : a.length = m) (haC : ∀ i < m, (a.getD i []).length = k)
    (hb0 : (b.getD 0 []).length = n)
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (hA : rectEntryIn a A) (hB : rectEntryIn b B) :
    rectEntryIn (matMul a b) (A * B) := by
  intro i j
  unfold matMul
  dsimp only
  have h1 := list_map_getD (fun row => (List.range (b.getD 0 []).length).map fun c =>
      dotAcc (fun r => (b.getD r []).getD c (ofInt 0)) (ofInt 0) 0 row) a [] [] i.val
    (by rw [haR]; exact i.isLt)
  have h2 := list_map_getD (fun c =>
      dotAcc (fun r => (b.getD r []).getD c (ofInt 0)) (ofInt 0) 0 (a.getD i.val []))
    (List.range (b.getD 0 []).length) 0 (ofInt 0) j.val
    (by rw [List.length_range, hb0]; exact j.isLt)
  have hrange_get : (List.range (b.getD 0 []).length).getD j.val 0 = j.val := by
    have hjlt : j.val < (b.getD 0 []).length := by rw [hb0]; exact j.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_range hjlt]; rfl
  rw [h1, h2, hrange_get]
  have hdot := rect_dotAcc_holds (k := k) (fun r => (b.getD r []).getD j.val (ofInt 0))
    (fun r => B r j) (fun r => hB r j) (a.getD i.val [])
    (fun r => if hr : r < k then A i ⟨r, hr⟩ else 0) 0 (ofInt 0) 0
    (by rw [zero_add]; exact haC i.val i.isLt) (by simpa using ofInt_holds 0)
    (fun t ht => by
      have ht' : t < k := by rw [haC i.val i.isLt] at ht; exact ht
      simpa [ht'] using hA i ⟨t, ht'⟩)
  convert hdot using 1
  rw [zero_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => by simp [r.isLt]

theorem matAdd_holds {m n : ℕ} (a b : List (List Enclosure))
    (haR : a.length = m) (haC : ∀ i < m, (a.getD i []).length = n)
    (A B : Matrix (Fin m) (Fin n) ℝ) (hA : rectEntryIn a A) (hB : rectEntryIn b B) :
    rectEntryIn (matAdd a b) (A + B) := by
  intro i j
  unfold matAdd entrywise
  rw [zipIdx_map_getD a _ [] [] i.val (by rw [haR]; exact i.isLt),
    zipIdx_map_getD (a.getD i.val []) _ (ofInt 0) (ofInt 0) j.val (by rw [haC i.val i.isLt]; exact j.isLt)]
  exact add_holds (hA i j) (hB i j)

theorem matSub_holds {m n : ℕ} (a b : List (List Enclosure))
    (haR : a.length = m) (haC : ∀ i < m, (a.getD i []).length = n)
    (A B : Matrix (Fin m) (Fin n) ℝ) (hA : rectEntryIn a A) (hB : rectEntryIn b B) :
    rectEntryIn (matSub a b) (A - B) := by
  intro i j
  unfold matSub entrywise
  rw [zipIdx_map_getD a _ [] [] i.val (by rw [haR]; exact i.isLt),
    zipIdx_map_getD (a.getD i.val []) _ (ofInt 0) (ofInt 0) j.val (by rw [haC i.val i.isLt]; exact j.isLt)]
  exact sub_holds (hA i j) (hB i j)

theorem half_holds {m n : ℕ} (a : List (List Enclosure))
    (haR : a.length = m) (haC : ∀ i < m, (a.getD i []).length = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : rectEntryIn a A) :
    rectEntryIn (half a) ((1 / 2 : ℝ) • A) := by
  intro i j
  unfold half
  have h1 := list_map_getD (fun row => row.map fun x => x.mul (ofRat 1 2 (by decide))) a [] [] i.val
    (by rw [haR]; exact i.isLt)
  have h2 := list_map_getD (fun x => x.mul (ofRat 1 2 (by decide))) (a.getD i.val []) (ofInt 0) (ofInt 0) j.val
    (by rw [haC i.val i.isLt]; exact j.isLt)
  rw [h1, h2, Matrix.smul_apply, smul_eq_mul]
  simpa [mul_comm] using mul_holds (hA i j) (ofRat_holds 1 2 (by decide))

private lemma gamma1_holds : rectEntryIn gamma1 realGamma1 := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [gamma1, gammaRow, realGamma1, setAt, zipIdx, minorantC0, minorantC1,
      Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, Fin.isValue,
      List.range, List.range.loop, List.map, List.zip, List.zipWith, List.length,
      List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte, Nat.reduceEqDiff,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg, Rat.cast_intCast] <;>
    first
    | simpa using ofInt_holds 0
    | simpa using ofRat_holds 11 25 (by decide)
    | simpa using ofRat_holds (-3) 500 (by decide)

private lemma gamma2_holds : rectEntryIn gamma2 realGamma2 := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [gamma2, gammaRow, realGamma2, setAt, zipIdx, minorantC0, minorantC2,
      Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, Fin.isValue,
      List.range, List.range.loop, List.map, List.zip, List.zipWith, List.length,
      List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte, Nat.reduceEqDiff,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg, Rat.cast_intCast] <;>
    first
    | simpa using ofInt_holds 0
    | simpa using ofRat_holds 11 25 (by decide)
    | simpa using ofRat_holds 3 500 (by decide)

private lemma matrixR0_eq_flatMap_gen (pi : Enclosure) (qds : List (ℕ × Enclosure × Enclosure))
    (fixed : List (List CEnclosure)) (vcol : List CEnclosure) :
    matrixR0 pi qds fixed vcol =
      fNodes.flatMap fun n =>
        let specs : List (List CEnclosure × Enclosure) :=
          [(fixed.getD 0 [], hLarge), (fixed.getD 1 [], hLarge), (vcol, hSmall)]
        let p : List Enclosure × List Enclosure :=
          (specs.map (fun spec => (applyColumn pi (lookupQD qds n).2 (divOr (ofInt 1) (lookupQD qds n).1) n spec.2 hLarge spec.1).1),
           specs.map (fun spec => (applyColumn pi (lookupQD qds n).2 (divOr (ofInt 1) (lookupQD qds n).1) n spec.2 hLarge spec.1).2))
        [p.1, p.2] := by
  unfold matrixR0
  rw [foldl_append_pair (fun n =>
    let qd := lookupQD qds n
    let qInv := divOr (ofInt 1) qd.1
    let specs : List (List CEnclosure × Enclosure) :=
      [(fixed.getD 0 [], hLarge), (fixed.getD 1 [], hLarge), (vcol, hSmall)]
    specs.foldl (fun (rc, rd) spec =>
      let e := applyColumn pi qd.2 qInv n spec.2 hLarge spec.1
      (rc ++ [e.1], rd ++ [e.2])) ([], [])) fNodes [], List.nil_append]
  refine congrArg (List.flatMap · fNodes) (funext fun n => ?_)
  have h := foldl_append_cols
    (fun spec : List CEnclosure × Enclosure =>
      applyColumn pi (lookupQD qds n).2 (divOr (ofInt 1) (lookupQD qds n).1)
        n spec.2 hLarge spec.1)
    [(fixed.getD 0 [], hLarge), (fixed.getD 1 [], hLarge), (vcol, hSmall)] [] []
  rw [h]
  rfl

private lemma certR0_holds :
    rectEntryIn (matrixR0 piTight certQds
      ((allColumns piTight coeffList certKappa).take 2) (vColumn coeffList)) realR0 := by
  have hready := certR_ready
  simp only [certRReady, Bool.and_eq_true] at hready
  have hf_ready := List.all_eq_true.mp hready.1
  have htake0 : ((allColumns piTight coeffList certKappa).take 2).getD 0 [] =
      (allColumns piTight coeffList certKappa).getD 0 [] := by
    simp [List.getD_eq_getElem?_getD]
  have htake1 : ((allColumns piTight coeffList certKappa).take 2).getD 1 [] =
      (allColumns piTight coeffList certKappa).getD 1 [] := by
    simp [List.getD_eq_getElem?_getD]
  intro i j
  let k : Fin 10 := ⟨i.val / 2, by omega⟩
  have hqd := lookupQD_holds (fNodeAt_mem_shellResidues k)
  have hm : fNodeAt k ∈ fNodes := fNodeAt_mem_fNodes k
  have hrH : applyColumnReady (fNodeAt k) hLarge hLarge = true :=
    (Bool.and_eq_true _ _ |>.mp (hf_ready _ hm)).1
  have hrh : applyColumnReady (fNodeAt k) hSmall hLarge = true :=
    (Bool.and_eq_true _ _ |>.mp (hf_ready _ hm)).2
  rw [matrixR0_eq_flatMap_gen]
  have hlt : i.val < 2 * fNodes.length := by
    have : fNodes.length = 10 := by decide
    have := i.isLt
    omega
  rw [flatMap_pair_getD _ 1 [] fNodes i.val hlt]
  unfold realR0
  have hap0 := applyColumn_holds _ _ hLarge hLarge (fNodeAt k) hqd.2.1 hqd.1 hqd.2.2
    hLarge_holds hLarge_holds _ _ (allColumns_holds ⟨0, by decide⟩) hrH
  have hap1 := applyColumn_holds _ _ hLarge hLarge (fNodeAt k) hqd.2.1 hqd.1 hqd.2.2
    hLarge_holds hLarge_holds _ _ (allColumns_holds ⟨1, by decide⟩) hrH
  have hap2 := applyColumn_holds _ _ hSmall hLarge (fNodeAt k) hqd.2.1 hqd.1 hqd.2.2
    hSmall_holds hLarge_holds _ _ vColumn_holds hrh
  dsimp only [fNodeAt] at hap0 hap1 hap2 ⊢
  fin_cases j
  · by_cases hev : i.val % 2 = 0
    · simp only [hev, ↓reduceIte, List.map_cons, List.map_nil, List.getD_cons_zero, htake0]
      exact hap0.1
    · simp only [hev, ↓reduceIte, List.map_cons, List.map_nil, List.getD_cons_zero, htake0]
      exact hap0.2
  · by_cases hev : i.val % 2 = 0
    · simp only [hev, ↓reduceIte, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, htake1]
      exact hap1.1
    · simp only [hev, ↓reduceIte, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, htake1]
      exact hap1.2
  · by_cases hev : i.val % 2 = 0
    · simp only [hev, ↓reduceIte, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
      exact hap2.1
    · simp only [hev, ↓reduceIte, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
      exact hap2.2

private lemma setAt_length {α : Type} (xs : List α) (i : ℕ) (a : α) :
    (setAt xs i a).length = xs.length := by
  unfold setAt zipIdx; simp

private lemma setAt_getD {α : Type} (xs : List α) (i j : ℕ) (a d : α) (hj : j < xs.length) :
    (setAt xs i a).getD j d = if j = i then a else xs.getD j d := by
  unfold setAt
  rw [zipIdx_map_getD xs _ d d j hj]

private lemma setMat_length (rows : List (List Enclosure)) (i j : ℕ) (a : Enclosure) :
    (setMat rows i j a).length = rows.length :=
  setAt_length _ _ _

private lemma setMat_row_length (rows : List (List Enclosure)) (r c k : ℕ) (a : Enclosure)
    (hr : ∀ i < rows.length, (rows.getD i []).length = c) (i : ℕ) (hi : i < rows.length) :
    ((setMat rows r k a).getD i []).length = c := by
  unfold setMat
  rw [setAt_getD rows r i _ [] hi]
  by_cases h : i = r
  · rw [if_pos h, setAt_length]; exact hr r (h ▸ hi)
  · rw [if_neg h]; exact hr i hi

private lemma setMat_getD (rows : List (List Enclosure)) (r c i j : ℕ) (a : Enclosure)
    (hi : i < rows.length) (hj : j < (rows.getD i []).length) :
    ((setMat rows r c a).getD i []).getD j (ofInt 0) =
      if i = r ∧ j = c then a else (rows.getD i []).getD j (ofInt 0) := by
  unfold setMat
  rw [setAt_getD rows r i _ [] hi]
  by_cases hir : i = r
  · subst hir
    simp only [↓reduceIte, true_and]
    rw [setAt_getD (rows.getD i []) c j a (ofInt 0) hj]
  · simp [hir]

private lemma yfStep_spec (m : List (List Enclosure)) (pos : ℕ) (f0 f1 f2 : Enclosure)
    (hR : m.length = 20) (hC : ∀ i < 20, (m.getD i []).length = 8)
    (i : Fin 20) (j : Fin 8) :
    let m1 := setMat m (2 * pos) (2 * pos) f0
    let m2 := setMat m1 (2 * pos + 1) (2 * pos) f1
    let m3 := setMat m2 (2 * pos + 1) (2 * pos + 1) f2
    m3.length = 20 ∧ (∀ k < 20, (m3.getD k []).length = 8) ∧
    ((m3.getD i.val []).getD j.val (ofInt 0)) =
      if i.val = 2 * pos + 1 ∧ j.val = 2 * pos + 1 then f2
      else if i.val = 2 * pos + 1 ∧ j.val = 2 * pos then f1
      else if i.val = 2 * pos ∧ j.val = 2 * pos then f0
      else (m.getD i.val []).getD j.val (ofInt 0) := by
  have h1R : (setMat m (2 * pos) (2 * pos) f0).length = 20 := by rw [setMat_length, hR]
  have h1C : ∀ k < 20, ((setMat m (2 * pos) (2 * pos) f0).getD k []).length = 8 :=
    fun k hk => setMat_row_length m (2 * pos) 8 (2 * pos) f0 (by rw [hR]; exact hC) k (by rw [hR]; exact hk)
  have h2R : (setMat (setMat m (2 * pos) (2 * pos) f0) (2 * pos + 1) (2 * pos) f1).length = 20 := by
    rw [setMat_length, h1R]
  have h2C : ∀ k < 20, ((setMat (setMat m (2 * pos) (2 * pos) f0) (2 * pos + 1) (2 * pos) f1).getD k []).length = 8 :=
    fun k hk => setMat_row_length _ (2 * pos + 1) 8 (2 * pos) f1 (by rw [h1R]; exact h1C) k (by rw [h1R]; exact hk)
  refine ⟨by rw [setMat_length, h2R],
    fun k hk => setMat_row_length _ (2 * pos + 1) 8 (2 * pos + 1) f2 (by rw [h2R]; exact h2C) k (by rw [h2R]; exact hk), ?_⟩
  rw [setMat_getD _ _ _ i.val j.val _ (by rw [h2R]; exact i.isLt) (by rw [h2C i.val i.isLt]; exact j.isLt)]
  by_cases h3 : i.val = 2 * pos + 1 ∧ j.val = 2 * pos + 1
  · rw [if_pos h3, if_pos h3]
  · rw [if_neg h3, if_neg h3]
    rw [setMat_getD _ _ _ i.val j.val _ (by rw [h1R]; exact i.isLt) (by rw [h1C i.val i.isLt]; exact j.isLt)]
    by_cases h2 : i.val = 2 * pos + 1 ∧ j.val = 2 * pos
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]
      rw [setMat_getD _ _ _ i.val j.val _ (by rw [hR]; exact i.isLt) (by rw [hC i.val i.isLt]; exact j.isLt)]

private lemma certYf_holds : rectEntryIn (yfBlock piTight certQds) realYf := by
  have hready := certR_ready
  simp only [certRReady, Bool.and_eq_true] at hready
  have hy_ready := hready.2
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hy_ready
  have hq1 := lookupQD_holds (by decide : (1 : ℕ) ∈ shellResidues)
  have heta : (ofRat 1 5 (by decide)).holds (minorantEta : ℝ) := by
    unfold minorantEta; simpa using ofRat_holds 1 5 (by decide)
  have hfac (pos : Fin 4) :
      let n := fNodeAt ⟨pos.val, by omega⟩
      let qd := lookupQD certQds n
      let fac := (divOr (lookupQD certQds 1).1 qd.1).mul
        (expEnc ((piTight.mul (ofRat 1 5 (by decide))).mul (ofInt (n : ℤ))))
      fac.holds ((minorantQN 1 / minorantQN n) * Real.exp (Real.pi * (minorantEta : ℝ) * n)) ∧
      (fac.mul ((piTight.mul (ofRat 1 5 (by decide))).sub qd.2)).holds
        (((minorantQN 1 / minorantQN n) * Real.exp (Real.pi * (minorantEta : ℝ) * n)) *
          (Real.pi * (minorantEta : ℝ) - minorantDN n)) ∧
      fac.neg.holds (-((minorantQN 1 / minorantQN n) * Real.exp (Real.pi * (minorantEta : ℝ) * n))) := by
    let n := fNodeAt ⟨pos.val, by omega⟩
    have hqdn := lookupQD_holds (fNodeAt_mem_shellResidues ⟨pos.val, by omega⟩)
    have hdiv : (divOr (lookupQD certQds 1).1 (lookupQD certQds n).1).holds
        (minorantQN 1 / minorantQN n) := by
      unfold divOr
      have hpos : 0 < (lookupQD certQds n).1.lo := hqdn.2.2
      rw [dif_pos hpos]
      exact div_holds (Or.inl hpos) hq1.1 hqdn.1
    have harg_ok : (((piTight.mul (ofRat 1 5 (by decide))).mul (ofInt (n : ℤ))).hi.natAbs ≤ scale.natAbs * 2 ^ 8 ∧
        ((piTight.mul (ofRat 1 5 (by decide))).mul (ofInt (n : ℤ))).lo.natAbs ≤ scale.natAbs * 2 ^ 8) := by
      fin_cases pos
      · exact hy_ready.1
      · exact hy_ready.2.1
      · exact hy_ready.2.2.1
      · exact hy_ready.2.2.2
    have hexp : (expEnc ((piTight.mul (ofRat 1 5 (by decide))).mul (ofInt (n : ℤ)))).holds
        (Real.exp (Real.pi * (minorantEta : ℝ) * n)) :=
      expEnc_holds (mul_holds (mul_holds piTight_holds heta) (ofInt_holds (n : ℤ)))
        harg_ok.1 harg_ok.2
    have hf := mul_holds hdiv hexp
    exact ⟨hf, mul_holds hf (sub_holds (mul_holds piTight_holds heta) hqdn.2.1), neg_holds hf⟩
  have hzeros_R : (zeros 20 8).length = 20 := by simp [zeros]
  have hzeros_C : ∀ i < 20, ((zeros 20 8).getD i []).length = 8 := by
    intro i hi
    unfold zeros
    rw [list_map_getD _ (List.range 20) 0 [] i (by simpa using hi)]
    simp
  have hzeros_get : ∀ i < 20, ∀ j < 8, ((zeros 20 8).getD i []).getD j (ofInt 0) = ofInt 0 := by
    intro i hi j hj
    unfold zeros
    rw [list_map_getD _ (List.range 20) 0 [] i (by simpa using hi),
      list_map_getD _ (List.range 8) 0 (ofInt 0) j (by simpa using hj)]
  intro i j
  unfold yfBlock
  simp only [List.foldl_cons, List.foldl_nil]
  let facOf (n : ℕ) := (divOr (lookupQD certQds 1).1 (lookupQD certQds n).1).mul
    (expEnc ((piTight.mul (ofRat 1 5 (by decide))).mul (ofInt (n : ℤ))))
  let dOf (n : ℕ) := (facOf n).mul ((piTight.mul (ofRat 1 5 (by decide))).sub (lookupQD certQds n).2)
  have s0 := yfStep_spec (zeros 20 8) 0 (facOf 1) (dOf 1) (facOf 1).neg hzeros_R hzeros_C i j
  have s1 := yfStep_spec _ 1 (facOf 3) (dOf 3) (facOf 3).neg s0.1 s0.2.1 i j
  have s2 := yfStep_spec _ 2 (facOf 4) (dOf 4) (facOf 4).neg s1.1 s1.2.1 i j
  have s3 := yfStep_spec _ 3 (facOf 7) (dOf 7) (facOf 7).neg s2.1 s2.2.1 i j
  change (((setMat (setMat (setMat _ (2 * 3) (2 * 3) (facOf 7)) (2 * 3 + 1) (2 * 3) (dOf 7))
    (2 * 3 + 1) (2 * 3 + 1) (facOf 7).neg).getD i.val []).getD j.val (ofInt 0)).holds (realYf i j)
  rw [s3.2.2, s2.2.2, s1.2.2, s0.2.2, hzeros_get i.val i.isLt j.val j.isLt]
  have h0 := hfac 0; have h1 := hfac 1; have h2 := hfac 2; have h3 := hfac 3
  dsimp only [fNodeAt, fNodes] at h0 h1 h2 h3
  by_cases c1 : i.val = 2 * 3 + 1 ∧ j.val = 2 * 3 + 1
  · rw [if_pos c1]; rcases c1 with ⟨hi, hj⟩; unfold realYf; simp [hi, hj, fNodeAt, fNodes]; exact h3.2.2
  rw [if_neg c1]
  by_cases c2 : i.val = 2 * 3 + 1 ∧ j.val = 2 * 3
  · rw [if_pos c2]; rcases c2 with ⟨hi, hj⟩; unfold realYf; simp [hi, hj, fNodeAt, fNodes]; exact h3.2.1
  rw [if_neg c2]
  by_cases c3 : i.val = 2 * 3 ∧ j.val = 2 * 3
  · rw [if_pos c3]; rcases c3 with ⟨hi, hj⟩; unfold realYf; simp [hi, hj, fNodeAt, fNodes]; exact h3.1
  rw [if_neg c3]
  by_cases c4 : i.val = 2 * 2 + 1 ∧ j.val = 2 * 2 + 1
  · rw [if_pos c4]; rcases c4 with ⟨hi, hj⟩; unfold realYf; simp [hi, hj, fNodeAt, fNodes]; exact h2.2.2
  rw [if_neg c4]
  by_cases c5 : i.val = 2 * 2 + 1 ∧ j.val = 2 * 2
  · rw [if_pos c5]; rcases c5 with ⟨hi, hj⟩; unfold realYf; simp [hi, hj, fNodeAt, fNodes]; exact h2.2.1
  rw [if_neg c5]
  by_cases c6 : i.val = 2 * 2 ∧ j.val = 2 * 2
  · rw [if_pos c6]; rcases c6 with ⟨hi, hj⟩; unfold realYf; simp [hi, hj, fNodeAt, fNodes]; exact h2.1
  rw [if_neg c6]
  by_cases c7 : i.val = 2 * 1 + 1 ∧ j.val = 2 * 1 + 1
  · rw [if_pos c7]; rcases c7 with ⟨hi, hj⟩; unfold realYf; simp [hi, hj, fNodeAt, fNodes]; exact h1.2.2
  rw [if_neg c7]
  by_cases c8 : i.val = 2 * 1 + 1 ∧ j.val = 2 * 1
  · rw [if_pos c8]; rcases c8 with ⟨hi, hj⟩; unfold realYf; simp [hi, hj, fNodeAt, fNodes]; exact h1.2.1
  rw [if_neg c8]
  by_cases c9 : i.val = 2 * 1 ∧ j.val = 2 * 1
  · rw [if_pos c9]; rcases c9 with ⟨hi, hj⟩; unfold realYf; simp [hi, hj, fNodeAt, fNodes]; exact h1.1
  rw [if_neg c9]
  by_cases c10 : i.val = 2 * 0 + 1 ∧ j.val = 2 * 0 + 1
  · rw [if_pos c10]; rcases c10 with ⟨hi, hj⟩; unfold realYf; simp [hi, hj, fNodeAt, fNodes]; simpa [mul_one, facOf] using h0.2.2
  rw [if_neg c10]
  by_cases c11 : i.val = 2 * 0 + 1 ∧ j.val = 2 * 0
  · rw [if_pos c11]; rcases c11 with ⟨hi, hj⟩; unfold realYf; simp [hi, hj, fNodeAt, fNodes]; simpa [mul_one, dOf, facOf] using h0.2.1
  rw [if_neg c11]
  by_cases c12 : i.val = 2 * 0 ∧ j.val = 2 * 0
  · rw [if_pos c12]; rcases c12 with ⟨hi, hj⟩; unfold realYf; simp [hi, hj, fNodeAt, fNodes]; simpa [mul_one, facOf] using h0.1
  rw [if_neg c12]
  have hzero : realYf i j = 0 := by
    unfold realYf
    dsimp only
    split_ifs with hpos hev hje1 hje2 hje3
    · exfalso; have : i.val / 2 = 0 ∨ i.val / 2 = 1 ∨ i.val / 2 = 2 ∨ i.val / 2 = 3 := by omega
      rcases this with h | h | h | h
      · exact c12 ⟨by omega, by omega⟩
      · exact c9 ⟨by omega, by omega⟩
      · exact c6 ⟨by omega, by omega⟩
      · exact c3 ⟨by omega, by omega⟩
    · rfl
    · exfalso; have : i.val / 2 = 0 ∨ i.val / 2 = 1 ∨ i.val / 2 = 2 ∨ i.val / 2 = 3 := by omega
      rcases this with h | h | h | h
      · exact c11 ⟨by omega, by omega⟩
      · exact c8 ⟨by omega, by omega⟩
      · exact c5 ⟨by omega, by omega⟩
      · exact c2 ⟨by omega, by omega⟩
    · exfalso; have : i.val / 2 = 0 ∨ i.val / 2 = 1 ∨ i.val / 2 = 2 ∨ i.val / 2 = 3 := by omega
      rcases this with h | h | h | h
      · exact c10 ⟨by omega, by omega⟩
      · exact c7 ⟨by omega, by omega⟩
      · exact c4 ⟨by omega, by omega⟩
      · exact c1 ⟨by omega, by omega⟩
    · rfl
    · rfl
  rw [hzero]
  simpa using ofInt_holds 0

private lemma matMul_length {a b : List (List Enclosure)} : (matMul a b).length = a.length := by
  unfold matMul; simp

private lemma matMul_row_length (a b : List (List Enclosure)) (i : ℕ) (hi : i < a.length) :
    ((matMul a b).getD i []).length = (b.getD 0 []).length := by
  unfold matMul
  rw [list_map_getD _ a [] [] i hi]
  simp

private lemma matAdd_length (a b : List (List Enclosure)) : (matAdd a b).length = a.length := by
  unfold matAdd entrywise zipIdx; simp

private lemma matAdd_row_length (a b : List (List Enclosure)) (i : ℕ) (hi : i < a.length) :
    ((matAdd a b).getD i []).length = (a.getD i []).length := by
  unfold matAdd entrywise
  rw [zipIdx_map_getD a _ [] [] i hi]; unfold zipIdx; simp

private lemma matSub_length (a b : List (List Enclosure)) : (matSub a b).length = a.length := by
  unfold matSub entrywise zipIdx; simp

private lemma matSub_row_length (a b : List (List Enclosure)) (i : ℕ) (hi : i < a.length) :
    ((matSub a b).getD i []).length = (a.getD i []).length := by
  unfold matSub entrywise
  rw [zipIdx_map_getD a _ [] [] i hi]; unfold zipIdx; simp

private lemma fullA_holds (g rows : List (List Enclosure)) (hg : g.length = 3) (hr : rows.length = 20)
    (G : Matrix (Fin 3) (Fin 8) ℝ) (R : Matrix (Fin 20) (Fin 8) ℝ)
    (hG : rectEntryIn g G) (hR : rectEntryIn rows R) :
    rectEntryIn (fullA g rows) (fun (i : Fin 23) (j : Fin 8) =>
      if h0 : i.val < 2 then G ⟨i.val, by omega⟩ j
      else if h1 : i.val < 22 then R ⟨i.val - 2, by omega⟩ j
      else G ⟨2, by decide⟩ j) := by
  intro i j
  unfold fullA
  by_cases h0 : i.val < 2
  · simp only [h0, ↓reduceDIte]
    have hcase : i.val = 0 ∨ i.val = 1 := by omega
    rcases hcase with h | h
    · simpa [h] using hG ⟨0, by decide⟩ j
    · simpa [h] using hG ⟨1, by decide⟩ j
  · by_cases h1 : i.val < 22
    · simp only [h0, h1, ↓reduceDIte]
      have hget : (([g.getD 0 [], g.getD 1 []] ++ rows ++ [g.getD 2 []]).getD i.val []) =
          rows.getD (i.val - 2) [] := by
        rw [List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp; omega),
          List.getElem?_append_left (by simp [hr]; omega)]
        simp [List.getD_eq_getElem?_getD]
      rw [hget]
      exact hR ⟨i.val - 2, by omega⟩ j
    · have hi22 : i.val = 22 := by omega
      simp only [h0, h1, ↓reduceDIte, hi22]
      have hget : (([g.getD 0 [], g.getD 1 []] ++ rows ++ [g.getD 2 []]).getD 22 []) =
          g.getD 2 [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hr])]
        simp [hr]
      rw [hget]
      exact hG ⟨2, by decide⟩ j

private lemma interpolation_up_um_holds :
    let pi := piTight
    let cs := coeffList
    let kappa := certKappa
    let qds := certQds
    let cols := allColumns pi cs kappa
    let r := certRMat
    let r0 := matrixR0 pi qds (cols.take 2) (vColumn cs)
    let minusB := inverseBlock (shiftIdentity (-1) r)
    let plusB := inverseBlock (shiftIdentity 1 r)
    let yf := yfBlock pi qds
    let gp := matAdd gamma2 gamma1
    let gm := matSub gamma2 gamma1
    let up := matMul minusB (matAdd yf (matMul r0 gp))
    let um := matMul plusB (matAdd yf (matMul r0 gm))
    rectEntryIn up realUp ∧ rectEntryIn um realUm ∧
      up.length = 20 ∧ (∀ i < 20, (up.getD i []).length = 8) := by
  have hgp := matAdd_holds gamma2 gamma1 (by decide) (fun i hi => by interval_cases i <;> decide)
    realGamma2 realGamma1 gamma2_holds gamma1_holds
  have hgm := matSub_holds gamma2 gamma1 (by decide) (fun i hi => by interval_cases i <;> decide)
    realGamma2 realGamma1 gamma2_holds gamma1_holds
  have hr0_len : (matrixR0 piTight certQds ((allColumns piTight coeffList certKappa).take 2)
      (vColumn coeffList)).length = 20 := by
    rw [matrixR0_eq_flatMap_gen, flatMap_pair_length]; decide
  have hr0_C : ∀ i < 20, ((matrixR0 piTight certQds ((allColumns piTight coeffList certKappa).take 2)
      (vColumn coeffList)).getD i []).length = 3 := by
    intro i hi
    rw [matrixR0_eq_flatMap_gen]
    have h10 : fNodes.length = 10 := by decide
    rw [flatMap_pair_getD _ 1 [] fNodes i (by omega)]
    split_ifs <;> simp
  have hgp0 : ((matAdd gamma2 gamma1).getD 0 []).length = 8 := by
    rw [matAdd_row_length _ _ 0 (by decide)]; decide
  have hgm0 : ((matSub gamma2 gamma1).getD 0 []).length = 8 := by
    rw [matSub_row_length _ _ 0 (by decide)]; decide
  have hr0gp := rect_matMul_holds _ _ hr0_len hr0_C hgp0 realR0 (realGamma2 + realGamma1)
    certR0_holds hgp
  have hr0gm := rect_matMul_holds _ _ hr0_len hr0_C hgm0 realR0 (realGamma2 - realGamma1)
    certR0_holds hgm
  have hyf_R : (yfBlock piTight certQds).length = 20 := by
    unfold yfBlock; simp [List.foldl_cons, List.foldl_nil, setMat_length, zeros]
  have hyf_C : ∀ i < 20, ((yfBlock piTight certQds).getD i []).length = 8 := by
    have hzeros_R : (zeros 20 8).length = 20 := by simp [zeros]
    have hzeros_C : ∀ k < 20, ((zeros 20 8).getD k []).length = 8 := by
      intro k hk; unfold zeros; rw [list_map_getD _ (List.range 20) 0 [] k (by simpa using hk)]; simp
    have hstep : ∀ (xs : List (ℕ × ℕ)) (m : List (List Enclosure)),
        m.length = 20 → (∀ k < 20, (m.getD k []).length = 8) →
        (xs.foldl (fun mat (p : ℕ × ℕ) =>
          let qd := lookupQD certQds p.2
          let fac := (divOr (lookupQD certQds 1).1 qd.1).mul
            (expEnc ((piTight.mul (ofRat 1 5 (by decide))).mul (ofInt (p.2 : ℤ))))
          let mat := setMat mat (2 * p.1) (2 * p.1) fac
          let mat := setMat mat (2 * p.1 + 1) (2 * p.1)
            (fac.mul ((piTight.mul (ofRat 1 5 (by decide))).sub qd.2))
          setMat mat (2 * p.1 + 1) (2 * p.1 + 1) fac.neg) m).length = 20 ∧
        ∀ k < 20, ((xs.foldl (fun mat (p : ℕ × ℕ) =>
          let qd := lookupQD certQds p.2
          let fac := (divOr (lookupQD certQds 1).1 qd.1).mul
            (expEnc ((piTight.mul (ofRat 1 5 (by decide))).mul (ofInt (p.2 : ℤ))))
          let mat := setMat mat (2 * p.1) (2 * p.1) fac
          let mat := setMat mat (2 * p.1 + 1) (2 * p.1)
            (fac.mul ((piTight.mul (ofRat 1 5 (by decide))).sub qd.2))
          setMat mat (2 * p.1 + 1) (2 * p.1 + 1) fac.neg) m).getD k []).length = 8 := by
      intro xs
      induction xs with
      | nil => intro m hR hC; exact ⟨hR, hC⟩
      | cons x xs ih =>
        intro m hR hC
        simp only [List.foldl_cons]
        let qd := lookupQD certQds x.2
        let fac := (divOr (lookupQD certQds 1).1 qd.1).mul
          (expEnc ((piTight.mul (ofRat 1 5 (by decide))).mul (ofInt (x.2 : ℤ))))
        have s := yfStep_spec m x.1 fac (fac.mul ((piTight.mul (ofRat 1 5 (by decide))).sub qd.2))
          fac.neg hR hC ⟨0, by decide⟩ ⟨0, by decide⟩
        exact ih _ s.1 s.2.1
    exact (hstep [(0, 1), (1, 3), (2, 4), (3, 7)] (zeros 20 8) hzeros_R hzeros_C).2
  have hrhsP := matAdd_holds _ _ hyf_R hyf_C realYf (realR0 * (realGamma2 + realGamma1))
    certYf_holds hr0gp
  have hrhsM := matAdd_holds _ _ hyf_R hyf_C realYf (realR0 * (realGamma2 - realGamma1))
    certYf_holds hr0gm
  have hrhsP0 : ((matAdd (yfBlock piTight certQds)
      (matMul (matrixR0 piTight certQds ((allColumns piTight coeffList certKappa).take 2) (vColumn coeffList))
        (matAdd gamma2 gamma1))).getD 0 []).length = 8 := by
    rw [matAdd_row_length _ _ 0 (by omega)]; exact hyf_C 0 (by decide)
  have hrhsM0 : ((matAdd (yfBlock piTight certQds)
      (matMul (matrixR0 piTight certQds ((allColumns piTight coeffList certKappa).take 2) (vColumn coeffList))
        (matSub gamma2 gamma1))).getD 0 []).length = 8 := by
    rw [matAdd_row_length _ _ 0 (by omega)]; exact hyf_C 0 (by decide)
  have hminB := resolventMinus_holds_full
  have hplsB := resolventPlus_holds_full
  have hup := rect_matMul_holds _ _ hminB.2.1 hminB.2.2 hrhsP0 realInvMinus _ hminB.1 hrhsP
  have hum := rect_matMul_holds _ _ hplsB.2.1 hplsB.2.2 hrhsM0 realInvPlus _ hplsB.1 hrhsM
  refine ⟨hup, hum, ?_, ?_⟩
  · rw [matMul_length]; exact hminB.2.1
  · intro i hi
    have h20 : (inverseBlock (shiftIdentity (-1) certRMat)).length = 20 := hminB.2.1
    rw [matMul_row_length _ _ i (by rw [h20]; exact hi)]
    exact hrhsP0

theorem a1Matrix_holds : rectEntryIn a1Matrix realA1 := by
  obtain ⟨hup, hum, hupR, hupC⟩ := interpolation_up_um_holds
  have hadd := matAdd_holds _ _ hupR hupC realUp realUm hup hum
  have hhalf := half_holds _ (by rw [matAdd_length, hupR])
    (fun i hi => by rw [matAdd_row_length _ _ i (by rw [hupR]; exact hi)]; exact hupC i hi)
    (realUp + realUm) hadd
  exact fullA_holds gamma1 _ (by decide) (by unfold half; rw [List.length_map, matAdd_length]; exact hupR)
    realGamma1 realA1f gamma1_holds hhalf

theorem a2Matrix_holds : rectEntryIn a2Matrix realA2 := by
  obtain ⟨hup, hum, hupR, hupC⟩ := interpolation_up_um_holds
  have hsub := matSub_holds _ _ hupR hupC realUp realUm hup hum
  have hhalf := half_holds _ (by rw [matSub_length, hupR])
    (fun i hi => by rw [matSub_row_length _ _ i (by rw [hupR]; exact hi)]; exact hupC i hi)
    (realUp - realUm) hsub
  exact fullA_holds gamma2 _ (by decide) (by unfold half; rw [List.length_map, matSub_length]; exact hupR)
    realGamma2 realA2f gamma2_holds hhalf

/-! ### 9. Soundness of `abNorm`: `‖A₁ e‖₁ < 2.58` and `‖A₂ e‖₁ < 2.80` on the polytope -/

private lemma rows_foldl_abs_holds (rows : List (List Enclosure)) (hlen : rows.length = 23)
    (A : Matrix (Fin 23) (Fin 8) ℝ) (hA : rectEntryIn rows A) (j : Fin 8) :
    (rows.foldl (fun acc row => acc.add (row.getD j.val (ofInt 0)).abs) (ofInt 0)).holds
      (∑ i : Fin 23, |A i j|) := by
  have htake_eq (k : ℕ) (hk : k < 23) : rows.take (k + 1) = rows.take k ++ [rows.getD k []] := by
    rw [List.take_succ_eq_append_getElem (by omega : k < rows.length)]
    congr 2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < rows.length)]
    rfl
  have hgen : ∀ (k : ℕ) (hk : k ≤ 23) (acc : Enclosure) (accR : ℝ),
      acc.holds accR →
      ((rows.take k).foldl (fun a row => a.add (row.getD j.val (ofInt 0)).abs) acc).holds
        (accR + ∑ i : Fin 23, if i.val < k then |A i j| else 0) := by
    intro k
    induction k with
    | zero =>
      intro _ acc accR hacc
      simp [hacc]
    | succ k ih =>
      intro hk acc accR hacc
      rw [htake_eq k (by omega), List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega) acc accR hacc
      have hcur := abs_holds (hA ⟨k, by omega⟩ j)
      have hadd := add_holds hprev hcur
      convert hadd using 1
      rw [fin_sum_lt_succ _ k (by omega), add_assoc]
  have h23 := hgen 23 le_rfl (ofInt 0) 0 (by simpa using ofInt_holds 0)
  rw [List.take_of_length_le (by omega : rows.length ≤ 23)] at h23
  simpa [Fin.is_lt] using h23

private lemma rows_foldl_colSumZ_holds (rows : List (List Enclosure)) (hlen : rows.length = 23)
    (A : Matrix (Fin 23) (Fin 8) ℝ) (hA : rectEntryIn rows A) :
    (rows.foldl (fun acc row =>
      acc.add ((row.getD 1 (ofInt 0)).add ((ofRat 391 1000 (by decide)).mul (row.getD 0 (ofInt 0)))).abs)
      (ofInt 0)).holds
      (∑ i : Fin 23, |A i 1 + SignCertificate.Z * A i 0|) := by
  have hZ : (ofRat 391 1000 (by decide)).holds SignCertificate.Z :=
    ofRat_holds 391 1000 (by decide)
  have htake_eq (k : ℕ) (hk : k < 23) : rows.take (k + 1) = rows.take k ++ [rows.getD k []] := by
    rw [List.take_succ_eq_append_getElem (by omega : k < rows.length)]
    congr 2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < rows.length)]
    rfl
  have hgen : ∀ (k : ℕ) (hk : k ≤ 23) (acc : Enclosure) (accR : ℝ),
      acc.holds accR →
      ((rows.take k).foldl (fun a row =>
        a.add ((row.getD 1 (ofInt 0)).add ((ofRat 391 1000 (by decide)).mul (row.getD 0 (ofInt 0)))).abs)
        acc).holds
        (accR + ∑ i : Fin 23, if i.val < k then |A i 1 + SignCertificate.Z * A i 0| else 0) := by
    intro k
    induction k with
    | zero => intro _ acc accR hacc; simp [hacc]
    | succ k ih =>
      intro hk acc accR hacc
      rw [htake_eq k (by omega), List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega) acc accR hacc
      have hcur := abs_holds (add_holds (hA ⟨k, by omega⟩ 1) (mul_holds hZ (hA ⟨k, by omega⟩ 0)))
      have hadd := add_holds hprev hcur
      convert hadd using 1
      · rfl
      · rw [fin_sum_lt_succ _ k (by omega), add_assoc]
  have h23 := hgen 23 le_rfl (ofInt 0) 0 (by simpa using ofInt_holds 0)
  rw [List.take_of_length_le (by omega : rows.length ≤ 23)] at h23
  simpa [Fin.is_lt] using h23

theorem abNorm_bound (rows : List (List Enclosure)) (hlen : rows.length = 23)
    (A : Matrix (Fin 23) (Fin 8) ℝ) (hA : rectEntryIn rows A)
    (e : SignCertificate.Parameters) :
    ∑ i : Fin 23, |∑ j : Fin 8, A i j * e.coord j| ≤ ((abNorm rows).hi : ℝ) / scale := by
  have hZ : (ofRat 391 1000 (by decide)).holds SignCertificate.Z := ofRat_holds 391 1000 (by decide)
  have hcol (j : Fin 8) := rows_foldl_abs_holds rows hlen A hA j
  have hcolZ := rows_foldl_colSumZ_holds rows hlen A hA
  -- Convexity on [0, Z] for the (0, 1) columns
  have hbase_le : ∑ i : Fin 23, |A i 0 * e.z + A i 1| ≤
      max (∑ i : Fin 23, |A i 1|) (∑ i : Fin 23, |A i 1 + SignCertificate.Z * A i 0|) := by
    have hz0 : 0 ≤ e.z := e.hz.1
    have hzZ : e.z ≤ SignCertificate.Z := e.hz.2
    have hZpos : (0 : ℝ) < SignCertificate.Z := by norm_num [SignCertificate.Z]
    let t := e.z / SignCertificate.Z
    have ht0 : 0 ≤ t := div_nonneg hz0 hZpos.le
    have ht1 : t ≤ 1 := (div_le_one hZpos).mpr hzZ
    have hcomb (i : Fin 23) :
        A i 0 * e.z + A i 1 = (1 - t) * A i 1 + t * (A i 1 + SignCertificate.Z * A i 0) := by
      dsimp only [t]; field_simp [hZpos.ne']; ring
    have hpt (i : Fin 23) :
        |A i 0 * e.z + A i 1| ≤ (1 - t) * |A i 1| + t * |A i 1 + SignCertificate.Z * A i 0| := by
      rw [hcomb i]
      calc |(1 - t) * A i 1 + t * (A i 1 + SignCertificate.Z * A i 0)|
        _ ≤ |(1 - t) * A i 1| + |t * (A i 1 + SignCertificate.Z * A i 0)| := abs_add_le _ _
        _ = (1 - t) * |A i 1| + t * |A i 1 + SignCertificate.Z * A i 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    calc ∑ i : Fin 23, |A i 0 * e.z + A i 1|
      _ ≤ ∑ i : Fin 23, ((1 - t) * |A i 1| + t * |A i 1 + SignCertificate.Z * A i 0|) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = (1 - t) * (∑ i : Fin 23, |A i 1|) + t * (∑ i : Fin 23, |A i 1 + SignCertificate.Z * A i 0|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 - t) * max (∑ i : Fin 23, |A i 1|) (∑ i : Fin 23, |A i 1 + SignCertificate.Z * A i 0|) +
          t * max (∑ i : Fin 23, |A i 1|) (∑ i : Fin 23, |A i 1 + SignCertificate.Z * A i 0|) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
      _ = max (∑ i : Fin 23, |A i 1|) (∑ i : Fin 23, |A i 1 + SignCertificate.Z * A i 0|) := by ring
  -- Bound the tail coordinates |e.coord (k+2)|
  have hc2 : |e.coord 2| ≤ (24 : ℝ) / 10000 := by
    simp only [SignCertificate.Parameters.coord, Matrix.cons_val]
    have hw0 := e.hw.1; have hw1 := e.hw.2
    have hd0 := e.hδ.1; have hd1 := e.hδ.2
    rw [abs_le]; norm_num [SignCertificate.Z, SignCertificate.W, SignCertificate.Δ] at hw1 hd1 ⊢
    constructor <;> linarith
  have hc3 : |e.coord 3| ≤ (61 : ℝ) / 10000 := by
    simp only [SignCertificate.Parameters.coord, Matrix.cons_val]
    rw [abs_of_nonneg e.hw.1]; exact e.hw.2
  have hc4 : |e.coord 4| ≤ SignCertificate.Z * ((48 : ℝ) / 100000) := by
    simp only [SignCertificate.Parameters.coord, Matrix.cons_val]
    rw [abs_of_nonneg e.ha.1]
    exact e.ha.2.trans (mul_le_mul_of_nonneg_left e.hu.2 (by norm_num [SignCertificate.Z]))
  have hc5 : |e.coord 5| ≤ (48 : ℝ) / 100000 := by
    simp only [SignCertificate.Parameters.coord, Matrix.cons_val]
    rw [abs_of_nonneg e.hu.1]; exact e.hu.2
  have hc6 : |e.coord 6| ≤ (3 : ℝ) / 10000000 := by
    simp only [SignCertificate.Parameters.coord, Matrix.cons_val]
    rw [abs_of_nonneg e.hr.1]; exact e.hr.2
  have hc7 : |e.coord 7| ≤ (3 : ℝ) / 10000000 := by
    simp only [SignCertificate.Parameters.coord, Matrix.cons_val]
    rw [abs_of_nonneg e.hp.1]; exact e.hp.2
  -- Triangle inequality per row, then sum over rows
  have hsum_le : ∑ i : Fin 23, |∑ j : Fin 8, A i j * e.coord j| ≤
      max (∑ i : Fin 23, |A i 1|) (∑ i : Fin 23, |A i 1 + SignCertificate.Z * A i 0|) +
      (∑ i : Fin 23, |A i 2|) * ((24 : ℝ) / 10000) +
      (∑ i : Fin 23, |A i 3|) * ((61 : ℝ) / 10000) +
      (∑ i : Fin 23, |A i 4|) * (SignCertificate.Z * ((48 : ℝ) / 100000)) +
      (∑ i : Fin 23, |A i 5|) * ((48 : ℝ) / 100000) +
      (∑ i : Fin 23, |A i 6|) * ((3 : ℝ) / 10000000) +
      (∑ i : Fin 23, |A i 7|) * ((3 : ℝ) / 10000000) := by
    have hrow (i : Fin 23) :
        |∑ j : Fin 8, A i j * e.coord j| ≤
          |A i 0 * e.z + A i 1| +
          |A i 2| * ((24 : ℝ) / 10000) +
          |A i 3| * ((61 : ℝ) / 10000) +
          |A i 4| * (SignCertificate.Z * ((48 : ℝ) / 100000)) +
          |A i 5| * ((48 : ℝ) / 100000) +
          |A i 6| * ((3 : ℝ) / 10000000) +
          |A i 7| * ((3 : ℝ) / 10000000) := by
      have hexp : ∑ j : Fin 8, A i j * e.coord j =
          (A i 0 * e.z + A i 1) +
          A i 2 * e.coord 2 + A i 3 * e.coord 3 + A i 4 * e.coord 4 +
          A i 5 * e.coord 5 + A i 6 * e.coord 6 + A i 7 * e.coord 7 := by
        simp [Fin.sum_univ_eight, SignCertificate.Parameters.coord]
      rw [hexp]
      have h1 := abs_add_le ((A i 0 * e.z + A i 1) + A i 2 * e.coord 2 + A i 3 * e.coord 3 +
        A i 4 * e.coord 4 + A i 5 * e.coord 5 + A i 6 * e.coord 6) (A i 7 * e.coord 7)
      have h2 := abs_add_le ((A i 0 * e.z + A i 1) + A i 2 * e.coord 2 + A i 3 * e.coord 3 +
        A i 4 * e.coord 4 + A i 5 * e.coord 5) (A i 6 * e.coord 6)
      have h3 := abs_add_le ((A i 0 * e.z + A i 1) + A i 2 * e.coord 2 + A i 3 * e.coord 3 +
        A i 4 * e.coord 4) (A i 5 * e.coord 5)
      have h4 := abs_add_le ((A i 0 * e.z + A i 1) + A i 2 * e.coord 2 + A i 3 * e.coord 3)
        (A i 4 * e.coord 4)
      have h5 := abs_add_le ((A i 0 * e.z + A i 1) + A i 2 * e.coord 2) (A i 3 * e.coord 3)
      have h6 := abs_add_le (A i 0 * e.z + A i 1) (A i 2 * e.coord 2)
      simp only [abs_mul] at h1 h2 h3 h4 h5 h6
      have m2 := mul_le_mul_of_nonneg_left hc2 (abs_nonneg (A i 2))
      have m3 := mul_le_mul_of_nonneg_left hc3 (abs_nonneg (A i 3))
      have m4 := mul_le_mul_of_nonneg_left hc4 (abs_nonneg (A i 4))
      have m5 := mul_le_mul_of_nonneg_left hc5 (abs_nonneg (A i 5))
      have m6 := mul_le_mul_of_nonneg_left hc6 (abs_nonneg (A i 6))
      have m7 := mul_le_mul_of_nonneg_left hc7 (abs_nonneg (A i 7))
      linarith
    calc ∑ i : Fin 23, |∑ j : Fin 8, A i j * e.coord j|
      _ ≤ ∑ i : Fin 23, (|A i 0 * e.z + A i 1| +
          |A i 2| * ((24 : ℝ) / 10000) + |A i 3| * ((61 : ℝ) / 10000) +
          |A i 4| * (SignCertificate.Z * ((48 : ℝ) / 100000)) +
          |A i 5| * ((48 : ℝ) / 100000) + |A i 6| * ((3 : ℝ) / 10000000) +
          |A i 7| * ((3 : ℝ) / 10000000)) := Finset.sum_le_sum fun i _ => hrow i
      _ = (∑ i : Fin 23, |A i 0 * e.z + A i 1|) +
          (∑ i : Fin 23, |A i 2|) * ((24 : ℝ) / 10000) +
          (∑ i : Fin 23, |A i 3|) * ((61 : ℝ) / 10000) +
          (∑ i : Fin 23, |A i 4|) * (SignCertificate.Z * ((48 : ℝ) / 100000)) +
          (∑ i : Fin 23, |A i 5|) * ((48 : ℝ) / 100000) +
          (∑ i : Fin 23, |A i 6|) * ((3 : ℝ) / 10000000) +
          (∑ i : Fin 23, |A i 7|) * ((3 : ℝ) / 10000000) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ _ := by linarith
  -- Match the RHS with the upper endpoint of `abNorm rows`
  have hle_hi {E : Enclosure} {x : ℝ} (hE : E.holds x) : x ≤ (E.hi : ℝ) / scale := hE.2
  have hadd_hi (E1 E2 : Enclosure) {x1 x2 : ℝ}
      (h1 : x1 ≤ (E1.hi : ℝ) / scale) (h2 : x2 ≤ (E2.hi : ℝ) / scale) :
      x1 + x2 ≤ ((E1.add E2).hi : ℝ) / scale := by
    have hE1 : E1.holds ((E1.hi : ℝ) / scale) :=
      ⟨div_le_div_of_nonneg_right (by exact_mod_cast E1.lo_le_hi) (by exact_mod_cast scale_pos.le), le_rfl⟩
    have hE2 : E2.holds ((E2.hi : ℝ) / scale) :=
      ⟨div_le_div_of_nonneg_right (by exact_mod_cast E2.lo_le_hi) (by exact_mod_cast scale_pos.le), le_rfl⟩
    have := add_holds hE1 hE2
    linarith [this.2]
  have hbase_hi :
      max (∑ i : Fin 23, |A i 1|) (∑ i : Fin 23, |A i 1 + SignCertificate.Z * A i 0|) ≤
      ((if (rows.foldl (fun acc row => acc.add (row.getD 1 (ofInt 0)).abs) (ofInt 0)).hi <
          (rows.foldl (fun acc row => acc.add ((row.getD 1 (ofInt 0)).add
            ((ofRat 391 1000 (by decide)).mul (row.getD 0 (ofInt 0)))).abs) (ofInt 0)).hi
        then rows.foldl (fun acc row => acc.add ((row.getD 1 (ofInt 0)).add
            ((ofRat 391 1000 (by decide)).mul (row.getD 0 (ofInt 0)))).abs) (ofInt 0)
        else rows.foldl (fun acc row => acc.add (row.getD 1 (ofInt 0)).abs) (ofInt 0)).hi : ℝ) / scale := by
    have h1 := (hcol 1).2
    have h2 := hcolZ.2
    have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
    split_ifs with hlt
    · have hltR : ((rows.foldl (fun acc row => acc.add (row.getD 1 (ofInt 0)).abs) (ofInt 0)).hi : ℝ) / scale ≤
          ((rows.foldl (fun acc row => acc.add ((row.getD 1 (ofInt 0)).add
            ((ofRat 391 1000 (by decide)).mul (row.getD 0 (ofInt 0)))).abs) (ofInt 0)).hi : ℝ) / scale :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hs.le
      exact max_le (h1.trans hltR) h2
    · have hgeR : ((rows.foldl (fun acc row => acc.add ((row.getD 1 (ofInt 0)).add
            ((ofRat 391 1000 (by decide)).mul (row.getD 0 (ofInt 0)))).abs) (ofInt 0)).hi : ℝ) / scale ≤
          ((rows.foldl (fun acc row => acc.add (row.getD 1 (ofInt 0)).abs) (ofInt 0)).hi : ℝ) / scale :=
        div_le_div_of_nonneg_right (by exact_mod_cast (not_lt.mp hlt)) hs.le
      exact max_le h1 (h2.trans hgeR)
  have hm2 := (mul_holds (hcol 2) (ofRat_holds 24 10000 (by decide))).2
  have hm3 := (mul_holds (hcol 3) (ofRat_holds 61 10000 (by decide))).2
  have hm4 := (mul_holds (hcol 4) (mul_holds hZ (ofRat_holds 48 100000 (by decide)))).2
  have hm5 := (mul_holds (hcol 5) (ofRat_holds 48 100000 (by decide))).2
  have hm6 := (mul_holds (hcol 6) (ofRat_holds 3 10000000 (by decide))).2
  have hm7 := (mul_holds (hcol 7) (ofRat_holds 3 10000000 (by decide))).2
  have htot := hadd_hi _ _ (hadd_hi _ _ (hadd_hi _ _ (hadd_hi _ _ (hadd_hi _ _ (hadd_hi _ _
    hbase_hi hm2) hm3) hm4) hm5) hm6) hm7
  have hab_eq : abNorm rows =
      (((((((if (rows.foldl (fun acc row => acc.add (row.getD 1 (ofInt 0)).abs) (ofInt 0)).hi <
            (rows.foldl (fun acc row => acc.add ((row.getD 1 (ofInt 0)).add
              ((ofRat 391 1000 (by decide)).mul (row.getD 0 (ofInt 0)))).abs) (ofInt 0)).hi
          then rows.foldl (fun acc row => acc.add ((row.getD 1 (ofInt 0)).add
              ((ofRat 391 1000 (by decide)).mul (row.getD 0 (ofInt 0)))).abs) (ofInt 0)
          else rows.foldl (fun acc row => acc.add (row.getD 1 (ofInt 0)).abs) (ofInt 0)).add
        ((rows.foldl (fun acc row => acc.add (row.getD 2 (ofInt 0)).abs) (ofInt 0)).mul (ofRat 24 10000 (by decide)))).add
        ((rows.foldl (fun acc row => acc.add (row.getD 3 (ofInt 0)).abs) (ofInt 0)).mul (ofRat 61 10000 (by decide)))).add
        ((rows.foldl (fun acc row => acc.add (row.getD 4 (ofInt 0)).abs) (ofInt 0)).mul
          ((ofRat 391 1000 (by decide)).mul (ofRat 48 100000 (by decide))))).add
        ((rows.foldl (fun acc row => acc.add (row.getD 5 (ofInt 0)).abs) (ofInt 0)).mul (ofRat 48 100000 (by decide)))).add
        ((rows.foldl (fun acc row => acc.add (row.getD 6 (ofInt 0)).abs) (ofInt 0)).mul (ofRat 3 10000000 (by decide)))).add
        ((rows.foldl (fun acc row => acc.add (row.getD 7 (ofInt 0)).abs) (ofInt 0)).mul (ofRat 3 10000000 (by decide)))) := by
    unfold abNorm zipIdx; rfl
  rw [hab_eq]
  exact hsum_le.trans htot

theorem realA1_param_norm_lt (e : SignCertificate.Parameters) :
    ∑ i : Fin 23, |∑ j : Fin 8, realA1 i j * e.coord j| < (258 : ℝ) / 100 := by
  have hlen : a1Matrix.length = 23 := by
    unfold a1Matrix interpolationMatrices fullA half
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      matAdd_length, matMul_length]
    have h20 : (inverseBlock (shiftIdentity (-1) certRMat)).length = 20 :=
      resolventMinus_holds_full.2.1
    change 2 + (inverseBlock (shiftIdentity (-1) certRMat)).length + 1 = 23
    omega
  have h := abNorm_bound a1Matrix hlen realA1 a1Matrix_holds e
  have hlt : ((abNorm a1Matrix).hi : ℝ) / scale < (258 : ℝ) / 100 := blockOne_lt
  exact lt_of_le_of_lt h hlt

theorem realA2_param_norm_lt (e : SignCertificate.Parameters) :
    ∑ i : Fin 23, |∑ j : Fin 8, realA2 i j * e.coord j| < (280 : ℝ) / 100 := by
  have hlen : a2Matrix.length = 23 := by
    unfold a2Matrix interpolationMatrices fullA half
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      matSub_length, matMul_length]
    have h20 : (inverseBlock (shiftIdentity (-1) certRMat)).length = 20 :=
      resolventMinus_holds_full.2.1
    change 2 + (inverseBlock (shiftIdentity (-1) certRMat)).length + 1 = 23
    omega
  have h := abNorm_bound a2Matrix hlen realA2 a2Matrix_holds e
  have hlt : ((abNorm a2Matrix).hi : ℝ) / scale < (280 : ℝ) / 100 := blockTwo_lt
  exact lt_of_le_of_lt h hlt

end Hyperu.Minorant
