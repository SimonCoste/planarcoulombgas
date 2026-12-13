module

public import Hyperu.Minorant.CertQD
public import Hyperu.Minorant.CertColumnSoundness
public import Hyperu.Minorant.FourierP
public import Hyperu.Minorant.QIdentity
public import Hyperu.Minorant.CertDN
public import Hyperu.Minorant.Columns

@[expose] public section

/-!
# Soundness of the Fourier enclosures `qAt` / `dAt`.

`qAt` encloses the folded Fourier formula for `Q_n`.
-/

open Complex
open Hyperu.Minorant.Enclosure

namespace Hyperu.Minorant

/-- Real argument identity: `π · (2jn) / 36 = π · j · n / 18`. -/
private lemma phase_real_arg (j n : ℕ) :
    Real.pi * ((2 * j * n : ℕ) : ℝ) / 36 = Real.pi * (j : ℝ) * n / 18 := by
  push_cast
  ring

/-- Fourier formula for `Q_n` matching the certified sum in `qAt`. -/
noncomputable def fourierQN (n : ℕ) : ℝ :=
  -∑ j ∈ Finset.range 16,
    ((minorantPCoeff (j : ℤ) *
        exp (I * (Real.pi * ((2 * j * n : ℕ) : ℝ) / 36))).re *
      (Real.pi * (j : ℝ) / 18) ^ 2)

theorem ptEnc_holds (pi : Enclosure) (j : ℕ) {π : ℝ}
    (hπ : pi.holds π) :
    (ptEnc pi j).holds (π * (j : ℝ) / 18) := by
  unfold ptEnc
  have hj := ofInt_holds (j : ℤ)
  have h18 := ofInt_holds (18 : ℤ)
  have hden : 0 < (ofInt (18 : ℤ)).lo ∨ (ofInt (18 : ℤ)).hi < 0 :=
    Or.inl (by simpa [ofInt] using mul_pos (by decide : (0 : ℤ) < 18) scale_pos)
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    div_holds hden (mul_holds hπ hj) h18

theorem qTerm_holds (pi : Enclosure) (cs : List CEnclosure) (n j : ℕ) {π : ℝ}
    (hπ : pi.holds π)
    (hcs : ∀ k : Fin 16, (cs.getD k.val zeroC).holds (minorantPCoeff (k.val : ℤ)))
    (hj : j < 16) :
    (qTerm pi cs n j).holds
      ((minorantPCoeff (j : ℤ) *
          exp (I * (Real.pi * ((2 * j * n : ℕ) : ℝ) / 36))).re *
        (π * (j : ℝ) / 18) ^ 2) := by
  unfold qTerm
  have hP : (cs.getD j zeroC).holds (minorantPCoeff (j : ℤ)) := by
    simpa using hcs ⟨j, hj⟩
  have hph := phase_holds (2 * j * n)
  have hpj := CEnclosure.mul_holds hP hph
  have hpt := ptEnc_holds pi j hπ
  have hre := hpj.1
  have h1 := mul_holds hre hpt
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using mul_holds h1 hpt

/-- Folding indexed `sub` over `List.range N` encloses the negated Finset sum. -/
theorem foldl_range_sub_holds (N : ℕ) (f : ℕ → Enclosure) (a : ℕ → ℝ)
    (h : ∀ j, j < N → (f j).holds (a j)) :
    ((List.range N).foldl (fun acc j => acc.sub (f j)) (ofInt 0)).holds
      (-∑ j ∈ Finset.range N, a j) := by
  induction N with
  | zero => simpa using ofInt_holds 0
  | succ N ih =>
    have hN : (f N).holds (a N) := h N (Nat.lt_succ_self _)
    have ih' : ((List.range N).foldl (fun acc j => acc.sub (f j)) (ofInt 0)).holds
        (-∑ j ∈ Finset.range N, a j) :=
      ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have hsub := sub_holds ih' hN
    simpa [List.range_succ, List.foldl_append, Finset.sum_range_succ, sub_eq_add_neg,
      add_comm, add_left_comm, add_assoc, neg_add] using hsub

theorem qAt_holds_fourier (pi : Enclosure) (cs : List CEnclosure) (n : ℕ) {π : ℝ}
    (hπ : pi.holds π)
    (hcs : ∀ k : Fin 16, (cs.getD k.val zeroC).holds (minorantPCoeff (k.val : ℤ))) :
    (qAt pi cs n).holds
      (-∑ j ∈ Finset.range 16,
        ((minorantPCoeff (j : ℤ) *
            exp (I * (Real.pi * ((2 * j * n : ℕ) : ℝ) / 36))).re *
          (π * (j : ℝ) / 18) ^ 2)) := by
  unfold qAt
  refine foldl_range_sub_holds 16 (fun j => qTerm pi cs n j) _ ?_
  intro j hj
  exact qTerm_holds pi cs n j hπ hcs hj

theorem qAt_holds_pi (n : ℕ) :
    (qAt piTight coeffList n).holds (fourierQN n) := by
  unfold fourierQN
  simpa using qAt_holds_fourier piTight coeffList n piTight_holds
    (fun k => coeffList_holds k)

/-- Analytic `D_n` numerator matching `dNum`. -/
noncomputable def fourierDNum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range 16,
    ((minorantPCoeff (j : ℤ) *
        exp (I * (Real.pi * ((2 * j * n : ℕ) : ℝ) / 36))).im *
      (Real.pi * (j : ℝ) / 18) ^ 3)

theorem dTerm_holds (pi : Enclosure) (cs : List CEnclosure) (n j : ℕ) {π : ℝ}
    (hπ : pi.holds π)
    (hcs : ∀ k : Fin 16, (cs.getD k.val zeroC).holds (minorantPCoeff (k.val : ℤ)))
    (hj : j < 16) :
    (dTerm pi cs n j).holds
      ((minorantPCoeff (j : ℤ) *
          exp (I * (Real.pi * ((2 * j * n : ℕ) : ℝ) / 36))).im *
        (π * (j : ℝ) / 18) ^ 3) := by
  unfold dTerm
  have hP : (cs.getD j zeroC).holds (minorantPCoeff (j : ℤ)) := by
    simpa using hcs ⟨j, hj⟩
  have hph := phase_holds (2 * j * n)
  have hpj := CEnclosure.mul_holds hP hph
  have hpt := ptEnc_holds pi j hπ
  have him := hpj.2
  have hpt2 := mul_holds hpt hpt
  have hpt3 := mul_holds hpt2 hpt
  simpa [pow_three, pow_two, mul_assoc, mul_left_comm, mul_comm] using
    mul_holds him hpt3

theorem foldl_range_add_holds' (N : ℕ) (f : ℕ → Enclosure) (a : ℕ → ℝ)
    (h : ∀ j, j < N → (f j).holds (a j)) :
    ((List.range N).foldl (fun acc j => acc.add (f j)) (ofInt 0)).holds
      (∑ j ∈ Finset.range N, a j) := by
  induction N with
  | zero => simpa using ofInt_holds 0
  | succ N ih =>
    have hN : (f N).holds (a N) := h N (Nat.lt_succ_self _)
    have ih' := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    simpa [List.range_succ, List.foldl_append, Finset.sum_range_succ, add_comm] using
      add_holds ih' hN

theorem dNum_holds_pi (n : ℕ) :
    (dNum piTight coeffList n).holds (fourierDNum n) := by
  unfold fourierDNum dNum
  refine foldl_range_add_holds' 16 (fun j => dTerm piTight coeffList n j) _ ?_
  intro j hj
  exact dTerm_holds piTight coeffList n j piTight_holds (fun k => coeffList_holds k) hj

/-- Fourier slope `D_n = dNum / (3 Q_n)`. -/
noncomputable def fourierDN (n : ℕ) : ℝ :=
  fourierDNum n / (3 * fourierQN n)

/-- For certificate nodes, `1 ≤ qAt.lo` (from `qd_ok` range `157/1000 < Q`). -/
theorem qAt_lo_ge_one_of_mem (n : ℕ) (hn : n ∈ nodesI) :
    (1 : ℤ) ≤ (qAt piTight coeffList n).lo := by
  have h := qd_ok
  obtain ⟨⟨⟨hall, _⟩, _⟩, _⟩ := by
    simpa [qdOk, Bool.and_eq_true, decide_eq_true_eq, piTight] using h
  obtain ⟨hq, _⟩ := hall n hn
  have hlt : 157 * scale < (qAt piTight coeffList n).lo * 1000 := by
    have hq' : 157 * scale < (qAt (piEnclosure 30 8) coeffList n).lo * 1000 ∧
        (qAt (piEnclosure 30 8) coeffList n).hi < 40 * scale := by
      simpa [qInRange, decide_eq_true_eq] using hq
    simpa [piTight] using hq'.1
  have hpos : (0 : ℤ) < (qAt piTight coeffList n).lo := by
    have : 0 < (qAt piTight coeffList n).lo * 1000 :=
      lt_trans (mul_pos (by decide : (0 : ℤ) < 157) scale_pos) hlt
    exact pos_of_mul_pos_left this (by decide)
  omega

/-- `ofInt 3 * q` has positive lo when `1 ≤ q.lo`. -/
theorem mul_ofInt3_q_lo_pos {q : Enclosure} (hq : (1 : ℤ) ≤ q.lo) :
    0 < ((ofInt (3 : ℤ)).mul q).lo := by
  have h3lo : (ofInt (3 : ℤ)).lo = 3 * scale := by simp [ofInt]
  have h3hi : (ofInt (3 : ℤ)).hi = 3 * scale := by simp [ofInt]
  have hs0 : (0 : ℤ) < scale := scale_pos
  have hq0 : (0 : ℤ) < q.lo := lt_of_lt_of_le (by decide : (0 : ℤ) < 1) hq
  have hqhi : q.lo ≤ q.hi := q.lo_le_hi
  have hbase : (scale : ℤ) ≤ (3 * scale) * q.lo := by
    have h3q : (1 : ℤ) ≤ 3 * q.lo := le_trans hq (by nlinarith)
    calc
      (scale : ℤ) ≤ (3 * q.lo) * scale :=
        mul_le_mul_of_nonneg_right h3q (Int.le_of_lt hs0)
      _ = (3 * scale) * q.lo := by ring
  have hcorn : (scale : ℤ) ≤ cornerMin (ofInt (3 : ℤ)) q := by
    unfold cornerMin
    rw [h3lo, h3hi]
    have hlohi : (3 * scale) * q.lo ≤ (3 * scale) * q.hi :=
      mul_le_mul_of_nonneg_left hqhi (Int.le_of_lt (mul_pos (by decide) hs0))
    refine le_min (le_min hbase (hbase.trans hlohi)) (le_min hbase (hbase.trans hlohi))
  unfold Enclosure.mul
  have : (1 : ℤ) ≤ cornerMin (ofInt 3) q / scale :=
    Int.le_ediv_of_mul_le hs0 (by simpa [one_mul] using hcorn)
  exact lt_of_lt_of_le (by decide : (0 : ℤ) < 1) this

theorem fourierQN_pos (n : ℕ) (hn : n ∈ nodesI) : 0 < fourierQN n := by
  have hlo : (0 : ℝ) < ((qAt piTight coeffList n).lo : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < (qAt piTight coeffList n).lo from
      lt_of_lt_of_le Int.zero_lt_one (qAt_lo_ge_one_of_mem n hn))
  have hs : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast scale_pos
  exact (div_pos hlo hs).trans_le (qAt_holds_pi n).1

theorem dAt_holds_fourier (n : ℕ) (hn : n ∈ nodesI) :
    (dAt piTight coeffList n).holds (fourierDN n) := by
  unfold dAt fourierDN
  have hq := qAt_holds_pi n
  have hd := dNum_holds_pi n
  have h3 := ofInt_holds (3 : ℤ)
  have h3q := mul_holds h3 hq
  have hden := mul_ofInt3_q_lo_pos (qAt_lo_ge_one_of_mem n hn)
  unfold divOr
  simp only [hden, ↓reduceDIte]
  exact div_holds (Or.inl hden) hd h3q

private theorem sum_even_frequency (term : ℤ → ℝ)
    (hsym : ∀ j, term (-j) = term j) (hzero : term 0 = 0) :
    ∑ j ∈ Finset.Icc (-15 : ℤ) 15, term j =
      2 * ∑ j ∈ Finset.Icc (1 : ℕ) 15, term (j : ℤ) := by
  let S := Finset.Icc (1 : ℕ) 15
  let P := S.image (fun j : ℕ => (j : ℤ))
  let N := S.image (fun j : ℕ => -(j : ℤ))
  have hsplit : Finset.Icc (-15 : ℤ) 15 = insert 0 (P ∪ N) := by
    ext j
    simp [P, N, S]
    constructor
    · intro hj
      rcases lt_trichotomy j 0 with h | rfl | h
      · exact Or.inr (Or.inr ⟨(-j).toNat, ⟨by omega, by omega⟩, by omega⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨j.toNat, ⟨by omega, by omega⟩, by omega⟩)
    · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]
    simp [P, N, S]
    intro j a ha ha' h b hb hb' h'
    omega
  have hmem : (0 : ℤ) ∉ P ∪ N := by simp [P, N, S]
  rw [hsplit, Finset.sum_insert hmem, hzero, zero_add, Finset.sum_union hdisj]
  unfold P N
  rw [Finset.sum_image (fun a _ b _ hab => by omega),
    Finset.sum_image (fun a _ b _ hab => by omega)]
  simp_rw [hsym, two_mul]
  rfl

/-- The one-sided Fourier formula evaluated by the certificate gives the nodal coefficient. -/
theorem fourierQN_eq_minorantQN {n : ℕ} (hn : n ∈ shellResidues) :
    fourierQN n = minorantQN n := by
  let term (j : ℤ) := (minorantPCoeff j * freqChar j (n : ℝ)).re *
    (Real.pi * (j : ℝ) / 18) ^ 2
  have hsym (j : ℤ) : term (-j) = term j := by
    unfold term
    rw [minorantPCoeff_conj, freqChar_neg, ← star_mul]
    simp only [Complex.star_def, Complex.conj_re, Int.cast_neg]
    ring
  have hzero : term 0 = 0 := by simp [term]
  have hfold : (∑ j ∈ Finset.Icc (-15 : ℤ) 15,
      minorantPCoeff j * freqChar j (n : ℝ) *
        (I * (Real.pi : ℂ) * (j : ℂ) / 18) ^ 2).re =
      -(∑ j ∈ Finset.Icc (-15 : ℤ) 15, term j) := by
    rw [Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hω : (I * (Real.pi : ℂ) * (j : ℂ) / 18) ^ 2 =
        ((-((Real.pi * (j : ℝ) / 18) ^ 2) : ℝ) : ℂ) := by
      push_cast
      rw [div_pow, mul_pow, mul_pow, I_sq]
      ring
    rw [hω]
    unfold term
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_neg]
  have hcert : fourierQN n = -(∑ j ∈ Finset.Icc (1 : ℕ) 15, term (j : ℤ)) := by
    unfold fourierQN
    have hrange : Finset.range 16 = insert (0 : ℕ) (Finset.Icc 1 15) := by decide
    rw [hrange, Finset.sum_insert (by decide)]
    rw [show (minorantPCoeff (↑(0 : ℕ) : ℤ) *
        exp (I * (Real.pi * ((2 * 0 * n : ℕ) : ℝ) / 36))).re *
        (Real.pi * ((0 : ℕ) : ℝ) / 18) ^ 2 = 0 by simp, zero_add]
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold term freqChar
    push_cast
    have hphase : I * (↑Real.pi * (2 * (j : ℂ) * n) / 36) =
        I * ↑Real.pi * (j : ℂ) / 18 * n := by ring
    rw [hphase]
  have h := minorantQN_two_sided hn
  rw [hfold, sum_even_frequency term hsym hzero] at h
  linarith

/-- The interval certificate encloses the same nodal constant used in the operators. -/
theorem qAt_holds_minorantQN (n : ℕ) (hn : n ∈ shellResidues) :
    (qAt piTight coeffList n).holds (minorantQN n) := by
  rw [← fourierQN_eq_minorantQN hn]
  exact qAt_holds_pi n

end Hyperu.Minorant
