module

public import Hyperu.Minorant.Spectral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

/-!
# Fourier expansion of the sine-square product.

`P` is the product of fifteen quadratic characters of frequencies `{-1, 0, 1}`.
-/

open Complex

namespace Hyperu.Minorant

/-- Character `exp(i π j s / 18)`. -/
noncomputable def freqChar (j : ℤ) (s : ℝ) : ℂ :=
  exp (I * (Real.pi : ℂ) * (j : ℂ) / 18 * s)

lemma freqChar_zero (s : ℝ) : freqChar 0 s = 1 := by
  simp [freqChar]

lemma freqChar_add (j k : ℤ) (s : ℝ) :
    freqChar j s * freqChar k s = freqChar (j + k) s := by
  unfold freqChar
  rw [← exp_add]
  congr 1
  push_cast
  ring

lemma freqChar_neg (j : ℤ) (s : ℝ) : freqChar (-j) s = star (freqChar j s) := by
  unfold freqChar
  have harg : star (I * (Real.pi : ℂ) * (j : ℂ) / 18 * (s : ℂ)) =
      I * (Real.pi : ℂ) * ((-j : ℤ) : ℂ) / 18 * (s : ℂ) := by
    simp [map_div₀, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg]
  rw [← harg]
  exact exp_conj _

/-- Coefficients vanishing outside frequencies of absolute value `≤ N`. -/
def supported (c : ℤ → ℂ) (N : ℕ) : Prop :=
  ∀ j : ℤ, N < j.natAbs → c j = 0

/-- Windowed evaluation on frequencies `-15, …, 15`. -/
noncomputable def trigEval (c : ℤ → ℂ) (s : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc (-15 : ℤ) 15, c j * freqChar j s

/-- Cauchy product on that window. -/
noncomputable def conv (c d : ℤ → ℂ) (j : ℤ) : ℂ :=
  ∑ k ∈ Finset.Icc (-15 : ℤ) 15, c k * d (j - k)

/-- One factor `(2 sin κ(s - a))²`, as frequencies `{-1, 0, 1}`. -/
noncomputable def factorCoeff (a : ℕ) (j : ℤ) : ℂ :=
  if j = 0 then 2
  else if j = 1 then -exp (-I * Real.pi * (a : ℝ) / 18)
  else if j = -1 then -exp (I * Real.pi * (a : ℝ) / 18)
  else 0

lemma factor_supported (a : ℕ) : supported (factorCoeff a) 1 := by
  intro j hj
  have hj0 : j ≠ 0 := by
    intro h
    simp [h] at hj
  have hj1 : j ≠ 1 := by
    intro h
    simp [h] at hj
  have hjm : j ≠ -1 := by
    intro h
    simp [h] at hj
  simp [factorCoeff, hj0, hj1, hjm]

lemma conv_factor (a : ℕ) (c : ℤ → ℂ) (j : ℤ) :
    conv (factorCoeff a) c j =
      2 * c j
        - exp (-I * Real.pi * (a : ℝ) / 18) * c (j - 1)
        - exp (I * Real.pi * (a : ℝ) / 18) * c (j + 1) := by
  unfold conv
  have hsub : Finset.Icc (-1 : ℤ) 1 ⊆ Finset.Icc (-15 : ℤ) 15 := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · have hthree : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    rw [hthree]
    simp [factorCoeff, Finset.sum_insert, Finset.sum_pair, sub_eq_add_neg]
    ring
  · intro k hk hkout
    have hk0 : k ≠ 0 := by
      intro h
      apply hkout
      simp [h]
    have hk1 : k ≠ 1 := by
      intro h
      apply hkout
      simp [h]
    have hkm : k ≠ -1 := by
      intro h
      apply hkout
      simp [h]
    simp [factorCoeff, hk0, hk1, hkm]

lemma trigEval_const_mul (z : ℂ) (c : ℤ → ℂ) (s : ℝ) :
    trigEval (fun j => z * c j) s = z * trigEval c s := by
  unfold trigEval
  simp [Finset.mul_sum, mul_assoc]

lemma trigEval_sub (c d : ℤ → ℂ) (s : ℝ) :
    trigEval (fun j => c j - d j) s = trigEval c s - trigEval d s := by
  unfold trigEval
  simp [Finset.sum_sub_distrib, sub_mul]

/-- Shifting a polynomial of degree at most 14 by one frequency stays inside the window. -/
lemma eval_shift {c : ℤ → ℂ} (hc : supported c 14) (r : ℤ)
    (hr : r = -1 ∨ r = 1) (s : ℝ) :
    freqChar r s * trigEval c s = trigEval (fun j => c (j - r)) s := by
  rcases hr with rfl | rfl
  · unfold trigEval
    rw [Finset.mul_sum]
    simp_rw [mul_left_comm (freqChar (-1) s), freqChar_add]
    have hsub : Finset.Icc (-14 : ℤ) 14 ⊆ Finset.Icc (-15 : ℤ) 15 := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    have hzero : ∀ j ∈ Finset.Icc (-15 : ℤ) 15, j ∉ Finset.Icc (-14 : ℤ) 14 →
        c j * freqChar ((-1) + j) s = 0 := by
      intro j hj hjout
      have hbig : 14 < j.natAbs := by
        simp only [Finset.mem_Icc] at hj hjout
        omega
      simp [hc j hbig]
    rw [← Finset.sum_subset hsub hzero]
    refine Eq.trans
      (Finset.sum_nbij' (fun j : ℤ => j + (-1)) (fun m : ℤ => m - (-1))
        (f := fun j => c j * freqChar ((-1) + j) s)
        (g := fun m => c (m - (-1)) * freqChar m s)
        (s := Finset.Icc (-14 : ℤ) 14) (t := Finset.Icc (-15 : ℤ) 13)
        ?_ ?_ ?_ ?_ ?_) ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro j hj; ring
    · intro m hm; ring
    · intro j hj
      have hre : (j + (-1)) - (-1) = j := by ring
      have hadd : (-1 : ℤ) + j = j + (-1) := by ring
      rw [hre, hadd]
    · have himage : Finset.Icc (-15 : ℤ) 13 ⊆ Finset.Icc (-15 : ℤ) 15 := by
        intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      refine Finset.sum_subset himage ?_
      intro m hm hmout
      have hbig : 14 < (m + 1).natAbs := by
        simp only [Finset.mem_Icc] at hm hmout
        omega
      simp [hc _ hbig, sub_eq_add_neg]
  · unfold trigEval
    rw [Finset.mul_sum]
    simp_rw [mul_left_comm (freqChar 1 s), freqChar_add]
    have hsub : Finset.Icc (-14 : ℤ) 14 ⊆ Finset.Icc (-15 : ℤ) 15 := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    have hzero : ∀ j ∈ Finset.Icc (-15 : ℤ) 15, j ∉ Finset.Icc (-14 : ℤ) 14 →
        c j * freqChar (1 + j) s = 0 := by
      intro j hj hjout
      have hbig : 14 < j.natAbs := by
        simp only [Finset.mem_Icc] at hj hjout
        omega
      simp [hc j hbig]
    rw [← Finset.sum_subset hsub hzero]
    refine Eq.trans
      (Finset.sum_nbij' (fun j : ℤ => j + 1) (fun m : ℤ => m - 1)
        (f := fun j => c j * freqChar (1 + j) s)
        (g := fun m => c (m - 1) * freqChar m s)
        (s := Finset.Icc (-14 : ℤ) 14) (t := Finset.Icc (-13 : ℤ) 15)
        ?_ ?_ ?_ ?_ ?_) ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro j hj; ring
    · intro m hm; ring
    · intro j hj
      have hre : (j + 1) - 1 = j := by ring
      have hadd : (1 : ℤ) + j = j + 1 := by ring
      rw [hre, hadd]
    · have himage : Finset.Icc (-13 : ℤ) 15 ⊆ Finset.Icc (-15 : ℤ) 15 := by
        intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      refine Finset.sum_subset himage ?_
      intro m hm hmout
      have hbig : 14 < (m - 1).natAbs := by
        simp only [Finset.mem_Icc] at hm hmout
        omega
      simp [hc _ hbig]

lemma factor_trigEval (a : ℕ) (s : ℝ) :
    trigEval (factorCoeff a) s =
      2 - exp (-I * Real.pi * (a : ℝ) / 18) * freqChar 1 s
        - exp (I * Real.pi * (a : ℝ) / 18) * freqChar (-1) s := by
  unfold trigEval
  have hsub : Finset.Icc (-1 : ℤ) 1 ⊆ Finset.Icc (-15 : ℤ) 15 := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · have hthree : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    rw [hthree]
    simp [factorCoeff, freqChar_zero, Finset.sum_insert, Finset.sum_pair]
    ring
  · intro k hk hkout
    have hk0 : k ≠ 0 := by
      intro h
      apply hkout
      simp [h]
    have hk1 : k ≠ 1 := by
      intro h
      apply hkout
      simp [h]
    have hkm : k ≠ -1 := by
      intro h
      apply hkout
      simp [h]
    simp [factorCoeff, hk0, hk1, hkm]

/-- `(2 sin κ(s - a))²` is the frequency polynomial `factorCoeff a`. -/
lemma factor_eval (a : ℕ) (s : ℝ) :
    ((2 * Real.sin (minorantKappa * (s - a))) ^ 2 : ℂ) = trigEval (factorCoeff a) s := by
  rw [factor_trigEval]
  have hsin : ((2 * Real.sin (minorantKappa * (s - a))) ^ 2 : ℂ) =
      (2 * sin ((minorantKappa * (s - a) : ℝ) : ℂ)) ^ 2 := by
    rw [← Complex.ofReal_sin]
  rw [hsin]
  set θ : ℂ := ((minorantKappa * (s - a) : ℝ) : ℂ)
  have hθ : 2 * I * θ = I * Real.pi * ((s - a : ℝ) : ℂ) / 18 := by
    simp only [θ, minorantKappa]
    push_cast
    ring
  have hsq : (2 * sin θ) ^ 2 = 2 - exp (2 * I * θ) - exp (-(2 * I * θ)) := by
    rw [sin_of_exp]
    have hpow : (2 * (((exp (θ * I))⁻¹ - exp (θ * I)) * I / 2)) ^ 2 =
        -((exp (θ * I))⁻¹ - exp (θ * I)) ^ 2 := by ring_nf; rw [I_sq]; ring
    rw [hpow]
    have hsq1 : exp (θ * I) ^ 2 = exp (2 * I * θ) := by
      rw [pow_two, ← exp_add]; congr 1; ring
    have hsq2 : (exp (θ * I))⁻¹ ^ 2 = exp (-(2 * I * θ)) := by
      rw [← exp_neg, pow_two, ← exp_add]; congr 1; ring
    rw [sub_sq, hsq1, hsq2]
    have hcancel : (exp (θ * I))⁻¹ * exp (θ * I) = 1 := inv_mul_cancel₀ (exp_ne_zero _)
    have hassoc : (2 : ℂ) * (exp (θ * I))⁻¹ * exp (θ * I) =
        2 * ((exp (θ * I))⁻¹ * exp (θ * I)) := by ring
    rw [hassoc, hcancel]
    ring
  rw [hsq, hθ]
  have hpos : exp (I * Real.pi * ((s - a : ℝ) : ℂ) / 18) =
      freqChar 1 s * exp (-I * Real.pi * (a : ℝ) / 18) := by
    unfold freqChar
    rw [← exp_add]
    congr 1
    push_cast
    ring
  have hneg : exp (-(I * Real.pi * ((s - a : ℝ) : ℂ) / 18)) =
      freqChar (-1) s * exp (I * Real.pi * (a : ℝ) / 18) := by
    unfold freqChar
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [hpos, hneg]
  ring

/-- Multiplying by one sine-square factor is convolution against `factorCoeff`. -/
lemma eval_conv_factor {c : ℤ → ℂ} (hc : supported c 14) (a : ℕ) (s : ℝ) :
    trigEval (factorCoeff a) s * trigEval c s = trigEval (conv (factorCoeff a) c) s := by
  rw [factor_trigEval]
  have hconv : trigEval (conv (factorCoeff a) c) s =
      trigEval (fun j => 2 * c j
        - exp (-I * Real.pi * (a : ℝ) / 18) * c (j - 1)
        - exp (I * Real.pi * (a : ℝ) / 18) * c (j + 1)) s := by
    congr 1
    funext j
    exact conv_factor a c j
  rw [hconv]
  have h0 : freqChar 0 s = 1 := freqChar_zero s
  have hshift1 := eval_shift hc 1 (Or.inr rfl) s
  have hshiftm := eval_shift hc (-1) (Or.inl rfl) s
  -- `2 * trigEval c = (2 * freqChar 0) * trigEval c`, and the shifts match convolution.
  have hlin : trigEval (fun j =>
      2 * c j - exp (-I * Real.pi * (a : ℝ) / 18) * c (j - 1)
        - exp (I * Real.pi * (a : ℝ) / 18) * c (j + 1)) s =
      2 * trigEval c s
        - exp (-I * Real.pi * (a : ℝ) / 18) * trigEval (fun j => c (j - 1)) s
        - exp (I * Real.pi * (a : ℝ) / 18) * trigEval (fun j => c (j + 1)) s := by
    simp_rw [sub_eq_add_neg]
    -- expand by linearity in three steps
    unfold trigEval
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, add_mul, sub_mul, mul_assoc,
      Finset.mul_sum]
  have hplus : (fun j : ℤ => c (j + 1)) = fun j => c (j - (-1)) := by
    funext j
    ring_nf
  rw [hlin, hplus, ← hshift1, ← hshiftm]
  ring

def residueList : List ℕ :=
  [0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]

lemma residueList_nodup : residueList.Nodup := by decide

lemma residueList_toFinset : residueList.toFinset = shellResidues := by decide

lemma residueList_length : residueList.length = 15 := by decide

/-- The unit coefficient, evaluation `1`. -/
def unitCoeff (j : ℤ) : ℂ := if j = 0 then 1 else 0

lemma unit_supported : supported unitCoeff 0 := by
  intro j hj
  have hj0 : j ≠ 0 := by
    intro h
    simp [h] at hj
  simp [unitCoeff, hj0]

lemma unit_eval (s : ℝ) : trigEval unitCoeff s = 1 := by
  unfold trigEval
  have hsub : ({0} : Finset ℤ) ⊆ Finset.Icc (-15 : ℤ) 15 := by
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [hk]
  rw [← Finset.sum_subset hsub]
  · simp [unitCoeff, freqChar_zero]
  · intro k hk hkout
    have hk0 : k ≠ 0 := by
      intro h
      apply hkout
      simp [h]
    simp [unitCoeff, hk0]

noncomputable def foldCoeff : List ℕ → ℤ → ℂ
  | [] => unitCoeff
  | a :: as => conv (factorCoeff a) (foldCoeff as)

lemma fold_supported (L : List ℕ) (hL : L.length ≤ 15) :
    supported (foldCoeff L) L.length := by
  induction L with
  | nil =>
    simp [foldCoeff, List.length_nil]
    exact unit_supported
  | cons a as ih =>
    have htail : as.length ≤ 15 := by simp at hL; omega
    have hsum : 1 + as.length ≤ 15 := by simp at hL; omega
    have hc : supported (factorCoeff a) 1 := factor_supported a
    have hd : supported (foldCoeff as) as.length := ih htail
    have hconv : supported (conv (factorCoeff a) (foldCoeff as)) (1 + as.length) := by
      intro j hj
      unfold conv
      apply Finset.sum_eq_zero
      intro k hk
      by_cases hkp : 1 < k.natAbs
      · simp [hc k hkp]
      · have hkLe : k.natAbs ≤ 1 := Nat.le_of_not_lt hkp
        have hdist : as.length < (j - k).natAbs := by
          have htri : j.natAbs ≤ (j - k).natAbs + k.natAbs := by
            simpa [sub_add_cancel] using Int.natAbs_add_le (j - k) k
          omega
        simp [hd _ hdist]
    simpa [foldCoeff, Nat.add_comm] using hconv

lemma fold_eval (L : List ℕ) (hL : L.length ≤ 15) (s : ℝ) :
    ((L.map (fun a : ℕ => ((2 * Real.sin (minorantKappa * (s - a))) ^ 2 : ℝ))).prod : ℂ) =
      trigEval (foldCoeff L) s := by
  induction L with
  | nil =>
    simp [foldCoeff, unit_eval]
  | cons a as ih =>
    have htail : as.length ≤ 14 := by simp at hL; omega
    have htail15 : as.length ≤ 15 := by omega
    have hsup : supported (foldCoeff as) 14 := by
      have h := fold_supported as htail15
      intro j hj
      exact h j (by omega)
    have hmul : (((a :: as).map (fun b : ℕ =>
        ((2 * Real.sin (minorantKappa * (s - b))) ^ 2 : ℝ))).prod : ℂ) =
        ((2 * Real.sin (minorantKappa * (s - a))) ^ 2 : ℂ) *
          ((as.map (fun b : ℕ => ((2 * Real.sin (minorantKappa * (s - b))) ^ 2 : ℝ))).prod : ℂ) := by
      simp [List.map_cons, List.prod_cons, Complex.ofReal_mul]
    rw [hmul, factor_eval, ih htail15, eval_conv_factor hsup, foldCoeff]

/-- Fourier expansion of `P` on frequencies `-15, …, 15`. -/
theorem minorantP_fourier (s : ℝ) :
    (minorantP s : ℂ) = trigEval (foldCoeff residueList) s := by
  unfold minorantP
  rw [← residueList_toFinset]
  have hlist := List.prod_toFinset
    (fun a : ℕ => (2 * Real.sin (minorantKappa * (s - a))) ^ 2) residueList_nodup
  rw [hlist]
  exact fold_eval residueList (by simpa [residueList_length]) s

/-- Coefficient `P_j`. -/
noncomputable def minorantPCoeff (j : ℤ) : ℂ := foldCoeff residueList j

lemma minorantPCoeff_supported : supported minorantPCoeff 15 := by
  unfold minorantPCoeff
  exact fold_supported residueList (by simpa [residueList_length])

lemma factor_conj (a : ℕ) (j : ℤ) : factorCoeff a (-j) = star (factorCoeff a j) := by
  by_cases h0 : j = 0
  · subst h0
    simp [factorCoeff]
  · by_cases h1 : j = 1
    · subst h1
      simp only [factorCoeff, show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide,
        show (1 : ℤ) ≠ 0 by decide, if_false, if_true]
      rw [star_neg]
      congr 1
      have harg : star ((-I * Real.pi * (a : ℝ)) / 18) = I * Real.pi * (a : ℝ) / 18 := by
        simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [← harg]
      exact exp_conj _
    · by_cases hm : j = -1
      · subst hm
        simp only [factorCoeff, neg_neg, show (1 : ℤ) ≠ 0 by decide, show (1 : ℤ) ≠ -1 by decide,
          show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, if_false, if_true]
        rw [star_neg]
        congr 1
        have harg : star ((I * Real.pi * (a : ℝ)) / 18) = (-I * Real.pi * (a : ℝ)) / 18 := by
          simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal]
        rw [← harg]
        exact exp_conj _
      · have h0' : -j ≠ 0 := by intro h; exact h0 (by omega)
        have h1' : -j ≠ 1 := by intro h; exact hm (by omega)
        have hm' : -j ≠ -1 := by intro h; exact h1 (by omega)
        simp [factorCoeff, h0, h1, hm, h0', h1', hm']

lemma conv_conj {c d : ℤ → ℂ}
    (hc : ∀ j : ℤ, c (-j) = star (c j)) (hd : ∀ j : ℤ, d (-j) = star (d j)) (j : ℤ) :
    conv c d (-j) = star (conv c d j) := by
  unfold conv
  rw [star_sum]
  refine Eq.symm <| Finset.sum_nbij' (fun k : ℤ => -k) (fun k : ℤ => -k)
      (s := Finset.Icc (-15 : ℤ) 15) (t := Finset.Icc (-15 : ℤ) 15)
      (f := fun k => star (c k * d (j - k)))
      (g := fun k => c k * d (-j - k)) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; ring
  · intro k hk; ring
  · intro k hk
    rw [star_mul, mul_comm, ← hc k, ← hd (j - k)]
    congr 1
    ring_nf

lemma fold_conj (L : List ℕ) : ∀ j : ℤ, foldCoeff L (-j) = star (foldCoeff L j) := by
  induction L with
  | nil =>
    intro j
    by_cases h : j = 0
    · simp [foldCoeff, unitCoeff, h]
    · have h' : -j ≠ 0 := by intro hz; exact h (by omega)
      simp [foldCoeff, unitCoeff, h, h']
  | cons a as ih =>
    intro j
    simpa [foldCoeff] using conv_conj (factor_conj a) ih j

lemma minorantPCoeff_conj (j : ℤ) : minorantPCoeff (-j) = star (minorantPCoeff j) := by
  unfold minorantPCoeff
  exact fold_conj residueList j

/-- `P` vanishes on every shell residue. -/
lemma minorantP_residue (a : ℕ) (ha : a ∈ shellResidues) : minorantP (a : ℝ) = 0 := by
  unfold minorantP
  exact Finset.prod_eq_zero ha (by simp [minorantKappa, Real.sin_zero])

/-- Folded weight `b_j = 2 - 1_{j = 0}`. -/
def foldWeight (j : ℤ) : ℂ := if j = 0 then 1 else 2

lemma pair_re (z : ℂ) : z + star z = ((2 * z.re : ℝ) : ℂ) := by
  simpa [two_mul, Complex.star_def] using Complex.add_conj z

lemma freq_pair (c : ℤ → ℂ) (hsym : ∀ j : ℤ, c (-j) = star (c j)) (j : ℤ) (s : ℝ) :
    c j * freqChar j s + c (-j) * freqChar (-j) s =
      (((2 * (c j * freqChar j s).re : ℝ) : ℂ)) := by
  rw [hsym j, freqChar_neg]
  rw [show star (c j) * star (freqChar j s) = star (c j * freqChar j s) by
    rw [star_mul, mul_comm]]
  exact pair_re _

end Hyperu.Minorant
