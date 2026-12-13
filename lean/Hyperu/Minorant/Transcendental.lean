module

public import Hyperu.Minorant.Interval
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/-!
# Enclosures of `arctan` and `π`.

`arctan(1/q)` is the alternating series `∑ (-1)^k / ((2k+1) q^{2k+1})`. An even
partial sum lies below the sum, and the next positive term lies above it. Machin's
formula turns two such enclosures into an enclosure of `π`.
-/

open Finset
open scoped Interval

namespace Hyperu.Minorant.Enclosure

/-- Denominator `(2k+1) q^{2k+1}`. -/
def atanDenom (q k : ℕ) : ℤ := ((2 * k + 1) * q ^ (2 * k + 1) : ℕ)

lemma atanDenom_pos {q k : ℕ} (hq : 0 < q) : 0 < atanDenom q k := by
  unfold atanDenom
  positivity

/-- One positive term of the series for `arctan(1/q)`. -/
def atanTerm (q k : ℕ) (hq : 2 ≤ q) : Enclosure :=
  ofRat 1 (atanDenom q k) (atanDenom_pos (by omega))

/-- The real term `1 / ((2k+1) q^{2k+1})`. -/
noncomputable def atanTermReal (q k : ℕ) : ℝ :=
  1 / ((2 * (k : ℝ) + 1) * (q : ℝ) ^ (2 * k + 1))

lemma atanTerm_holds {q k : ℕ} (hq : 2 ≤ q) :
    (atanTerm q k hq).holds (atanTermReal q k) := by
  have h := ofRat_holds 1 (atanDenom q k) (atanDenom_pos (q := q) (k := k) (by omega))
  have heq : (1 : ℝ) / atanDenom q k = atanTermReal q k := by
    unfold atanTermReal atanDenom
    push_cast
    ring
  simpa [atanTerm, heq] using h

lemma atanTermReal_nonneg {q k : ℕ} (hq : 1 ≤ q) : 0 ≤ atanTermReal q k := by
  unfold atanTermReal
  positivity

lemma atanTerm_hi_nonneg {q k : ℕ} (hq : 2 ≤ q) : 0 ≤ (atanTerm q k hq).hi := by
  have h := atanTerm_holds (q := q) (k := k) hq
  have hhi : 0 ≤ ((atanTerm q k hq).hi : ℝ) / scale :=
    le_trans (atanTermReal_nonneg (by omega)) h.2
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hmul : 0 ≤ ((atanTerm q k hq).hi : ℝ) := by
    have := mul_nonneg hhi hs.le
    simpa [div_mul_cancel₀ _ hs.ne'] using this
  exact_mod_cast hmul

lemma atanTermReal_antitone {q : ℕ} (hq : 2 ≤ q) : Antitone (atanTermReal q) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hden₁ : 0 < (2 * (k : ℝ) + 1) * (q : ℝ) ^ (2 * k + 1) := by positivity
  have hden₂ : 0 < (2 * ((k + 1 : ℕ) : ℝ) + 1) * (q : ℝ) ^ (2 * (k + 1) + 1) := by positivity
  rw [atanTermReal, atanTermReal, one_div_le_one_div hden₂ hden₁]
  have hpow : (q : ℝ) ^ (2 * (k + 1) + 1) = (q : ℝ) ^ (2 * k + 1) * (q : ℝ) ^ 2 := by
    have : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
    rw [this, pow_add]
  rw [hpow]
  have hcoeff : (2 * (k : ℝ) + 1) ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * (q : ℝ) ^ 2 := by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hsq : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have hsucc : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_cast
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hq0.le (2 * k + 1))
  convert hmul using 1 <;> ring

/-- Alternating partial sum of the first `n` terms. -/
def altSum (q : ℕ) (hq : 2 ≤ q) : ℕ → Enclosure
  | 0 => ofInt 0
  | n + 1 =>
    if Even n then (altSum q hq n).add (atanTerm q n hq)
    else (altSum q hq n).sub (atanTerm q n hq)

lemma altSum_holds {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (altSum q hq n).holds (∑ i ∈ range n, (-1 : ℝ) ^ i * atanTermReal q i) := by
  induction n with
  | zero =>
    simp only [altSum, sum_range_zero]
    simpa using ofInt_holds (0 : ℤ)
  | succ n ih =>
    rw [sum_range_succ, altSum]
    by_cases hn : Even n
    · rw [if_pos hn]
      have hsign : (-1 : ℝ) ^ n = 1 := Even.neg_one_pow hn
      simpa [hsign] using add_holds ih (atanTerm_holds hq)
    · rw [if_neg hn]
      have hsign : (-1 : ℝ) ^ n = -1 := Odd.neg_one_pow (Nat.not_even_iff_odd.mp hn)
      simpa [hsign, sub_eq_add_neg] using sub_holds ih (atanTerm_holds hq)

/-- The interval from `0` up to the upper endpoint of `J`. -/
def zeroTo (J : Enclosure) (h : 0 ≤ J.hi) : Enclosure where
  lo := 0
  hi := J.hi
  lo_le_hi := h

lemma zeroTo_holds {J : Enclosure} {x y : ℝ} (hhi : 0 ≤ J.hi) (hy : J.holds y)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) : (zeroTo J hhi).holds x := by
  unfold holds zeroTo
  refine ⟨?_, hxy.trans hy.2⟩
  simpa using hx0

lemma arctan_series_tendsto {q : ℕ} (hq : 2 ≤ q) :
    Filter.Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * atanTermReal q i) Filter.atTop
      (nhds (Real.arctan ((q : ℝ)⁻¹))) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hx : ‖(q : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by exact_mod_cast (show 0 < q by omega)))]
    exact inv_lt_one_of_one_lt₀ hq1
  have hterm : ∀ i, (-1 : ℝ) ^ i * ((q : ℝ)⁻¹) ^ (2 * i + 1) / ↑(2 * i + 1) =
      (-1) ^ i * atanTermReal q i := by
    intro i
    unfold atanTermReal
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [inv_pow, div_eq_mul_inv]
    field_simp [hq0]
    norm_cast
  have hsum := (Real.hasSum_arctan (x := (q : ℝ)⁻¹) hx).tendsto_sum_nat
  have hfun : (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * ((q : ℝ)⁻¹) ^ (2 * i + 1) / ↑(2 * i + 1)) =
      fun n => ∑ i ∈ range n, (-1) ^ i * atanTermReal q i := by
    funext n
    refine sum_congr rfl fun i _ => (hterm i)
  exact hfun ▸ hsum

/-- Enclosure of `arctan(1/q)` from `2k` series terms and the next positive remainder. -/
def arctanEnc (q k : ℕ) (hq : 2 ≤ q) : Enclosure :=
  (altSum q hq (2 * k)).add (zeroTo (atanTerm q (2 * k) hq) (atanTerm_hi_nonneg hq))

/-- `arctan(1/q)` lies between an even partial sum and that sum plus the next term. -/
theorem arctanEnc_holds {q k : ℕ} (hq : 2 ≤ q) :
    (arctanEnc q k hq).holds (Real.arctan ((q : ℝ)⁻¹)) := by
  have htend := arctan_series_tendsto hq
  have hanti := atanTermReal_antitone hq
  have hlow := hanti.alternating_series_le_tendsto htend k
  have hhigh := hanti.tendsto_le_alternating_series htend k
  have hsum := altSum_holds hq (2 * k)
  have hnext := atanTerm_holds (q := q) (k := 2 * k) hq
  have hgap : 0 ≤ Real.arctan ((q : ℝ)⁻¹) -
      ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * atanTermReal q i := by linarith
  have hgap' : Real.arctan ((q : ℝ)⁻¹) -
      ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * atanTermReal q i ≤ atanTermReal q (2 * k) := by
    have hodd : ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * atanTermReal q i =
        (∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * atanTermReal q i) + atanTermReal q (2 * k) := by
      rw [sum_range_succ]
      simp
    linarith
  have hzero := zeroTo_holds (atanTerm_hi_nonneg hq) hnext hgap hgap'
  simpa [arctanEnc, add_sub_cancel] using add_holds hsum hzero

/-- Machin enclosure of `π`, for any number of series terms. -/
def piEnclosure (k5 k239 : ℕ) : Enclosure :=
  ((ofInt 16).mul (arctanEnc 5 k5 (by omega))).sub
    ((ofInt 4).mul (arctanEnc 239 k239 (by omega)))

theorem piEnclosure_holds (k5 k239 : ℕ) : (piEnclosure k5 k239).holds Real.pi := by
  have hmachin : Real.pi = 16 * Real.arctan (5 : ℝ)⁻¹ - 4 * Real.arctan (239 : ℝ)⁻¹ := by
    have := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
    linarith
  rw [hmachin, piEnclosure]
  simpa using sub_holds (mul_holds (ofInt_holds 16) (arctanEnc_holds (q := 5) (k := k5) (by omega)))
    (mul_holds (ofInt_holds 4) (arctanEnc_holds (q := 239) (k := k239) (by omega)))

/-!
## The exponential

On `[0, 1/4]` the Taylor tail after any number of terms is at most twice the first omitted
term, because consecutive terms shrink by a factor of at most `1/4`. Squaring the enclosure
recovers the exponential of a doubled argument, and the reciprocal recovers a negative one.
-/

/-- The term `x^n / n!`. -/
noncomputable def expTerm (x : ℝ) (n : ℕ) : ℝ := x ^ n / Nat.factorial n

lemma exp_eq_series (x : ℝ) : Real.exp x = ∑' n, expTerm x n := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine tsum_congr fun n => ?_
  simp only [expTerm, smul_eq_mul, div_eq_mul_inv]
  ring

lemma expTerm_succ (x : ℝ) (n : ℕ) :
    expTerm x (n + 1) = x / (n + 1) * expTerm x n := by
  unfold expTerm
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, div_eq_mul_inv]
  field_simp
  norm_cast

lemma expTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ expTerm x n := by
  unfold expTerm
  exact div_nonneg (pow_nonneg hx n) (by exact_mod_cast (Nat.factorial_pos n).le)

lemma sum_expTerm_le_exp {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ n ∈ range N, expTerm x n ≤ Real.exp x := by
  have hsumm : Summable (expTerm x) := by
    unfold expTerm
    exact Real.summable_pow_div_factorial x
  rw [exp_eq_series]
  exact hsumm.sum_le_tsum (range N) (fun n _ => expTerm_nonneg hx n)

lemma expTerm_le_geometric {x : ℝ} (hx : 0 ≤ x) (N k : ℕ) :
    expTerm x (N + k) ≤ expTerm x N * (x / (N + 1)) ^ k := by
  induction k with
  | zero => simp [expTerm]
  | succ k ih =>
    have hstep := expTerm_succ x (N + k)
    have hden : (N + 1 : ℝ) ≤ (N + k + 1 : ℝ) := by norm_cast; omega
    have hratio : x / (N + k + 1 : ℝ) ≤ x / (N + 1 : ℝ) := by
      rcases hx.eq_or_lt with rfl | hxpos
      · simp
      · exact div_le_div_of_nonneg_left hx (by positivity) hden
    calc
      expTerm x (N + (k + 1)) = x / (N + k + 1 : ℝ) * expTerm x (N + k) := by
        rw [show N + (k + 1) = N + k + 1 by omega]
        convert hstep using 2
        norm_cast
      _ ≤ x / (N + 1 : ℝ) * expTerm x (N + k) :=
        mul_le_mul_of_nonneg_right hratio (expTerm_nonneg hx _)
      _ ≤ x / (N + 1 : ℝ) * (expTerm x N * (x / (N + 1)) ^ k) :=
        mul_le_mul_of_nonneg_left ih (div_nonneg hx (by positivity))
      _ = expTerm x N * (x / (N + 1)) ^ (k + 1) := by ring

/-- On `[0, 1/4]`, the omitted tail is at most twice its first term. -/
theorem exp_tail_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) (N : ℕ) :
    Real.exp x - ∑ n ∈ range N, expTerm x n ≤ 2 * expTerm x N := by
  have hsumm : Summable (expTerm x) := by
    unfold expTerm
    exact Real.summable_pow_div_factorial x
  have htail : Real.exp x - ∑ n ∈ range N, expTerm x n = ∑' k, expTerm x (k + N) := by
    rw [exp_eq_series, ← hsumm.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right]
  have hr : x / (N + 1) ≤ 1 / 4 := by
    have hden : (1 : ℝ) ≤ N + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    exact le_trans (div_le_self hx0 hden) hx
  have hr1 : x / (N + 1) < 1 := lt_of_le_of_lt hr (by norm_num)
  have hr0 : 0 ≤ x / (N + 1) := div_nonneg hx0 (by positivity)
  have hterm : ∀ k, expTerm x (k + N) ≤ expTerm x N * (x / (N + 1)) ^ k := by
    intro k
    simpa [add_comm] using expTerm_le_geometric hx0 N k
  have hgeom : Summable fun k : ℕ => expTerm x N * (x / (N + 1)) ^ k := by
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hcmp := (hsumm.comp_injective (add_left_injective N)).tsum_le_tsum hterm hgeom
  have hclosed : ∑' k, expTerm x N * (x / (N + 1)) ^ k =
      expTerm x N * (1 - x / (N + 1))⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hfactor : (1 - x / (N + 1))⁻¹ ≤ 2 := by
    have hden : 3 / 4 ≤ 1 - x / (N + 1) := by linarith
    have hpos : 0 < 1 - x / (N + 1) := by linarith
    have hinv : (1 - x / (N + 1))⁻¹ ≤ (3 / 4)⁻¹ := by
      exact inv_anti₀ (by norm_num) hden
    norm_num at hinv
    linarith
  calc
    Real.exp x - ∑ n ∈ range N, expTerm x n = ∑' k, expTerm x (k + N) := htail
    _ ≤ ∑' k, expTerm x N * (x / (N + 1)) ^ k := hcmp
    _ = expTerm x N * (1 - x / (N + 1))⁻¹ := hclosed
    _ ≤ expTerm x N * 2 := by gcongr; exact expTerm_nonneg hx0 N
    _ = 2 * expTerm x N := by ring

/-- Squaring an enclosure of `exp y` encloses `exp (2y)`. -/
theorem exp_double {I : Enclosure} {y : ℝ} (hI : I.holds (Real.exp y)) :
    (I.mul I).holds (Real.exp (2 * y)) := by
  have hmul : Real.exp (2 * y) = Real.exp y * Real.exp y := by
    rw [← Real.exp_add]
    ring_nf
  simpa [hmul] using mul_holds hI hI

/-- A positive enclosure of `exp x` inverts to an enclosure of `exp (-x)`. -/
theorem exp_neg_of_pos {I : Enclosure} {x : ℝ} (hlo : 0 < I.lo) (hI : I.holds (Real.exp x)) :
    (I.invPos hlo).holds (Real.exp (-x)) := by
  rw [Real.exp_neg]
  exact invPos_holds hlo hI

/-!
## Sine and cosine

After four halvings an argument of size at most `4` has absolute value at most `1/4`, and there
the Taylor terms decrease. The double-angle formulae climb back, and both functions are unchanged
by subtracting an integer multiple of `2π`.
-/

noncomputable def cosTerm (x : ℝ) (n : ℕ) : ℝ := x ^ (2 * n) / Nat.factorial (2 * n)

noncomputable def sinTerm (x : ℝ) (n : ℕ) : ℝ := x ^ (2 * n + 1) / Nat.factorial (2 * n + 1)

lemma cosTerm_antitone {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) : Antitone (cosTerm x) := by
  refine antitone_nat_of_succ_le fun n => ?_
  unfold cosTerm
  have hfac : Nat.factorial (2 * (n + 1)) =
      (2 * n + 1) * (2 * n + 2) * Nat.factorial (2 * n) := by
    have : 2 * (n + 1) = (2 * n).succ.succ := by omega
    rw [this, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hpow : x ^ (2 * (n + 1)) = x ^ (2 * n) * x ^ 2 := by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
  have hx2 : x ^ 2 ≤ (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) := by
    have hsq : x ^ 2 ≤ 1 / 16 := by nlinarith
    have hpair : (1 / 16 : ℝ) ≤ (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) := by nlinarith
    exact le_trans hsq hpair
  rw [hpow, hfac, div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.factorial_pos _)]
  push_cast
  have hbase := mul_le_mul_of_nonneg_left hx2 (pow_nonneg hx0 (2 * n))
  have hfact := mul_le_mul_of_nonneg_right hbase (Nat.cast_nonneg (Nat.factorial (2 * n)))
  linarith

lemma sinTerm_antitone {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) : Antitone (sinTerm x) := by
  refine antitone_nat_of_succ_le fun n => ?_
  unfold sinTerm
  have hfac : Nat.factorial (2 * (n + 1) + 1) =
      (2 * n + 2) * (2 * n + 3) * Nat.factorial (2 * n + 1) := by
    have : 2 * (n + 1) + 1 = (2 * n + 1).succ.succ := by omega
    rw [this, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hpow : x ^ (2 * (n + 1) + 1) = x ^ (2 * n + 1) * x ^ 2 := by
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega, pow_add]
  have hx2 : x ^ 2 ≤ (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3) := by
    have hsq : x ^ 2 ≤ 1 / 16 := by nlinarith
    have hpair : (1 / 16 : ℝ) ≤ (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3) := by nlinarith
    exact le_trans hsq hpair
  rw [hpow, hfac, div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.factorial_pos _)]
  push_cast
  have hbase := mul_le_mul_of_nonneg_left hx2 (pow_nonneg hx0 (2 * n + 1))
  have hfact := mul_le_mul_of_nonneg_right hbase (Nat.cast_nonneg (Nat.factorial (2 * n + 1)))
  linarith

lemma cos_series_tendsto (x : ℝ) :
    Filter.Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * cosTerm x i) Filter.atTop
      (nhds (Real.cos x)) := by
  have hfun : (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * x ^ (2 * i) / ↑(Nat.factorial (2 * i))) =
      fun n => ∑ i ∈ range n, (-1) ^ i * cosTerm x i := by
    funext n
    refine sum_congr rfl fun i _ => ?_
    simpa [cosTerm] using mul_div_assoc ((-1 : ℝ) ^ i) (x ^ (2 * i))
      (↑(Nat.factorial (2 * i)))
  exact hfun ▸ (Real.hasSum_cos x).tendsto_sum_nat

lemma sin_series_tendsto (x : ℝ) :
    Filter.Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * sinTerm x i) Filter.atTop
      (nhds (Real.sin x)) := by
  have hfun : (fun n => ∑ i ∈ range n,
      (-1 : ℝ) ^ i * x ^ (2 * i + 1) / ↑(Nat.factorial (2 * i + 1))) =
      fun n => ∑ i ∈ range n, (-1) ^ i * sinTerm x i := by
    funext n
    refine sum_congr rfl fun i _ => ?_
    simpa [sinTerm] using mul_div_assoc ((-1 : ℝ) ^ i) (x ^ (2 * i + 1))
      (↑(Nat.factorial (2 * i + 1)))
  exact hfun ▸ (Real.hasSum_sin x).tendsto_sum_nat

theorem cos_taylor_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) (k : ℕ) :
    (∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * cosTerm x i) ≤ Real.cos x ∧
      Real.cos x ≤ (∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * cosTerm x i) + cosTerm x (2 * k) := by
  have hlow := (cosTerm_antitone hx0 hx).alternating_series_le_tendsto (cos_series_tendsto x) k
  have hhigh := (cosTerm_antitone hx0 hx).tendsto_le_alternating_series (cos_series_tendsto x) k
  refine ⟨hlow, ?_⟩
  have hsplit : ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * cosTerm x i =
      (∑ i ∈ range (2 * k), (-1) ^ i * cosTerm x i) + cosTerm x (2 * k) := by
    rw [sum_range_succ]
    simp
  linarith

theorem sin_taylor_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) (k : ℕ) :
    (∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * sinTerm x i) ≤ Real.sin x ∧
      Real.sin x ≤ (∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * sinTerm x i) + sinTerm x (2 * k) := by
  have hlow := (sinTerm_antitone hx0 hx).alternating_series_le_tendsto (sin_series_tendsto x) k
  have hhigh := (sinTerm_antitone hx0 hx).tendsto_le_alternating_series (sin_series_tendsto x) k
  refine ⟨hlow, ?_⟩
  have hsplit : ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * sinTerm x i =
      (∑ i ∈ range (2 * k), (-1) ^ i * sinTerm x i) + sinTerm x (2 * k) := by
    rw [sum_range_succ]
    simp
  linarith

theorem sin_double {S C : Enclosure} {y : ℝ} (hs : S.holds (Real.sin y)) (hc : C.holds (Real.cos y)) :
    ((ofInt 2).mul (S.mul C)).holds (Real.sin (2 * y)) := by
  rw [Real.sin_two_mul]
  simpa [mul_assoc] using mul_holds (ofInt_holds 2) (mul_holds hs hc)

theorem cos_double {S C : Enclosure} {y : ℝ}
    (hs : S.holds (Real.sin y)) (hc : C.holds (Real.cos y)) :
    ((C.mul C).sub (S.mul S)).holds (Real.cos (2 * y)) := by
  have hcos : Real.cos (2 * y) = Real.cos y * Real.cos y - Real.sin y * Real.sin y := by
    rw [Real.cos_two_mul', sq, sq]
  simpa [hcos] using sub_holds (mul_holds hc hc) (mul_holds hs hs)

theorem sin_sub_two_pi (x : ℝ) (n : ℕ) : Real.sin (x - 2 * n * Real.pi) = Real.sin x := by
  simpa [mul_assoc, mul_left_comm, mul_comm] using Real.sin_sub_nat_mul_two_pi x n

theorem cos_sub_two_pi (x : ℝ) (n : ℕ) : Real.cos (x - 2 * n * Real.pi) = Real.cos x := by
  simpa [mul_assoc, mul_left_comm, mul_comm] using Real.cos_sub_nat_mul_two_pi x n

/-- `exp(x + iy) = exp(x) (cos y + i sin y)`. -/
theorem cexp_add_mul_I (x y : ℝ) :
    Complex.exp (x + y * Complex.I) =
      Complex.exp x * (Complex.cos y + Complex.sin y * Complex.I) :=
  Complex.exp_add_mul_I x y

end Hyperu.Minorant.Enclosure
