module

public import Hyperu.Minorant.Transcendental

@[expose] public section

/-!
# Enclosures of `sin` and `cos` at rational multiples of `π`.

On `[0, 1/4]` the Taylor partial sums enclose sine and cosine. Four double-angle
steps lift an enclosure of `π m / 576` to one of `sin(π m / 36)` and `cos(π m / 36)`.
-/

open Finset

namespace Hyperu.Minorant.Enclosure

/-- Repeated product, with the zeroth power equal to `1`. -/
def mulPow (I : Enclosure) : ℕ → Enclosure
  | 0 => ofInt 1
  | n + 1 => (mulPow I n).mul I

lemma mulPow_holds {I : Enclosure} {x : ℝ} (hx : I.holds x) :
    ∀ n, (mulPow I n).holds (x ^ n)
  | 0 => by simpa [mulPow] using ofInt_holds 1
  | n + 1 => by
      rw [mulPow, pow_succ]
      exact mul_holds (mulPow_holds hx n) hx

lemma fact_div_pos (n : ℕ) : 0 < (ofInt (Nat.factorial n)).lo ∨ (ofInt (Nat.factorial n)).hi < 0 :=
  Or.inl (by
    have hfac : (0 : ℤ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
    have : 0 < (Nat.factorial n : ℤ) * scale := mul_pos hfac scale_pos
    simpa [ofInt] using this)

/-- `x^{2n+1} / (2n+1)!` enclosed from an enclosure of `x`. -/
def sinTermEnc (I : Enclosure) (n : ℕ) : Enclosure :=
  (mulPow I (2 * n + 1)).div (ofInt (Nat.factorial (2 * n + 1))) (fact_div_pos _)

/-- `x^{2n} / (2n)!` enclosed from an enclosure of `x`. -/
def cosTermEnc (I : Enclosure) (n : ℕ) : Enclosure :=
  (mulPow I (2 * n)).div (ofInt (Nat.factorial (2 * n))) (fact_div_pos _)

lemma sinTermEnc_holds {I : Enclosure} {x : ℝ} (hx : I.holds x) (n : ℕ) :
    (sinTermEnc I n).holds (sinTerm x n) := by
  unfold sinTermEnc sinTerm
  simpa [div_eq_mul_inv] using
    div_holds (fact_div_pos _) (mulPow_holds hx (2 * n + 1)) (ofInt_holds (Nat.factorial (2 * n + 1)))

lemma cosTermEnc_holds {I : Enclosure} {x : ℝ} (hx : I.holds x) (n : ℕ) :
    (cosTermEnc I n).holds (cosTerm x n) := by
  unfold cosTermEnc cosTerm
  simpa [div_eq_mul_inv] using
    div_holds (fact_div_pos _) (mulPow_holds hx (2 * n)) (ofInt_holds (Nat.factorial (2 * n)))

/-- Alternating sum of the first `n` enclosed terms. -/
def altEnc (term : ℕ → Enclosure) : ℕ → Enclosure
  | 0 => ofInt 0
  | n + 1 =>
    if Even n then (altEnc term n).add (term n) else (altEnc term n).sub (term n)

lemma altEnc_holds {term : ℕ → Enclosure} {f : ℕ → ℝ}
    (hterm : ∀ n, (term n).holds (f n)) :
    ∀ n, (altEnc term n).holds (∑ i ∈ range n, (-1 : ℝ) ^ i * f i)
  | 0 => by
      simp only [altEnc, sum_range_zero]
      simpa using ofInt_holds (0 : ℤ)
  | n + 1 => by
      rw [sum_range_succ, altEnc]
      by_cases hn : Even n
      · rw [if_pos hn]
        have hsign : (-1 : ℝ) ^ n = 1 := Even.neg_one_pow hn
        simpa [hsign] using add_holds (altEnc_holds hterm n) (hterm n)
      · rw [if_neg hn]
        have hsign : (-1 : ℝ) ^ n = -1 := Odd.neg_one_pow (Nat.not_even_iff_odd.mp hn)
        simpa [hsign, sub_eq_add_neg] using sub_holds (altEnc_holds hterm n) (hterm n)

lemma mul_lo_nonneg {I J : Enclosure} (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) : 0 ≤ (I.mul J).lo := by
  have hIhi : 0 ≤ I.hi := le_trans hI I.lo_le_hi
  have hJhi : 0 ≤ J.hi := le_trans hJ J.lo_le_hi
  have hcorners : 0 ≤ cornerMin I J := by
    unfold cornerMin
    exact le_min (le_min (mul_nonneg hI hJ) (mul_nonneg hI hJhi))
      (le_min (mul_nonneg hIhi hJ) (mul_nonneg hIhi hJhi))
  have hdiv : 0 ≤ cornerMin I J / scale := Int.ediv_nonneg hcorners scale_pos.le
  simpa [mul] using hdiv

lemma mulPow_lo_nonneg {I : Enclosure} (hI : 0 ≤ I.lo) : ∀ n, 0 ≤ (mulPow I n).lo
  | 0 => by simpa [mulPow, ofInt] using (mul_pos (by norm_num : (0 : ℤ) < 1) scale_pos).le
  | n + 1 => mul_lo_nonneg (mulPow_lo_nonneg hI n) hI

lemma invPos_lo_nonneg {I : Enclosure} (h : 0 < I.lo) : 0 ≤ (I.invPos h).lo := by
  unfold invPos
  exact Int.ediv_nonneg (pow_nonneg scale_pos.le 2) (le_trans h.le I.lo_le_hi)

lemma div_lo_nonneg {I J : Enclosure} (hI : 0 ≤ I.lo) (hJ : 0 < J.lo) : 0 ≤ (I.div J (Or.inl hJ)).lo := by
  unfold div inv
  rw [dif_pos hJ]
  exact mul_lo_nonneg hI (invPos_lo_nonneg hJ)

lemma sinTermEnc_hi_nonneg {I : Enclosure} (hI : 0 ≤ I.lo) (n : ℕ) : 0 ≤ (sinTermEnc I n).hi := by
  have hlo : 0 ≤ (sinTermEnc I n).lo := by
    unfold sinTermEnc
    exact div_lo_nonneg (mulPow_lo_nonneg hI _) (by
      have hfac : (0 : ℤ) < Nat.factorial (2 * n + 1) := by exact_mod_cast Nat.factorial_pos _
      simpa [ofInt] using mul_pos hfac scale_pos)
  exact le_trans hlo (sinTermEnc I n).lo_le_hi

lemma cosTermEnc_hi_nonneg {I : Enclosure} (hI : 0 ≤ I.lo) (n : ℕ) : 0 ≤ (cosTermEnc I n).hi := by
  have hlo : 0 ≤ (cosTermEnc I n).lo := by
    unfold cosTermEnc
    exact div_lo_nonneg (mulPow_lo_nonneg hI _) (by
      have hfac : (0 : ℤ) < Nat.factorial (2 * n) := by exact_mod_cast Nat.factorial_pos _
      simpa [ofInt] using mul_pos hfac scale_pos)
  exact le_trans hlo (cosTermEnc I n).lo_le_hi

/-- Taylor enclosure of `sin`, valid when `I` encloses a point of `[0, 1/4]`. -/
def sinTaylor (I : Enclosure) (hI : 0 ≤ I.lo) (k : ℕ) : Enclosure :=
  (altEnc (sinTermEnc I) (2 * k)).add (zeroTo (sinTermEnc I (2 * k)) (sinTermEnc_hi_nonneg hI _))

/-- Taylor enclosure of `cos`, valid on the same interval. -/
def cosTaylor (I : Enclosure) (hI : 0 ≤ I.lo) (k : ℕ) : Enclosure :=
  (altEnc (cosTermEnc I) (2 * k)).add (zeroTo (cosTermEnc I (2 * k)) (cosTermEnc_hi_nonneg hI _))

theorem sinTaylor_holds {I : Enclosure} (hI : 0 ≤ I.lo) {x : ℝ} (hx : I.holds x)
    (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) (k : ℕ) : (sinTaylor I hI k).holds (Real.sin x) := by
  have hsum := altEnc_holds (sinTermEnc_holds hx) (2 * k)
  have hbound := sin_taylor_bounds hx0 hx4 k
  have hgap : 0 ≤ Real.sin x - ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * sinTerm x i := by
    linarith
  have hgap' : Real.sin x - ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * sinTerm x i ≤ sinTerm x (2 * k) := by
    linarith
  have hzero := zeroTo_holds (sinTermEnc_hi_nonneg hI _) (sinTermEnc_holds hx _) hgap hgap'
  simpa [sinTaylor, add_sub_cancel] using add_holds hsum hzero

theorem cosTaylor_holds {I : Enclosure} (hI : 0 ≤ I.lo) {x : ℝ} (hx : I.holds x)
    (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) (k : ℕ) : (cosTaylor I hI k).holds (Real.cos x) := by
  have hsum := altEnc_holds (cosTermEnc_holds hx) (2 * k)
  have hbound := cos_taylor_bounds hx0 hx4 k
  have hgap : 0 ≤ Real.cos x - ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * cosTerm x i := by
    linarith
  have hgap' : Real.cos x - ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * cosTerm x i ≤ cosTerm x (2 * k) := by
    linarith
  have hzero := zeroTo_holds (cosTermEnc_hi_nonneg hI _) (cosTermEnc_holds hx _) hgap hgap'
  simpa [cosTaylor, add_sub_cancel] using add_holds hsum hzero

/-- A sine-cosine pair of enclosures. -/
structure SinCos where
  sinEnc : Enclosure
  cosEnc : Enclosure

/-- One double-angle step. -/
def SinCos.double (p : SinCos) : SinCos where
  sinEnc := (ofInt 2).mul (p.sinEnc.mul p.cosEnc)
  cosEnc := (p.cosEnc.mul p.cosEnc).sub (p.sinEnc.mul p.sinEnc)

lemma SinCos.double_holds {p : SinCos} {y : ℝ} (hs : p.sinEnc.holds (Real.sin y))
    (hc : p.cosEnc.holds (Real.cos y)) :
    p.double.sinEnc.holds (Real.sin (2 * y)) ∧ p.double.cosEnc.holds (Real.cos (2 * y)) := by
  constructor
  · simpa [SinCos.double] using sin_double hs hc
  · simpa [SinCos.double] using cos_double hs hc

/-- `n` double-angle steps. -/
def SinCos.iterate (p : SinCos) : ℕ → SinCos
  | 0 => p
  | n + 1 => (p.iterate n).double

lemma SinCos.iterate_holds {p : SinCos} {y : ℝ} (hs : p.sinEnc.holds (Real.sin y))
    (hc : p.cosEnc.holds (Real.cos y)) :
    ∀ n, (p.iterate n).sinEnc.holds (Real.sin ((2 : ℝ) ^ n * y)) ∧
      (p.iterate n).cosEnc.holds (Real.cos ((2 : ℝ) ^ n * y))
  | 0 => by simpa [SinCos.iterate] using ⟨hs, hc⟩
  | n + 1 => by
      obtain ⟨hs', hc'⟩ := iterate_holds hs hc n
      have h := SinCos.double_holds hs' hc'
      have hpow : (2 : ℝ) ^ (n + 1) * y = 2 * ((2 : ℝ) ^ n * y) := by ring
      simpa [SinCos.iterate, hpow] using h

/-- Enclosure of `π m / 576`, the angle `π m / 36` after four halvings. -/
def quarterAngle (m k5 k239 : ℕ) : Enclosure :=
  ((piEnclosure k5 k239).mul (ofInt (m : ℤ))).div (ofInt 576)
    (Or.inl (by simpa [ofInt] using mul_pos (by decide : (0 : ℤ) < 576) scale_pos))

lemma quarterAngle_holds (m k5 k239 : ℕ) :
    (quarterAngle m k5 k239).holds (Real.pi * m / 576) := by
  have hπ := piEnclosure_holds k5 k239
  have hm := ofInt_holds (m : ℤ)
  have hden := ofInt_holds (576 : ℤ)
  have hdiv := div_holds (Or.inl (by simpa [ofInt] using mul_pos (by decide : (0 : ℤ) < 576) scale_pos))
    (mul_holds hπ hm) hden
  simpa [quarterAngle, mul_comm, mul_div_assoc] using hdiv

/-- Sine and cosine of `π m / 36`, from four double-angle steps. -/
def sinCosPi36 (m k5 k239 k : ℕ) (hlo : 0 ≤ (quarterAngle m k5 k239).lo) : SinCos :=
  (SinCos.mk (sinTaylor (quarterAngle m k5 k239) hlo k)
    (cosTaylor (quarterAngle m k5 k239) hlo k)).iterate 4

theorem sinCosPi36_holds {m k5 k239 k : ℕ} (hlo : 0 ≤ (quarterAngle m k5 k239).lo)
    (hx4 : Real.pi * m / 576 ≤ 1 / 4) (hm : 0 < m) :
    (sinCosPi36 m k5 k239 k hlo).sinEnc.holds (Real.sin (Real.pi * m / 36)) ∧
      (sinCosPi36 m k5 k239 k hlo).cosEnc.holds (Real.cos (Real.pi * m / 36)) := by
  have hy : 0 ≤ Real.pi * m / 576 := by positivity
  have hsmall := sinTaylor_holds hlo (quarterAngle_holds m k5 k239) hy hx4 k
  have hcos := cosTaylor_holds hlo (quarterAngle_holds m k5 k239) hy hx4 k
  have hiter := SinCos.iterate_holds
    (p := ⟨sinTaylor (quarterAngle m k5 k239) hlo k, cosTaylor (quarterAngle m k5 k239) hlo k⟩)
    hsmall hcos 4
  have hangle : (2 : ℝ) ^ 4 * (Real.pi * m / 576) = Real.pi * m / 36 := by ring
  simpa [sinCosPi36, hangle] using hiter

theorem quarterAngle_ready :
    0 ≤ (quarterAngle 1 4 2).lo ∧ (quarterAngle 1 4 2).hi * 4 ≤ scale := by
  decide +kernel

/-- `8/100 < sin(π/36)`, read off a degree-4 Taylor enclosure. -/
theorem sin_pi_div_36_gt : (8 : ℝ) / 100 < Real.sin (Real.pi / 36) := by
  have hx := quarterAngle_holds 1 4 2
  have hx4 : Real.pi * (1 : ℕ) / 576 ≤ 1 / 4 := by
    have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
    have hcast : ((quarterAngle 1 4 2).hi : ℝ) * 4 ≤ scale := by exact_mod_cast quarterAngle_ready.2
    have hbound : ((quarterAngle 1 4 2).hi : ℝ) / scale ≤ 1 / 4 := by
      rw [div_le_iff₀ hs]
      linarith
    exact hx.2.trans hbound
  have hs := (sinCosPi36_holds (m := 1) (k5 := 4) (k239 := 2) (k := 4)
    quarterAngle_ready.1 hx4 (by decide)).1
  have hcmp : (8 : ℤ) * scale <
      (sinCosPi36 1 4 2 4 quarterAngle_ready.1).sinEnc.lo * 100 := by decide +kernel
  have hs0 : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hrat : (8 : ℝ) / 100 <
      ((sinCosPi36 1 4 2 4 quarterAngle_ready.1).sinEnc.lo : ℝ) / scale := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 100) hs0]
    exact_mod_cast hcmp
  have hlow : ((sinCosPi36 1 4 2 4 quarterAngle_ready.1).sinEnc.lo : ℝ) / scale ≤
      Real.sin (Real.pi / 36) := by
    simpa using hs.1
  exact hrat.trans_le hlow

end Hyperu.Minorant.Enclosure
