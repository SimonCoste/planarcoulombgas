import Hyperu.Minorant.TrigEnc

/-!
# Enclosures of `exp`, `sin`, and `cos` at a computed real.

The exponential is evaluated at each endpoint, since it is increasing: halve until the
argument is at most `1/4`, sum the Taylor polynomial, and square back. Sine and cosine
are reduced into `[0, 2π]` and halved six times, which lands in `[0, 1/4]` whenever the
reduced argument is at most one full turn.
-/

open Hyperu.Minorant.Enclosure

namespace Hyperu.Minorant.Enclosure

/-- `x^n / n!` enclosed from an enclosure of `x`. -/
def expTermEnc (I : Enclosure) (n : ℕ) : Enclosure :=
  (mulPow I n).div (ofInt (Nat.factorial n)) (fact_div_pos n)

lemma expTermEnc_lo_nonneg {I : Enclosure} (hI : 0 ≤ I.lo) (n : ℕ) : 0 ≤ (expTermEnc I n).lo := by
  unfold expTermEnc
  exact div_lo_nonneg (mulPow_lo_nonneg hI _) (by
    have hfac : (0 : ℤ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
    simpa [ofInt] using mul_pos hfac scale_pos)

lemma expTermEnc_hi_nonneg {I : Enclosure} (hI : 0 ≤ I.lo) (n : ℕ) : 0 ≤ (expTermEnc I n).hi :=
  le_trans (expTermEnc_lo_nonneg hI n) (expTermEnc I n).lo_le_hi

/-- Partial sum of the exponential series. -/
def expPartial (I : Enclosure) : ℕ → Enclosure
  | 0 => ofInt 0
  | n + 1 => (expPartial I n).add (expTermEnc I n)

lemma expPartial_holds {I : Enclosure} {x : ℝ} (hx : I.holds x) :
    ∀ n, (expPartial I n).holds (∑ i ∈ Finset.range n, expTerm x i)
  | 0 => by
      simp only [expPartial, Finset.sum_range_zero]
      simpa using ofInt_holds (0 : ℤ)
  | n + 1 => by
      rw [Finset.sum_range_succ, expPartial]
      have hterm : (expTermEnc I n).holds (expTerm x n) := by
        unfold expTermEnc expTerm
        simpa [div_eq_mul_inv] using
          div_holds (fact_div_pos n) (mulPow_holds hx n) (ofInt_holds (Nat.factorial n))
      simpa using add_holds (expPartial_holds hx n) hterm

lemma two_mul_term_hi {I : Enclosure} (hI : 0 ≤ I.lo) (n : ℕ) :
    0 ≤ ((ofInt 2).mul (expTermEnc I n)).hi := by
  have h2 : 0 ≤ (ofInt 2).lo := by
    simpa [ofInt] using (mul_pos (by decide : (0 : ℤ) < 2) scale_pos).le
  exact le_trans (mul_lo_nonneg h2 (expTermEnc_lo_nonneg hI n))
    ((ofInt 2).mul (expTermEnc I n)).lo_le_hi

/-- Taylor enclosure of `exp` on `[0, 1/4]`, with the tail at most twice the first omitted term. -/
def expSmall (I : Enclosure) (hI : 0 ≤ I.lo) (N : ℕ) : Enclosure :=
  (expPartial I N).add (zeroTo ((ofInt 2).mul (expTermEnc I N)) (two_mul_term_hi hI N))

theorem expSmall_holds {I : Enclosure} (hI : 0 ≤ I.lo) {x : ℝ} (hx : I.holds x)
    (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) (N : ℕ) : (expSmall I hI N).holds (Real.exp x) := by
  have hsum := expPartial_holds hx N
  have hlow := sum_expTerm_le_exp hx0 N
  have htail := exp_tail_le hx0 hx4 N
  have hterm : ((ofInt 2).mul (expTermEnc I N)).holds (2 * expTerm x N) := by
    have hone : (expTermEnc I N).holds (expTerm x N) := by
      unfold expTermEnc expTerm
      simpa [div_eq_mul_inv] using
        div_holds (fact_div_pos N) (mulPow_holds hx N) (ofInt_holds (Nat.factorial N))
    simpa using mul_holds (ofInt_holds 2) hone
  have hzero := zeroTo_holds (two_mul_term_hi hI N) hterm (sub_nonneg.mpr hlow) htail
  simpa [expSmall, add_sub_cancel] using add_holds hsum hzero

/-- `n` squarings, sending an enclosure of `exp y` to one of `exp (2^n y)`. -/
def expPow2 (I : Enclosure) : ℕ → Enclosure
  | 0 => I
  | n + 1 =>
    let J := expPow2 I n
    J.mul J

theorem expPow2_holds {I : Enclosure} {y : ℝ} (hI : I.holds (Real.exp y)) :
    ∀ n, (expPow2 I n).holds (Real.exp ((2 : ℝ) ^ n * y))
  | 0 => by simpa [expPow2] using hI
  | n + 1 => by
      have ih := expPow2_holds hI n
      have h := exp_double ih
      have hpow : (2 : ℝ) ^ (n + 1) * y = 2 * ((2 : ℝ) ^ n * y) := by ring
      simpa [expPow2, hpow] using h

lemma ofInt_pow_two_pos (n : ℕ) : 0 < (ofInt (2 ^ n : ℕ)).lo := by
  have h : (0 : ℤ) < (2 ^ n : ℕ) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
  simpa [ofInt] using mul_pos h scale_pos

/-- Divide by `2^n`. -/
def halved (I : Enclosure) (n : ℕ) : Enclosure :=
  I.div (ofInt (2 ^ n : ℕ)) (Or.inl (ofInt_pow_two_pos n))

theorem halved_holds {I : Enclosure} {x : ℝ} (hx : I.holds x) (n : ℕ) :
    (halved I n).holds (x / (2 : ℝ) ^ n) := by
  unfold halved
  simpa using div_holds (Or.inl (ofInt_pow_two_pos n)) hx (ofInt_holds (2 ^ n : ℕ))

/-- Halvings that bring an argument of size `m / scale` down to `1/4`. -/
def findHalves (m : ℕ) : ℕ :=
  let s := scale.natAbs
  if m ≤ s then 2
  else if m ≤ s * 2 ^ 2 then 4
  else if m ≤ s * 2 ^ 4 then 6
  else if m ≤ s * 2 ^ 6 then 8
  else if m ≤ s * 2 ^ 8 then 10
  else 12

/-- Exponential of one endpoint `p / scale`. -/
def expPoint (p : ℤ) : Enclosure :=
  let I := ofRat p scale scale_pos
  let h := findHalves p.natAbs
  if 0 ≤ p then
    let q := halved I h
    if hq : 0 ≤ q.lo then expPow2 (expSmall q hq 20) h else ofInt 1
  else
    let q := halved I.neg h
    if hq : 0 ≤ q.lo then
      let e := expPow2 (expSmall q hq 20) h
      if he : 0 < e.lo then e.invPos he else ofInt 1
    else ofInt 1

/-- Exponential on an interval, from the two endpoints. -/
def expEnc (I : Enclosure) : Enclosure where
  lo := min (expPoint I.lo).lo (expPoint I.hi).lo
  hi := max (expPoint I.lo).hi (expPoint I.hi).hi
  lo_le_hi := le_trans (min_le_left _ _)
    (le_trans (expPoint I.lo).lo_le_hi (le_max_left _ _))

/-- Two full turns of the Machin enclosure. -/
def twoPiEnc : Enclosure := (ofInt 2).mul (piEnclosure 30 8)

/-- Integer closest to the midpoint divided by the lower bound of `2π`. -/
def periodIndex (I : Enclosure) : ℤ :=
  let w := twoPiEnc.lo
  if w ≤ 0 then 0 else ((I.lo + I.hi) / 2 + w / 2) / w

/-- Subtract the nearest multiple of `2π`, then add full turns until the lower end is nonnegative. -/
def reducedPos (I : Enclosure) : Enclosure :=
  let r := I.sub ((ofInt (periodIndex I)).mul twoPiEnc)
  let a := if r.lo < 0 then r.add twoPiEnc else r
  if a.lo < 0 then a.add twoPiEnc else a

/-- Sine and cosine after six halvings. The dummy value is replaced once the reduced angle fits. -/
def cosSinAny (I : Enclosure) : SinCos :=
  let q := halved (reducedPos I) 6
  if h : 0 ≤ q.lo then (SinCos.mk (sinTaylor q h 10) (cosTaylor q h 10)).iterate 6
  else ⟨ofInt 0, ofInt 1⟩

/-!
## Spot checks

`exp 1` lies in `(2, 3)` and `sin(π/6) = 1/2`.
-/

def expOneEnc : Enclosure := expEnc (ofRat 1 1 (by decide))

set_option maxHeartbeats 0 in
theorem expOne_bounds : 2 * scale < expOneEnc.lo ∧ expOneEnc.hi < 3 * scale := by
  native_decide

def sinPiSix : Enclosure := (cosSinAny ((piEnclosure 30 8).div (ofInt 6)
    (Or.inl (by simpa [ofInt] using mul_pos (by decide : (0 : ℤ) < 6) scale_pos)))).sinEnc

set_option maxHeartbeats 0 in
theorem sinPiSix_bounds : 4 * scale < sinPiSix.lo * 10 ∧ sinPiSix.hi * 10 < 6 * scale := by
  native_decide

end Hyperu.Minorant.Enclosure
