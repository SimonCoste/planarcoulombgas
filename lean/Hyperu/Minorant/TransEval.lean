module

public import Hyperu.Minorant.TrigEnc

@[expose] public section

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

/-- Integer form of the half-range bound used by `expPoint`. -/
theorem findHalves_four_mul_le (m : ℕ) (hm : m ≤ scale.natAbs * 2 ^ 8) :
    4 * m ≤ scale.natAbs * 2 ^ findHalves m := by
  set s := scale.natAbs
  have hs : findHalves m =
      if m ≤ s then 2
      else if m ≤ s * 2 ^ 2 then 4
      else if m ≤ s * 2 ^ 4 then 6
      else if m ≤ s * 2 ^ 6 then 8
      else if m ≤ s * 2 ^ 8 then 10
      else 12 := by
    simp [findHalves, s]
  rw [hs]
  by_cases h1 : m ≤ s
  · simp only [h1, ↓reduceIte]
    calc
      4 * m ≤ 4 * s := Nat.mul_le_mul_left _ h1
      _ = s * 2 ^ 2 := by ring
  · by_cases h2 : m ≤ s * 2 ^ 2
    · simp only [h1, h2, ↓reduceIte]
      calc
        4 * m ≤ 4 * (s * 2 ^ 2) := Nat.mul_le_mul_left _ h2
        _ = s * 2 ^ 4 := by ring
    · by_cases h3 : m ≤ s * 2 ^ 4
      · simp only [h1, h2, h3, ↓reduceIte]
        calc
          4 * m ≤ 4 * (s * 2 ^ 4) := Nat.mul_le_mul_left _ h3
          _ = s * 2 ^ 6 := by ring
      · by_cases h4 : m ≤ s * 2 ^ 6
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          calc
            4 * m ≤ 4 * (s * 2 ^ 6) := Nat.mul_le_mul_left _ h4
            _ = s * 2 ^ 8 := by ring
        · by_cases h5 : m ≤ s * 2 ^ 8
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            calc
              4 * m ≤ 4 * (s * 2 ^ 8) := Nat.mul_le_mul_left _ h5
              _ = s * 2 ^ 10 := by ring
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            have : m ≤ s * 2 ^ 8 := by simpa [s] using hm
            exact (h5 this).elim

/-- On the certified range `m ≤ scale · 2⁸`, halvings land in `[0, 1/4]`. -/
theorem findHalves_bound (m : ℕ) (hm : m ≤ scale.natAbs * 2 ^ 8) :
    (m : ℝ) / scale / (2 : ℝ) ^ findHalves m ≤ 1 / 4 := by
  have hpos : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hs : (scale.natAbs : ℝ) = (scale : ℝ) := by
    have h : ((scale.natAbs : ℤ) : ℝ) = (scale : ℝ) := by
      exact_mod_cast Int.natAbs_of_nonneg scale_pos.le
    simpa using h
  have hint := findHalves_four_mul_le m hm
  have hcast : (4 : ℝ) * (m : ℝ) ≤ (scale : ℝ) * (2 : ℝ) ^ findHalves m := by
    have h' : ((4 * m : ℕ) : ℝ) ≤ ((scale.natAbs * 2 ^ findHalves m : ℕ) : ℝ) :=
      Nat.cast_le.mpr hint
    simpa [hs, Nat.cast_mul, Nat.cast_pow] using h'
  have hmain : (m : ℝ) / scale ≤ (2 : ℝ) ^ findHalves m / 4 := by
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
    linarith [hcast]
  calc
    (m : ℝ) / scale / (2 : ℝ) ^ findHalves m ≤
        ((2 : ℝ) ^ findHalves m / 4) / (2 : ℝ) ^ findHalves m :=
      div_le_div_of_nonneg_right hmain (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    _ = 1 / 4 := by
      field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]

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

private lemma ofRat_lo_nonneg {p : ℤ} (hp : 0 ≤ p) :
    0 ≤ (ofRat p scale scale_pos).lo := by
  unfold ofRat
  exact Int.ediv_nonneg (mul_nonneg hp scale_pos.le) scale_pos.le

/-- Nonnegative endpoint exponential, under the certified size bound. -/
theorem expPoint_nonneg_holds {p : ℤ} (hp0 : 0 ≤ p)
    (hp : p.natAbs ≤ scale.natAbs * 2 ^ 8) :
    (expPoint p).holds (Real.exp ((p : ℝ) / scale)) := by
  unfold expPoint
  simp only [hp0, ↓reduceIte]
  set I := ofRat p scale scale_pos
  set h := findHalves p.natAbs
  have hI : I.holds ((p : ℝ) / scale) := ofRat_holds p scale scale_pos
  have hlo : 0 ≤ (halved I h).lo :=
    div_lo_nonneg (ofRat_lo_nonneg hp0) (ofInt_pow_two_pos h)
  have hx0 : 0 ≤ (p : ℝ) / scale :=
    div_nonneg (by exact_mod_cast hp0) (by exact_mod_cast scale_pos.le)
  have hx4 : ((p : ℝ) / scale) / (2 : ℝ) ^ h ≤ 1 / 4 := by
    have hpR : (p : ℝ) = (p.natAbs : ℝ) := by
      calc
        (p : ℝ) = ((p.natAbs : ℤ) : ℝ) := by rw [Int.natAbs_of_nonneg hp0]
        _ = (p.natAbs : ℝ) := by rfl
    rw [hpR]
    exact findHalves_bound p.natAbs hp
  rw [dite_eq_left hlo]
  have hhalved := halved_holds hI h
  have hsmall := expSmall_holds hlo hhalved
    (div_nonneg hx0 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) h)) hx4 20
  have hpow := expPow2_holds hsmall h
  have hcancel : (2 : ℝ) ^ h * (((p : ℝ) / scale) / (2 : ℝ) ^ h) = (p : ℝ) / scale := by
    field_simp [pow_ne_zero h (by norm_num : (2 : ℝ) ≠ 0)]
  simpa [hcancel] using hpow

/-- Exponential on an interval, from the two endpoints. -/
def expEnc (I : Enclosure) : Enclosure where
  lo := min (expPoint I.lo).lo (expPoint I.hi).lo
  hi := max (expPoint I.lo).hi (expPoint I.hi).hi
  lo_le_hi := le_trans (min_le_left _ _)
    (le_trans (expPoint I.lo).lo_le_hi (le_max_left _ _))

/-- `expEnc` encloses `exp x` when both endpoints are nonnegative and certified small. -/
theorem expEnc_nonneg_holds {I : Enclosure} {x : ℝ}
    (hx : I.holds x)
    (hlo0 : 0 ≤ I.lo)
    (hhi : I.hi.natAbs ≤ scale.natAbs * 2 ^ 8)
    (hlo : I.lo.natAbs ≤ scale.natAbs * 2 ^ 8) :
    (expEnc I).holds (Real.exp x) := by
  have hloZ : 0 ≤ I.lo := hlo0
  have hhiZ : 0 ≤ I.hi := le_trans hloZ I.lo_le_hi
  have hL := expPoint_nonneg_holds hloZ hlo
  have hR := expPoint_nonneg_holds hhiZ hhi
  have hxI : (I.lo : ℝ) / scale ≤ x ∧ x ≤ (I.hi : ℝ) / scale := hx
  have hmonoL : Real.exp ((I.lo : ℝ) / scale) ≤ Real.exp x :=
    Real.exp_le_exp.mpr hxI.1
  have hmonoR : Real.exp x ≤ Real.exp ((I.hi : ℝ) / scale) :=
    Real.exp_le_exp.mpr hxI.2
  refine ⟨?_, ?_⟩
  · have : ((expEnc I).lo : ℝ) / scale ≤ Real.exp ((I.lo : ℝ) / scale) := by
      unfold expEnc
      have := hL.1
      refine le_trans ?_ this
      exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _)
        (by exact_mod_cast scale_pos.le)
    exact this.trans hmonoL
  · have : Real.exp ((I.hi : ℝ) / scale) ≤ ((expEnc I).hi : ℝ) / scale := by
      unfold expEnc
      have := hR.2
      refine le_trans this ?_
      exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _)
        (by exact_mod_cast scale_pos.le)
    exact hmonoR.trans this

/-- The constant Taylor term `x⁰/0! = 1` has positive lo, independently of `I`. -/
theorem expTermEnc_zero_lo_pos (I : Enclosure) :
    0 < (expTermEnc I 0).lo := by
  have heq : expTermEnc I 0 = expTermEnc (ofInt 0) 0 := by
    unfold expTermEnc; simp [mulPow]
  rw [heq]
  decide +kernel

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
  decide +kernel

def sinPiSix : Enclosure := (cosSinAny ((piEnclosure 30 8).div (ofInt 6)
    (Or.inl (by simpa [ofInt] using mul_pos (by decide : (0 : ℤ) < 6) scale_pos)))).sinEnc

set_option maxHeartbeats 0 in
theorem sinPiSix_bounds : 4 * scale < sinPiSix.lo * 10 ∧ sinPiSix.hi * 10 < 6 * scale := by
  decide +kernel

/-! ### Signed exponential soundness -/

/-- Helper: enclosure equality depends only on the integer endpoints. -/
private theorem enclosure_eq_of_endpoints {lo hi lo' hi' : ℤ}
    (hle : lo ≤ hi) (hle' : lo' ≤ hi')
    (hlo : lo = lo') (hhi : hi = hi') :
    Enclosure.mk lo hi hle = Enclosure.mk lo' hi' hle' := by
  subst hlo; subst hhi; rfl

/-- `ofRat p` negated coincides with `ofRat (-p)`. -/
theorem ofRat_neg (p : ℤ) :
    (ofRat p scale scale_pos).neg = ofRat (-p) scale scale_pos := by
  have hlo : -(-((-(p * scale)) / scale)) = ((-p) * scale) / scale := by
    rw [neg_neg, Int.neg_mul_eq_neg_mul]
  have hhi : -((p * scale) / scale) = -((-((-p) * scale)) / scale) := by
    rw [Int.neg_mul_eq_neg_mul, neg_neg]
  simp only [Enclosure.neg, ofRat]
  exact enclosure_eq_of_endpoints _ _ hlo hhi

/-- The constant Taylor term contributes at least `scale` to every `expPartial` after step 1. -/
theorem expPartial_lo_ge_scale {I : Enclosure} (hI : 0 ≤ I.lo) :
    ∀ {N : ℕ}, 1 ≤ N → scale ≤ (expPartial I N).lo
  | 0, h => (Nat.not_succ_le_zero _ h).elim
  | 1, _ => by
      have heq : expTermEnc I 0 = expTermEnc (ofInt 0) 0 := by
        unfold expTermEnc; simp [mulPow]
      have hterm : (expTermEnc (ofInt 0) 0).lo = scale := by decide +kernel
      change scale ≤ (ofInt 0).lo + (expTermEnc I 0).lo
      have h0 : (ofInt (0 : ℤ)).lo = 0 := by simp [ofInt]
      rw [h0, heq, hterm, zero_add]
  | N + 2, _ => by
      have ih : scale ≤ (expPartial I (N + 1)).lo :=
        expPartial_lo_ge_scale hI (Nat.succ_le_succ (Nat.zero_le _))
      change scale ≤ (expPartial I (N + 1)).lo + (expTermEnc I (N + 1)).lo
      exact ih.trans (Int.le_add_of_nonneg_right (expTermEnc_lo_nonneg hI (N + 1)))

/-- `expSmall` inherits the constant-term lower bound. -/
theorem expSmall_lo_ge_scale {I : Enclosure} (hI : 0 ≤ I.lo) (N : ℕ) (hN : 1 ≤ N) :
    scale ≤ (expSmall I hI N).lo := by
  have hz : (zeroTo ((ofInt 2).mul (expTermEnc I N)) (two_mul_term_hi hI N)).lo = 0 := by
    unfold zeroTo; rfl
  change scale ≤ (expPartial I N).lo +
      (zeroTo ((ofInt 2).mul (expTermEnc I N)) (two_mul_term_hi hI N)).lo
  rw [hz, add_zero]
  exact expPartial_lo_ge_scale hI hN

/-- Squaring preserves the lower bound `scale ≤ ·.lo`. -/
theorem expPow2_lo_ge_scale {I : Enclosure} (hI : scale ≤ I.lo) :
    ∀ n, scale ≤ (expPow2 I n).lo
  | 0 => hI
  | n + 1 => by
      have ih := expPow2_lo_ge_scale hI n
      set J := expPow2 I n
      have hJ0 : 0 ≤ J.lo := le_trans (Int.le_of_lt scale_pos) ih
      have hJhi0 : 0 ≤ J.hi := le_trans hJ0 J.lo_le_hi
      have hsq : scale * scale ≤ J.lo * J.lo :=
        mul_le_mul ih ih (Int.le_of_lt scale_pos) hJ0
      have hcorn : scale * scale ≤ cornerMin J J := by
        unfold cornerMin
        refine le_min (le_min hsq ?_) (le_min ?_ ?_)
        · exact hsq.trans (mul_le_mul_of_nonneg_left J.lo_le_hi hJ0)
        · exact hsq.trans (mul_le_mul_of_nonneg_right J.lo_le_hi hJ0)
        · exact hsq.trans <|
            calc
              J.lo * J.lo ≤ J.hi * J.lo := mul_le_mul_of_nonneg_right J.lo_le_hi hJ0
              _ ≤ J.hi * J.hi := mul_le_mul_of_nonneg_left J.lo_le_hi hJhi0
      change scale ≤ cornerMin J J / scale
      exact Int.le_ediv_of_mul_le scale_pos hcorn

/-- Nonnegative `expPoint` stays at least `1` in fixed-point units. -/
theorem expPoint_nonneg_lo_ge_scale {p : ℤ} (hp0 : 0 ≤ p)
    (_hp : p.natAbs ≤ scale.natAbs * 2 ^ 8) :
    scale ≤ (expPoint p).lo := by
  unfold expPoint
  simp only [hp0, ↓reduceIte]
  set I := ofRat p scale scale_pos
  set h := findHalves p.natAbs
  have hlo : 0 ≤ (halved I h).lo :=
    div_lo_nonneg (ofRat_lo_nonneg hp0) (ofInt_pow_two_pos h)
  rw [dite_eq_left hlo]
  exact expPow2_lo_ge_scale (expSmall_lo_ge_scale hlo 20 (by decide)) h

/-- Negative endpoint exponential via reciprocal of the positive case. -/
theorem expPoint_neg_holds {p : ℤ} (hp0 : p < 0)
    (hp : p.natAbs ≤ scale.natAbs * 2 ^ 8) :
    (expPoint p).holds (Real.exp ((p : ℝ) / scale)) := by
  unfold expPoint
  simp only [not_le.mpr hp0, ↓reduceIte]
  set I := ofRat p scale scale_pos
  set h := findHalves p.natAbs
  have hppos : 0 ≤ -p := Int.le_of_lt (neg_pos.mpr hp0)
  have hIneg : I.neg = ofRat (-p) scale scale_pos := ofRat_neg p
  have hloq : 0 ≤ (halved I.neg h).lo := by
    rw [hIneg]
    exact div_lo_nonneg (ofRat_lo_nonneg hppos) (ofInt_pow_two_pos h)
  simp only [hloq, ↓reduceDIte]
  have hpow :
      (expPow2 (expSmall (halved I.neg h) hloq 20) h).holds
        (Real.exp (((-p : ℤ) : ℝ) / scale)) := by
    have hI' : (halved I.neg h).holds (((-p : ℤ) : ℝ) / scale / (2 : ℝ) ^ h) := by
      rw [hIneg]
      exact halved_holds (ofRat_holds (-p) scale scale_pos) h
    have hx0 : 0 ≤ (((-p : ℤ) : ℝ) / scale) :=
      div_nonneg (by exact_mod_cast hppos) (by exact_mod_cast scale_pos.le)
    have hx4 : (((-p : ℤ) : ℝ) / scale) / (2 : ℝ) ^ h ≤ 1 / 4 := by
      have : ((-p : ℤ) : ℝ) = (p.natAbs : ℝ) := by
        calc
          ((-p : ℤ) : ℝ) = (((-p).natAbs : ℤ) : ℝ) := by
            rw [Int.natAbs_of_nonneg hppos]
          _ = ((-p).natAbs : ℝ) := rfl
          _ = (p.natAbs : ℝ) := by simp [Int.natAbs_neg]
      rw [this]
      exact findHalves_bound p.natAbs hp
    have hsmall := expSmall_holds hloq hI'
      (div_nonneg hx0 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) h)) hx4 20
    have hpow' := expPow2_holds hsmall h
    have hcancel :
        (2 : ℝ) ^ h * ((((-p : ℤ) : ℝ) / scale) / (2 : ℝ) ^ h) =
          (((-p : ℤ) : ℝ) / scale) := by
      field_simp [pow_ne_zero h (by norm_num : (2 : ℝ) ≠ 0)]
    convert hpow' using 2
    exact hcancel.symm
  have he : 0 < (expPow2 (expSmall (halved I.neg h) hloq 20) h).lo :=
    lt_of_lt_of_le scale_pos (expPow2_lo_ge_scale (expSmall_lo_ge_scale hloq 20 (by decide)) h)
  simp only [he, ↓reduceDIte]
  have hinv := invPos_holds he hpow
  have hgoal : Real.exp ((p : ℝ) / scale) =
      (Real.exp (((-p : ℤ) : ℝ) / scale))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    push_cast
    ring
  simpa [hgoal] using hinv

/-- Signed endpoint exponential. -/
theorem expPoint_holds {p : ℤ}
    (hp : p.natAbs ≤ scale.natAbs * 2 ^ 8) :
    (expPoint p).holds (Real.exp ((p : ℝ) / scale)) := by
  by_cases hp0 : 0 ≤ p
  · exact expPoint_nonneg_holds hp0 hp
  · exact expPoint_neg_holds (lt_of_not_ge hp0) hp

/-- General `expEnc` soundness for certified-small endpoints of either sign. -/
theorem expEnc_holds {I : Enclosure} {x : ℝ}
    (hx : I.holds x)
    (hhi : I.hi.natAbs ≤ scale.natAbs * 2 ^ 8)
    (hlo : I.lo.natAbs ≤ scale.natAbs * 2 ^ 8) :
    (expEnc I).holds (Real.exp x) := by
  have hL := expPoint_holds (p := I.lo) hlo
  have hR := expPoint_holds (p := I.hi) hhi
  have hxI : (I.lo : ℝ) / scale ≤ x ∧ x ≤ (I.hi : ℝ) / scale := hx
  refine ⟨?_, ?_⟩
  · have : ((expEnc I).lo : ℝ) / scale ≤ Real.exp ((I.lo : ℝ) / scale) := by
      unfold expEnc
      refine le_trans ?_ hL.1
      exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _)
        (by exact_mod_cast scale_pos.le)
    exact this.trans (Real.exp_le_exp.mpr hxI.1)
  · have : Real.exp ((I.hi : ℝ) / scale) ≤ ((expEnc I).hi : ℝ) / scale := by
      unfold expEnc
      refine le_trans hR.2 ?_
      exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _)
        (by exact_mod_cast scale_pos.le)
    exact (Real.exp_le_exp.mpr hxI.2).trans this

end Hyperu.Minorant.Enclosure
