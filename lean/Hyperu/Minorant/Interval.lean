module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Int.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-!
# Outward integer intervals.

A real number is enclosed by a pair of integers `(lo, hi)` meaning
`lo / 10^60 ≤ x ≤ hi / 10^60`. Every operation rounds outward, so a
successful integer comparison is a theorem about the enclosed reals.
-/

namespace Hyperu.Minorant

/-- Denominator of every enclosure. -/
def scale : ℤ := 10 ^ 60

lemma scale_pos : 0 < scale := by
  unfold scale
  positivity

/-- An outward enclosure of one real number. -/
structure Enclosure where
  lo : ℤ
  hi : ℤ
  lo_le_hi : lo ≤ hi

namespace Enclosure

/-- `I` encloses `x` when `x` lies between the two scaled endpoints. -/
def holds (I : Enclosure) (x : ℝ) : Prop :=
  (I.lo : ℝ) / scale ≤ x ∧ x ≤ (I.hi : ℝ) / scale

theorem holds_eq_of_lo_eq_hi {I : Enclosure} (h : I.lo = I.hi) {x : ℝ}
    (hx : I.holds x) : x = (I.lo : ℝ) / scale := by
  rcases hx with ⟨hle, hge⟩
  rw [← h] at hge
  exact le_antisymm hge hle


lemma floor_div_le {n q : ℤ} (hq : 0 < q) : ((n / q : ℤ) : ℝ) ≤ (n : ℝ) / q := by
  have hid : n % q + q * (n / q) = n := Int.emod_add_mul_ediv n q
  have hnn : 0 ≤ n % q := Int.emod_nonneg n hq.ne'
  have hle : q * (n / q) ≤ n := by
    have : q * (n / q) ≤ n % q + q * (n / q) := by linarith
    simpa [hid] using this
  have hcast : ((n / q : ℤ) : ℝ) * (q : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by simpa [mul_comm] using hle)
  exact (le_div_iff₀ (by exact_mod_cast hq)).mpr hcast

lemma le_ceil_div {n q : ℤ} (hq : 0 < q) : (n : ℝ) / q ≤ ((-((-(n)) / q) : ℤ) : ℝ) := by
  have hfloor := floor_div_le (n := -n) hq
  have : (n : ℝ) / q = -(((-n : ℤ) : ℝ) / q) := by
    push_cast
    ring
  rw [this]
  have hneg : -(((-n : ℤ) : ℝ) / q) ≤ -(((-n) / q : ℤ) : ℝ) := by
    linarith
  simpa using hneg

lemma floor_le_ceil {n q : ℤ} (hq : 0 < q) : n / q ≤ -((-(n)) / q) := by
  have hle := (floor_div_le hq).trans (le_ceil_div (n := n) hq)
  exact_mod_cast hle

/-- The integer `n`, enclosed exactly. -/
def ofInt (n : ℤ) : Enclosure where
  lo := n * scale
  hi := n * scale
  lo_le_hi := le_rfl

theorem ofInt_holds (n : ℤ) : (ofInt n).holds (n : ℝ) := by
  unfold holds ofInt
  have hs : (scale : ℝ) ≠ 0 := by exact_mod_cast scale_pos.ne'
  constructor
  · rw [Int.cast_mul, mul_div_cancel_right₀ _ hs]
  · rw [Int.cast_mul, mul_div_cancel_right₀ _ hs]

/-- The rational `p / q`, `q > 0`, enclosed by outward division. -/
def ofRat (p q : ℤ) (hq : 0 < q) : Enclosure where
  lo := (p * scale) / q
  hi := -((-(p * scale)) / q)
  lo_le_hi := floor_le_ceil (n := p * scale) hq

theorem ofRat_holds (p q : ℤ) (hq : 0 < q) : (ofRat p q hq).holds ((p : ℝ) / q) := by
  unfold holds ofRat
  have hs : (scale : ℝ) ≠ 0 := by exact_mod_cast scale_pos.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdiv : ((p * scale : ℤ) : ℝ) / q / scale = (p : ℝ) / q := by
    rw [Int.cast_mul]
    field_simp [hs, hq']
  have hscale : 0 ≤ (scale : ℝ) := by exact_mod_cast scale_pos.le
  constructor
  · exact (div_le_div_of_nonneg_right (floor_div_le (n := p * scale) hq) hscale).trans_eq hdiv
  · exact (hdiv.symm.trans_le (div_le_div_of_nonneg_right (le_ceil_div (n := p * scale) hq) hscale))

def neg (I : Enclosure) : Enclosure where
  lo := -I.hi
  hi := -I.lo
  lo_le_hi := by linarith [I.lo_le_hi]

theorem neg_holds {I : Enclosure} {x : ℝ} (hx : I.holds x) : I.neg.holds (-x) := by
  rcases hx with ⟨hlo, hhi⟩
  unfold holds neg
  constructor
  · simpa [neg_div] using (neg_le_neg hhi)
  · simpa [neg_div] using (neg_le_neg hlo)

def add (I J : Enclosure) : Enclosure where
  lo := I.lo + J.lo
  hi := I.hi + J.hi
  lo_le_hi := add_le_add I.lo_le_hi J.lo_le_hi

theorem add_holds {I J : Enclosure} {x y : ℝ} (hx : I.holds x) (hy : J.holds y) :
    (I.add J).holds (x + y) := by
  unfold holds add at *
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  constructor
  · have := add_le_add hx.1 hy.1
    simpa [div_eq_mul_inv, add_mul] using this
  · have := add_le_add hx.2 hy.2
    simpa [div_eq_mul_inv, add_mul] using this

/-- On a rectangle, a product lies below the largest of the four corner products. -/
lemma mul_le_max_corners {u v p q x y : ℝ} (hx : u ≤ x ∧ x ≤ v) (hy : p ≤ y ∧ y ≤ q) :
    x * y ≤ max (max (u * p) (u * q)) (max (v * p) (v * q)) := by
  have between {a b t c : ℝ} (ht : a ≤ t ∧ t ≤ b) :
      t * c ≤ max (a * c) (b * c) := by
    rcases le_total c 0 with hc | hc
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_right ht.1 hc)
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_right ht.2 hc)
  refine (between hx).trans (max_le ?_ ?_)
  · have h : y * u ≤ max (p * u) (q * u) := between hy
    rw [mul_comm y u, mul_comm p u, mul_comm q u] at h
    exact h.trans (le_max_left _ _)
  · have h : y * v ≤ max (p * v) (q * v) := between hy
    rw [mul_comm y v, mul_comm p v, mul_comm q v] at h
    exact h.trans (le_max_right _ _)

/-- On a rectangle, a product lies above the smallest of the four corner products. -/
lemma min_corners_le_mul {u v p q x y : ℝ} (hx : u ≤ x ∧ x ≤ v) (hy : p ≤ y ∧ y ≤ q) :
    min (min (u * p) (u * q)) (min (v * p) (v * q)) ≤ x * y := by
  have between {a b t c : ℝ} (ht : a ≤ t ∧ t ≤ b) :
      min (a * c) (b * c) ≤ t * c := by
    rcases le_total c 0 with hc | hc
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right ht.2 hc)
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right ht.1 hc)
  refine le_trans (le_min ?_ ?_) (between hx)
  · have h : min (p * u) (q * u) ≤ y * u := between hy
    rw [mul_comm p u, mul_comm q u, mul_comm y u] at h
    exact (min_le_left _ _).trans h
  · have h : min (p * v) (q * v) ≤ y * v := between hy
    rw [mul_comm p v, mul_comm q v, mul_comm y v] at h
    exact (min_le_right _ _).trans h

def cornerMin (I J : Enclosure) : ℤ :=
  min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))

def cornerMax (I J : Enclosure) : ℤ :=
  max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))

lemma cornerMin_le_cornerMax (I J : Enclosure) : cornerMin I J ≤ cornerMax I J := by
  unfold cornerMin cornerMax
  exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _)))

/-- Product, with the numerator divided by `scale` and rounded outward. -/
def mul (I J : Enclosure) : Enclosure where
  lo := cornerMin I J / scale
  hi := -((-(cornerMax I J)) / scale)
  lo_le_hi := by
    have hscale : 0 ≤ (scale : ℝ) := by exact_mod_cast scale_pos.le
    have hlo := floor_div_le (n := cornerMin I J) scale_pos
    have hhi := le_ceil_div (n := cornerMax I J) scale_pos
    have hmid : ((cornerMin I J : ℤ) : ℝ) / scale ≤ ((cornerMax I J : ℤ) : ℝ) / scale :=
      div_le_div_of_nonneg_right (by exact_mod_cast cornerMin_le_cornerMax I J) hscale
    exact_mod_cast hlo.trans (hmid.trans hhi)

theorem mul_holds {I J : Enclosure} {x y : ℝ} (hx : I.holds x) (hy : J.holds y) :
    (I.mul J).holds (x * y) := by
  rcases hx with ⟨hlo, hhi⟩
  rcases hy with ⟨klo, khi⟩
  have hscale : 0 ≤ (scale : ℝ) := by exact_mod_cast scale_pos.le
  have hsq : 0 < (scale : ℝ) ^ 2 := pow_pos (by exact_mod_cast scale_pos) 2
  have corner (a b : ℤ) :
      ((a : ℝ) / scale) * ((b : ℝ) / scale) = ((a * b : ℤ) : ℝ) / scale ^ 2 := by
    rw [div_mul_div_comm, ← pow_two, Int.cast_mul]
  have min_div {a b c : ℝ} (hc : 0 < c) : min (a / c) (b / c) = min a b / c := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      min_mul_of_nonneg _ _ (inv_nonneg.mpr hc.le)]
  have max_div {a b c : ℝ} (hc : 0 < c) : max (a / c) (b / c) = max a b / c := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      max_mul_of_nonneg _ _ (inv_nonneg.mpr hc.le)]
  have hminCast : ((cornerMin I J : ℤ) : ℝ) / scale ^ 2 =
      min (min (((I.lo : ℝ) / scale) * ((J.lo : ℝ) / scale))
        (((I.lo : ℝ) / scale) * ((J.hi : ℝ) / scale)))
        (min (((I.hi : ℝ) / scale) * ((J.lo : ℝ) / scale))
          (((I.hi : ℝ) / scale) * ((J.hi : ℝ) / scale))) := by
    rw [corner, corner, corner, corner, min_div hsq, min_div hsq, min_div hsq]
    simp [cornerMin, Int.cast_min, Int.cast_mul]
    rw [min_assoc]
  have hmaxCast : ((cornerMax I J : ℤ) : ℝ) / scale ^ 2 =
      max (max (((I.lo : ℝ) / scale) * ((J.lo : ℝ) / scale))
        (((I.lo : ℝ) / scale) * ((J.hi : ℝ) / scale)))
        (max (((I.hi : ℝ) / scale) * ((J.lo : ℝ) / scale))
          (((I.hi : ℝ) / scale) * ((J.hi : ℝ) / scale))) := by
    rw [corner, corner, corner, corner, max_div hsq, max_div hsq, max_div hsq]
    simp [cornerMax, Int.cast_max, Int.cast_mul]
    rw [max_assoc]
  have hlow : ((cornerMin I J : ℤ) : ℝ) / scale ^ 2 ≤ x * y := by
    rw [hminCast]
    exact min_corners_le_mul ⟨hlo, hhi⟩ ⟨klo, khi⟩
  have hhigh : x * y ≤ ((cornerMax I J : ℤ) : ℝ) / scale ^ 2 := by
    rw [hmaxCast]
    exact mul_le_max_corners ⟨hlo, hhi⟩ ⟨klo, khi⟩
  unfold holds mul
  constructor
  · have hfloor := floor_div_le (n := cornerMin I J) scale_pos
    refine (div_le_div_of_nonneg_right hfloor hscale).trans ?_
    rw [div_div, ← pow_two]
    exact hlow
  · have hceil := le_ceil_div (n := cornerMax I J) scale_pos
    refine le_trans ?_ (div_le_div_of_nonneg_right hceil hscale)
    rw [div_div, ← pow_two]
    exact hhigh

def sub (I J : Enclosure) : Enclosure := I.add J.neg

theorem sub_holds {I J : Enclosure} {x y : ℝ} (hx : I.holds x) (hy : J.holds y) :
    (I.sub J).holds (x - y) := by
  simpa [sub, sub_eq_add_neg] using add_holds hx (neg_holds hy)

/-- A real comparison follows from an integer comparison of the scaled endpoints. -/
theorem lt_of_hi_lt {I : Enclosure} {x : ℝ} {c : ℤ} (hx : I.holds x) (hc : I.hi < c * scale) :
    x < c := by
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hhi : (I.hi : ℝ) / scale < (c : ℝ) := by
    rw [div_lt_iff₀ hs]
    exact_mod_cast hc
  exact lt_of_le_of_lt hx.2 hhi

/-- A rational upper bound follows from `hi * q < p * scale`. -/
theorem lt_rat_of_hi {I : Enclosure} {x : ℝ} {p q : ℤ} (hq : 0 < q) (hx : I.holds x)
    (hc : I.hi * q < p * scale) : x < (p : ℝ) / q := by
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [lt_div_iff₀ hq']
  calc
    x * q ≤ ((I.hi : ℝ) / scale) * q := mul_le_mul_of_nonneg_right hx.2 hq'.le
    _ = (I.hi : ℝ) * q / scale := by field_simp
    _ < (p : ℝ) := by
      rw [div_lt_iff₀ hs]
      exact_mod_cast hc

/-- A rational lower bound follows from `p * scale < lo * q`. -/
theorem lt_rat_of_lo {I : Enclosure} {x : ℝ} {p q : ℤ} (hq : 0 < q) (hx : I.holds x)
    (hc : p * scale < I.lo * q) : (p : ℝ) / q < x := by
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [div_lt_iff₀ hq']
  have hleft : (p : ℝ) < (I.lo : ℝ) * q / scale := by
    rw [lt_div_iff₀ hs]
    exact_mod_cast hc
  have hright : (I.lo : ℝ) * q / scale ≤ x * q := by
    rw [div_le_iff₀ hs]
    have hlo : (I.lo : ℝ) ≤ x * scale := by
      have h := hx.1
      rwa [div_le_iff₀ hs] at h
    calc
      (I.lo : ℝ) * q ≤ (x * scale) * q := mul_le_mul_of_nonneg_right hlo hq'.le
      _ = x * q * scale := by ring
  exact lt_of_lt_of_le hleft hright

/-- A rational bound, discharged by arithmetic on the endpoints. -/
theorem seventeen_fiftieths_lt_one : ((17 : ℚ) : ℝ) / 50 < 1 := by
  have hI := ofRat_holds 17 50 (by norm_num)
  have hcmp : (ofRat 17 50 (by norm_num)).hi < 1 * scale := by
    unfold ofRat scale
    norm_num
  simpa using lt_of_hi_lt hI hcmp

theorem lt_of_lo_lt {I : Enclosure} {x : ℝ} {c : ℤ} (hx : I.holds x) (hc : c * scale < I.lo) :
    c < x := by
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hlo : (c : ℝ) < (I.lo : ℝ) / scale := by
    rw [lt_div_iff₀ hs]
    exact_mod_cast hc
  exact lt_of_lt_of_le hlo hx.1

theorem le_of_hi_le {I : Enclosure} {x : ℝ} {c : ℤ} (hx : I.holds x) (hc : I.hi ≤ c * scale) :
    x ≤ c := by
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hhi : (I.hi : ℝ) / scale ≤ (c : ℝ) := by
    rw [div_le_iff₀ hs]
    exact_mod_cast hc
  exact hx.2.trans hhi

/-- Positive reciprocal. The lower end divides by the upper end, and conversely. -/
def invPos (I : Enclosure) (h : 0 < I.lo) : Enclosure where
  lo := scale ^ 2 / I.hi
  hi := -((-(scale ^ 2)) / I.lo)
  lo_le_hi := by
    have hhi : 0 < I.hi := lt_of_lt_of_le h I.lo_le_hi
    have hnum : 0 ≤ ((scale ^ 2 : ℤ) : ℝ) := by exact_mod_cast (pow_pos scale_pos 2).le
    have hlo := floor_div_le (n := scale ^ 2) hhi
    have hhi' := le_ceil_div (n := scale ^ 2) h
    have hmid : ((scale ^ 2 : ℤ) : ℝ) / I.hi ≤ ((scale ^ 2 : ℤ) : ℝ) / I.lo :=
      div_le_div_of_nonneg_left hnum (by exact_mod_cast h) (by exact_mod_cast I.lo_le_hi)
    exact_mod_cast hlo.trans (hmid.trans hhi')

lemma endpoint_inv {a : ℤ} (ha : 0 < a) :
    (((scale ^ 2 : ℤ) : ℝ) / a) / scale = ((a : ℝ) / scale)⁻¹ := by
  have hs : (scale : ℝ) ≠ 0 := by exact_mod_cast scale_pos.ne'
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Int.cast_pow]
  field_simp [hs, ha']

theorem invPos_holds {I : Enclosure} {x : ℝ} (h : 0 < I.lo) (hx : I.holds x) :
    (invPos I h).holds x⁻¹ := by
  rcases hx with ⟨hlo, hhi⟩
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hlo' : 0 < (I.lo : ℝ) / scale := div_pos (by exact_mod_cast h) hs
  have hxpos : 0 < x := lt_of_lt_of_le hlo' hlo
  have hhiPos : 0 < I.hi := lt_of_lt_of_le h I.lo_le_hi
  have hhi' : 0 < (I.hi : ℝ) / scale := div_pos (by exact_mod_cast hhiPos) hs
  have hscale : 0 ≤ (scale : ℝ) := hs.le
  unfold holds invPos
  constructor
  · refine (div_le_div_of_nonneg_right (floor_div_le (n := scale ^ 2) hhiPos) hscale).trans ?_
    rw [endpoint_inv hhiPos, inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le hxpos hhi
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_ceil_div (n := scale ^ 2) h) hscale)
    rw [endpoint_inv h, inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le hlo' hlo

/-- Reciprocal of an interval that stays away from zero. -/
def inv (I : Enclosure) (h : 0 < I.lo ∨ I.hi < 0) : Enclosure :=
  if hpos : 0 < I.lo then
    invPos I hpos
  else
    (invPos I.neg (by
      have hhi : I.hi < 0 := by
        cases h with
        | inl h => exact absurd h hpos
        | inr h => exact h
      simpa [neg] using (neg_pos.mpr hhi))).neg

theorem inv_holds {I : Enclosure} {x : ℝ} (h : 0 < I.lo ∨ I.hi < 0) (hx : I.holds x) :
    (I.inv h).holds x⁻¹ := by
  unfold inv
  split_ifs with hpos
  · exact invPos_holds hpos hx
  · have hhi : I.hi < 0 := by
      cases h with
      | inl h => exact absurd h hpos
      | inr h => exact h
    have hneg := neg_holds hx
    have hinv := invPos_holds (I := I.neg) (x := -x) (by simpa [neg] using neg_pos.mpr hhi) hneg
    have hsign : (-x)⁻¹ = -x⁻¹ := inv_neg
    have hnegx : -(-x)⁻¹ = x⁻¹ := by rw [hsign, neg_neg]
    rw [← hnegx]
    exact neg_holds hinv

def div (I J : Enclosure) (h : 0 < J.lo ∨ J.hi < 0) : Enclosure :=
  I.mul (J.inv h)

theorem div_holds {I J : Enclosure} {x y : ℝ} (h : 0 < J.lo ∨ J.hi < 0)
    (hx : I.holds x) (hy : J.holds y) : (I.div J h).holds (x / y) := by
  simpa [div, div_eq_mul_inv] using mul_holds hx (inv_holds h hy)

/-- Absolute value. An interval that meets both signs starts at zero. -/
def abs (I : Enclosure) : Enclosure :=
  if hlo : 0 ≤ I.lo then I
  else if _hhi : I.hi ≤ 0 then I.neg
  else
    { lo := 0
      hi := max (-I.lo) I.hi
      lo_le_hi := le_max_of_le_left (neg_nonneg.mpr (le_of_lt (lt_of_not_ge hlo))) }

theorem abs_holds {I : Enclosure} {x : ℝ} (hx : I.holds x) : I.abs.holds |x| := by
  unfold abs
  split_ifs with hlo hhi
  · have hx0 : 0 ≤ x :=
      le_trans (div_nonneg (by exact_mod_cast hlo) (by exact_mod_cast scale_pos.le)) hx.1
    simpa [abs_of_nonneg hx0] using hx
  · have hx0 : x ≤ 0 :=
      le_trans hx.2 (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hhi)
        (by exact_mod_cast scale_pos.le))
    simpa [abs_of_nonpos hx0] using neg_holds hx
  · rcases hx with ⟨hxlo, hxhi⟩
    have hs : 0 ≤ (scale : ℝ) := by exact_mod_cast scale_pos.le
    unfold holds
    constructor
    · simp [abs_nonneg]
    · have hmax : ((max (-I.lo) I.hi : ℤ) : ℝ) / scale =
          max (((-I.lo : ℤ) : ℝ) / scale) ((I.hi : ℝ) / scale) := by
        rw [Int.cast_max, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
          max_mul_of_nonneg _ _ (inv_nonneg.mpr hs)]
      have hneg : ((-I.lo : ℤ) : ℝ) / scale = -((I.lo : ℝ) / scale) := by
        rw [Int.cast_neg, neg_div]
      rw [hmax, hneg, abs_le]
      constructor
      · refine le_trans ?_ hxlo
        have hleft : -((I.lo : ℝ) / scale) ≤
            max (-((I.lo : ℝ) / scale)) ((I.hi : ℝ) / scale) := le_max_left _ _
        linarith
      · exact hxhi.trans (le_max_right _ _)

def minWith (I J : Enclosure) : Enclosure where
  lo := min I.lo J.lo
  hi := min I.hi J.hi
  lo_le_hi := le_min (le_trans (min_le_left _ _) I.lo_le_hi)
    (le_trans (min_le_right _ _) J.lo_le_hi)

theorem minWith_holds {I J : Enclosure} {x y : ℝ} (hx : I.holds x) (hy : J.holds y) :
    (I.minWith J).holds (min x y) := by
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hminDiv {a b : ℤ} :
      ((min a b : ℤ) : ℝ) / scale = min ((a : ℝ) / scale) ((b : ℝ) / scale) := by
    rw [Int.cast_min, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      min_mul_of_nonneg _ _ (inv_nonneg.mpr hs.le)]
  unfold holds minWith
  constructor
  · rw [hminDiv]
    exact le_min (le_trans (min_le_left _ _) hx.1) (le_trans (min_le_right _ _) hy.1)
  · rw [hminDiv]
    exact le_min (le_trans (min_le_left _ _) hx.2) (le_trans (min_le_right _ _) hy.2)

def maxWith (I J : Enclosure) : Enclosure where
  lo := max I.lo J.lo
  hi := max I.hi J.hi
  lo_le_hi := max_le (le_trans I.lo_le_hi (le_max_left _ _))
    (le_trans J.lo_le_hi (le_max_right _ _))

theorem maxWith_holds {I J : Enclosure} {x y : ℝ} (hx : I.holds x) (hy : J.holds y) :
    (I.maxWith J).holds (max x y) := by
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hmaxDiv {a b : ℤ} :
      ((max a b : ℤ) : ℝ) / scale = max ((a : ℝ) / scale) ((b : ℝ) / scale) := by
    rw [Int.cast_max, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      max_mul_of_nonneg _ _ (inv_nonneg.mpr hs.le)]
  unfold holds maxWith
  constructor
  · rw [hmaxDiv]
    exact max_le (le_trans hx.1 (le_max_left _ _)) (le_trans hy.1 (le_max_right _ _))
  · rw [hmaxDiv]
    exact max_le (hx.2.trans (le_max_left _ _)) (hy.2.trans (le_max_right _ _))

lemma int_sqrt_sq_le {n : ℤ} (hn : 0 ≤ n) : Int.sqrt n * Int.sqrt n ≤ n := by
  have hnat : Nat.sqrt n.toNat * Nat.sqrt n.toNat ≤ n.toNat := Nat.sqrt_le _
  have hcast : ((Nat.sqrt n.toNat : ℕ) : ℤ) * Nat.sqrt n.toNat ≤ (n.toNat : ℤ) := by
    exact_mod_cast hnat
  simpa [Int.sqrt, Int.toNat_of_nonneg hn] using hcast

lemma int_lt_succ_sqrt {n : ℤ} (hn : 0 ≤ n) :
    n < (Int.sqrt n + 1) * (Int.sqrt n + 1) := by
  have hnat : n.toNat < (Nat.sqrt n.toNat + 1) * (Nat.sqrt n.toNat + 1) := Nat.lt_succ_sqrt _
  have hcast : (n.toNat : ℤ) <
      ((Nat.sqrt n.toNat + 1 : ℕ) : ℤ) * (Nat.sqrt n.toNat + 1) := by
    exact_mod_cast hnat
  simpa [Int.sqrt, Int.toNat_of_nonneg hn] using hcast

lemma int_sqrt_le_real {n : ℤ} (hn : 0 ≤ n) : ((Int.sqrt n : ℤ) : ℝ) ≤ Real.sqrt n := by
  have hsq : ((Int.sqrt n : ℤ) : ℝ) * Int.sqrt n ≤ (n : ℝ) := by
    exact_mod_cast int_sqrt_sq_le hn
  rw [← pow_two] at hsq
  exact (Real.le_sqrt (by exact_mod_cast Int.sqrt_nonneg n) (by exact_mod_cast hn)).mpr hsq

/-- Ceiling of the integer square root. -/
def sqrtCeil (n : ℤ) : ℤ :=
  if Int.sqrt n * Int.sqrt n = n then Int.sqrt n else Int.sqrt n + 1

lemma real_sqrt_le_sqrtCeil {n : ℤ} (hn : 0 ≤ n) :
    Real.sqrt (n : ℝ) ≤ (sqrtCeil n : ℝ) := by
  unfold sqrtCeil
  split_ifs with h
  · have hsq : ((Int.sqrt n : ℤ) : ℝ) ^ 2 = (n : ℝ) := by
      have hmul : ((Int.sqrt n : ℤ) : ℝ) * Int.sqrt n = (n : ℝ) := by exact_mod_cast h
      rwa [← pow_two] at hmul
    rw [← hsq]
    exact le_of_eq (Real.sqrt_sq (by exact_mod_cast Int.sqrt_nonneg n))
  · have hmul : (n : ℝ) < ((Int.sqrt n + 1 : ℤ) : ℝ) * (Int.sqrt n + 1) := by
      exact_mod_cast int_lt_succ_sqrt hn
    have hr : ((Int.sqrt n + 1 : ℤ) : ℝ) = (Int.sqrt n : ℝ) + 1 := by push_cast; ring
    rw [hr, ← pow_two] at hmul
    have hone : 0 ≤ (Int.sqrt n : ℝ) + 1 :=
      add_nonneg (by exact_mod_cast Int.sqrt_nonneg n) zero_le_one
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 < ((Int.sqrt n : ℝ) + 1) ^ 2 := by
      rwa [Real.sq_sqrt (by exact_mod_cast hn)]
    rw [show ((Int.sqrt n + 1 : ℤ) : ℝ) = (Int.sqrt n : ℝ) + 1 by push_cast; ring]
    exact ((sq_lt_sq₀ (Real.sqrt_nonneg _) hone).mp hsq).le

lemma sqrt_mul_scale_div {n : ℤ} (hn : 0 ≤ n) :
    Real.sqrt ((n * scale : ℤ) : ℝ) / scale = Real.sqrt ((n : ℝ) / scale) := by
  have hs : 0 ≤ (scale : ℝ) := by exact_mod_cast scale_pos.le
  have hcast : ((n * scale : ℤ) : ℝ) = (n : ℝ) * scale := by rw [Int.cast_mul]
  have hsq : (Real.sqrt ((n * scale : ℤ) : ℝ) / scale) ^ 2 = (n : ℝ) / scale := by
    rw [hcast, div_pow, Real.sq_sqrt (mul_nonneg (by exact_mod_cast hn) hs), pow_two]
    field_simp
  have hnn : 0 ≤ Real.sqrt ((n * scale : ℤ) : ℝ) / scale := div_nonneg (Real.sqrt_nonneg _) hs
  calc
    Real.sqrt ((n * scale : ℤ) : ℝ) / scale
        = Real.sqrt ((Real.sqrt ((n * scale : ℤ) : ℝ) / scale) ^ 2) := by rw [Real.sqrt_sq hnn]
    _ = Real.sqrt ((n : ℝ) / scale) := by rw [hsq]

/-- Square root. The input interval lies in the nonnegative reals. -/
def sqrt (I : Enclosure) (h : 0 ≤ I.lo) : Enclosure where
  lo := Int.sqrt (I.lo * scale)
  hi := sqrtCeil (I.hi * scale)
  lo_le_hi := by
    have hhi : 0 ≤ I.hi := h.trans I.lo_le_hi
    have hlo := int_sqrt_le_real (mul_nonneg h scale_pos.le)
    have hmid : Real.sqrt ((I.lo * scale : ℤ) : ℝ) ≤ Real.sqrt ((I.hi * scale : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_mul]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast I.lo_le_hi)
        (by exact_mod_cast scale_pos.le))
    have hceil := real_sqrt_le_sqrtCeil (mul_nonneg hhi scale_pos.le)
    exact_mod_cast hlo.trans (hmid.trans hceil)

theorem sqrt_holds {I : Enclosure} {x : ℝ} (h : 0 ≤ I.lo) (hx : I.holds x) :
    (I.sqrt h).holds (Real.sqrt x) := by
  rcases hx with ⟨hlo, hhi⟩
  have hs : 0 ≤ (scale : ℝ) := by exact_mod_cast scale_pos.le
  have hhi0 : 0 ≤ I.hi := h.trans I.lo_le_hi
  unfold holds sqrt
  constructor
  · refine (div_le_div_of_nonneg_right (int_sqrt_le_real (mul_nonneg h scale_pos.le)) hs).trans ?_
    rw [sqrt_mul_scale_div h]
    exact Real.sqrt_le_sqrt hlo
  · refine le_trans ?_ (div_le_div_of_nonneg_right
      (real_sqrt_le_sqrtCeil (mul_nonneg hhi0 scale_pos.le)) hs)
    rw [sqrt_mul_scale_div hhi0]
    exact Real.sqrt_le_sqrt hhi

lemma ofInt_two_pos : 0 < (ofInt 2).lo := by
  unfold ofInt
  exact mul_pos (by norm_num) scale_pos

lemma ofInt_three_nonneg : 0 ≤ (ofInt 3).lo := by
  unfold ofInt
  exact mul_nonneg (by norm_num) scale_pos.le

/-- `√3 / 2` lies in the enclosure built from the integer square root. -/
theorem enclosure_triB : ((ofInt 3).sqrt ofInt_three_nonneg).div (ofInt 2)
    (Or.inl ofInt_two_pos) |>.holds (Real.sqrt 3 / 2) := by
  have h3 := sqrt_holds ofInt_three_nonneg (ofInt_holds 3)
  have h2 := ofInt_holds 2
  simpa using div_holds (Or.inl ofInt_two_pos) h3 h2

/-- Drop the negative part of an interval that reaches the nonnegative reals. -/
def nonnegPart (I : Enclosure) (h : 0 ≤ I.hi) : Enclosure where
  lo := max 0 I.lo
  hi := I.hi
  lo_le_hi := max_le h I.lo_le_hi

theorem nonnegPart_holds {I : Enclosure} {x : ℝ} (h : 0 ≤ I.hi) (hx0 : 0 ≤ x)
    (hx : I.holds x) : (I.nonnegPart h).holds x := by
  unfold holds nonnegPart
  refine ⟨?_, hx.2⟩
  have hs : 0 ≤ (scale : ℝ) := by exact_mod_cast scale_pos.le
  have hmul : max (0 : ℝ) (I.lo : ℝ) * (scale : ℝ)⁻¹ =
      max (0 : ℝ) ((I.lo : ℝ) * (scale : ℝ)⁻¹) := by
    simpa [zero_mul] using max_mul_of_nonneg (0 : ℝ) (I.lo : ℝ) (inv_nonneg.mpr hs)
  have hdiv : ((max 0 I.lo : ℤ) : ℝ) / scale = max (0 : ℝ) ((I.lo : ℝ) / scale) := by
    rw [Int.cast_max, Int.cast_zero, div_eq_mul_inv, hmul, ← div_eq_mul_inv]
  rw [hdiv]
  exact max_le hx0 hx.1

/-- Square root after replacing a negative lower endpoint by zero. -/
def sqrtNonneg (I : Enclosure) (h : 0 ≤ I.hi) : Enclosure :=
  (I.nonnegPart h).sqrt (le_max_left _ _)

theorem sqrtNonneg_holds {I : Enclosure} {x : ℝ} (h : 0 ≤ I.hi) (hx0 : 0 ≤ x)
    (hx : I.holds x) : (I.sqrtNonneg h).holds (Real.sqrt x) := by
  simpa [sqrtNonneg] using sqrt_holds (le_max_left (0 : ℤ) I.lo) (nonnegPart_holds h hx0 hx)

lemma mul_self_hi_nonneg (I : Enclosure) : 0 ≤ (I.mul I).hi := by
  have hnum : 0 ≤ cornerMax I I :=
    le_trans (mul_self_nonneg I.lo) (by
      unfold cornerMax
      exact le_trans (le_max_left _ _) (le_max_left _ _))
  have hreal : (0 : ℝ) ≤ ((-(-(cornerMax I I) / scale) : ℤ) : ℝ) := by
    refine le_trans ?_ (le_ceil_div (n := cornerMax I I) scale_pos)
    exact div_nonneg (by exact_mod_cast hnum) (by exact_mod_cast scale_pos.le)
  simpa [mul] using (by exact_mod_cast hreal : 0 ≤ -((-(cornerMax I I)) / scale))

end Enclosure

/-- An outward enclosure of one complex number, coordinate by coordinate. -/
structure CEnclosure where
  re : Enclosure
  im : Enclosure

namespace CEnclosure

def holds (z : CEnclosure) (w : ℂ) : Prop :=
  z.re.holds w.re ∧ z.im.holds w.im

def add (z w : CEnclosure) : CEnclosure where
  re := z.re.add w.re
  im := z.im.add w.im

theorem add_holds {z w : CEnclosure} {a b : ℂ} (ha : z.holds a) (hb : w.holds b) :
    (z.add w).holds (a + b) := by
  constructor
  · simpa [add, Complex.add_re] using Enclosure.add_holds ha.1 hb.1
  · simpa [add, Complex.add_im] using Enclosure.add_holds ha.2 hb.2

def sub (z w : CEnclosure) : CEnclosure where
  re := z.re.sub w.re
  im := z.im.sub w.im

theorem sub_holds {z w : CEnclosure} {a b : ℂ} (ha : z.holds a) (hb : w.holds b) :
    (z.sub w).holds (a - b) := by
  constructor
  · simpa [sub, Complex.sub_re] using Enclosure.sub_holds ha.1 hb.1
  · simpa [sub, Complex.sub_im] using Enclosure.sub_holds ha.2 hb.2

def mul (z w : CEnclosure) : CEnclosure where
  re := (z.re.mul w.re).sub (z.im.mul w.im)
  im := (z.re.mul w.im).add (z.im.mul w.re)

theorem mul_holds {z w : CEnclosure} {a b : ℂ} (ha : z.holds a) (hb : w.holds b) :
    (z.mul w).holds (a * b) := by
  constructor
  · simpa [mul, Complex.mul_re] using
      Enclosure.sub_holds (Enclosure.mul_holds ha.1 hb.1) (Enclosure.mul_holds ha.2 hb.2)
  · simpa [mul, Complex.mul_im] using
      Enclosure.add_holds (Enclosure.mul_holds ha.1 hb.2) (Enclosure.mul_holds ha.2 hb.1)

def smul (z : CEnclosure) (r : Enclosure) : CEnclosure where
  re := r.mul z.re
  im := r.mul z.im

theorem smul_holds {r : Enclosure} {z : CEnclosure} {c : ℝ} {a : ℂ}
    (hr : r.holds c) (hz : z.holds a) : (z.smul r).holds ((c : ℂ) * a) := by
  constructor
  · simpa [smul, Complex.re_ofReal_mul] using Enclosure.mul_holds hr hz.1
  · simpa [smul, Complex.im_ofReal_mul] using Enclosure.mul_holds hr hz.2

/-- Modulus, as the square root of the sum of the squared coordinates. -/
def norm (z : CEnclosure) : Enclosure :=
  let s := (z.re.mul z.re).add (z.im.mul z.im)
  s.sqrtNonneg (add_nonneg (Enclosure.mul_self_hi_nonneg z.re) (Enclosure.mul_self_hi_nonneg z.im))

theorem norm_holds {z : CEnclosure} {w : ℂ} (hw : z.holds w) : z.norm.holds ‖w‖ := by
  have hsum := Enclosure.add_holds (Enclosure.mul_holds hw.1 hw.1) (Enclosure.mul_holds hw.2 hw.2)
  have hx0 : 0 ≤ w.re * w.re + w.im * w.im :=
    add_nonneg (mul_self_nonneg w.re) (mul_self_nonneg w.im)
  have hhi := add_nonneg (Enclosure.mul_self_hi_nonneg z.re) (Enclosure.mul_self_hi_nonneg z.im)
  have hsqrt := Enclosure.sqrtNonneg_holds hhi hx0 hsum
  simpa [norm, Complex.norm_def, Complex.normSq_apply] using hsqrt

end CEnclosure

end Hyperu.Minorant
