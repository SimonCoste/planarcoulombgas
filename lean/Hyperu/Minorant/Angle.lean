module

public import Hyperu.Minorant.TrigEnc

@[expose] public section

/-!
# Sine and cosine of every integer multiple of `π/36`.

`sinCosPi36` covers the angles whose quarter is at most `1/4`. Every other
multiple reduces to one of those by the period `2π` and the reflection
`sin(2π - θ) = -sin θ`.
-/

open Hyperu.Minorant.Enclosure

namespace Hyperu.Minorant

/-- `1, …, 36`, the angles handled by the degree-8 Taylor enclosure. -/
def smallAngles : List ℕ := List.range' 1 36

set_option maxHeartbeats 0 in
theorem smallAngles_ready : ∀ m ∈ smallAngles,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale := by
  decide +kernel

lemma quarter_le {m : ℕ} (hhi : (quarterAngle m 4 2).hi * 4 ≤ scale) :
    Real.pi * m / 576 ≤ 1 / 4 := by
  have hx := quarterAngle_holds m 4 2
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hcast : ((quarterAngle m 4 2).hi : ℝ) * 4 ≤ scale := by exact_mod_cast hhi
  have hbound : ((quarterAngle m 4 2).hi : ℝ) / scale ≤ 1 / 4 := by
    rw [div_le_iff₀ hs]
    linarith
  exact hx.2.trans hbound

/-- Sine and cosine of `π m / 36` for `1 ≤ m ≤ 36`. -/
def cosSinSmall (m : ℕ) (hm : m ∈ smallAngles) : SinCos :=
  sinCosPi36 m 4 2 8 (smallAngles_ready m hm).1

lemma cosSinSmall_holds {m : ℕ} (hm : m ∈ smallAngles) :
    (cosSinSmall m hm).sinEnc.holds (Real.sin (Real.pi * m / 36)) ∧
      (cosSinSmall m hm).cosEnc.holds (Real.cos (Real.pi * m / 36)) := by
  have hready := smallAngles_ready m hm
  exact sinCosPi36_holds (smallAngles_ready m hm).1 (quarter_le hready.2)
    (by
      have hmem := List.mem_range'.mp hm
      omega)

/-- Residue of `m` modulo `72`. -/
def angleMod (m : ℕ) : ℕ := m % 72

/-- Representative in `0, …, 36`. -/
def angleBase (m : ℕ) : ℕ :=
  if angleMod m ≤ 36 then angleMod m else 72 - angleMod m

/-- The sine changes sign precisely when the residue exceeds `36`. -/
def angleFlip (m : ℕ) : Bool := decide (36 < angleMod m)

lemma angleBase_le (m : ℕ) : angleBase m ≤ 36 := by
  unfold angleBase
  split_ifs with h
  · exact h
  · have hr : angleMod m < 72 := by
      unfold angleMod
      exact Nat.mod_lt _ (by decide)
    omega

lemma angleBase_mem (m : ℕ) (hpos : 0 < angleBase m) : angleBase m ∈ smallAngles := by
  have hle := angleBase_le m
  unfold smallAngles
  rw [List.mem_range']
  refine ⟨angleBase m - 1, ?_, ?_⟩
  · omega
  · omega

lemma sin_angleMod (m : ℕ) :
    Real.sin (Real.pi * (m : ℝ) / 36) = Real.sin (Real.pi * (angleMod m : ℝ) / 36) := by
  have hdiv : (m : ℝ) = 72 * (m / 72 : ℕ) + angleMod m := by
    unfold angleMod
    exact_mod_cast (Nat.div_add_mod m 72).symm
  have harg : Real.pi * (m : ℝ) / 36 =
      Real.pi * (angleMod m : ℝ) / 36 + (m / 72 : ℕ) * (2 * Real.pi) := by
    rw [hdiv]
    ring
  rw [harg, Real.sin_add_nat_mul_two_pi]

lemma cos_angleMod (m : ℕ) :
    Real.cos (Real.pi * (m : ℝ) / 36) = Real.cos (Real.pi * (angleMod m : ℝ) / 36) := by
  have hdiv : (m : ℝ) = 72 * (m / 72 : ℕ) + angleMod m := by
    unfold angleMod
    exact_mod_cast (Nat.div_add_mod m 72).symm
  have harg : Real.pi * (m : ℝ) / 36 =
      Real.pi * (angleMod m : ℝ) / 36 + (m / 72 : ℕ) * (2 * Real.pi) := by
    rw [hdiv]
    ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

lemma sin_angleBase (m : ℕ) :
    Real.sin (Real.pi * (m : ℝ) / 36) =
      (if angleFlip m then -1 else 1) * Real.sin (Real.pi * (angleBase m : ℝ) / 36) := by
  rw [sin_angleMod]
  unfold angleFlip angleBase
  by_cases h : angleMod m ≤ 36
  · simp [h, decide_eq_false (not_lt_of_ge h)]
  · simp [h, decide_eq_true (not_le.mp h)]
    have hle : angleMod m ≤ 72 := by
      have hlt : angleMod m < 72 := by
        unfold angleMod
        exact Nat.mod_lt _ (by decide)
      exact le_of_lt hlt
    have hsub : ((72 - angleMod m : ℕ) : ℝ) = 72 - (angleMod m : ℝ) := by
      simpa using Nat.cast_sub hle
    have href : Real.pi * (angleMod m : ℝ) / 36 =
        2 * Real.pi - Real.pi * ((72 - angleMod m : ℕ) : ℝ) / 36 := by
      rw [hsub]
      ring
    rw [href, Real.sin_two_pi_sub]

lemma cos_angleBase (m : ℕ) :
    Real.cos (Real.pi * (m : ℝ) / 36) = Real.cos (Real.pi * (angleBase m : ℝ) / 36) := by
  rw [cos_angleMod]
  unfold angleBase
  by_cases h : angleMod m ≤ 36
  · simp [h]
  · simp [h]
    have hle : angleMod m ≤ 72 := by
      have hlt : angleMod m < 72 := by
        unfold angleMod
        exact Nat.mod_lt _ (by decide)
      exact le_of_lt hlt
    have hsub : ((72 - angleMod m : ℕ) : ℝ) = 72 - (angleMod m : ℝ) := by
      simpa using Nat.cast_sub hle
    have href : Real.pi * (angleMod m : ℝ) / 36 =
        2 * Real.pi - Real.pi * ((72 - angleMod m : ℕ) : ℝ) / 36 := by
      rw [hsub]
      ring
    rw [href, Real.cos_two_pi_sub]

/-- Sine and cosine of `π m / 36`. -/
def cosSinPi36 (m : ℕ) : SinCos :=
  if h : 0 < angleBase m then
    let sc := cosSinSmall (angleBase m) (angleBase_mem m h)
    if angleFlip m then ⟨sc.sinEnc.neg, sc.cosEnc⟩ else sc
  else
    ⟨Enclosure.ofInt 0, Enclosure.ofInt 1⟩

theorem cosSinPi36_holds (m : ℕ) :
    (cosSinPi36 m).sinEnc.holds (Real.sin (Real.pi * (m : ℝ) / 36)) ∧
      (cosSinPi36 m).cosEnc.holds (Real.cos (Real.pi * (m : ℝ) / 36)) := by
  unfold cosSinPi36
  by_cases h : 0 < angleBase m
  · rw [dite_eq_left h]
    have hsc := cosSinSmall_holds (angleBase_mem m h)
    by_cases hneg : angleFlip m
    · rw [ite_eq_left hneg]
      constructor
      · have hsin := Enclosure.neg_holds hsc.1
        have hgoal := sin_angleBase m
        simp only [hneg, ite_true] at hgoal
        simpa [hgoal] using hsin
      · simpa [cos_angleBase m] using hsc.2
    · rw [ite_eq_right hneg]
      constructor
      · have hgoal := sin_angleBase m
        simp only [hneg, ite_false, one_mul] at hgoal
        simpa [hgoal] using hsc.1
      · simpa [cos_angleBase m] using hsc.2
  · rw [dite_eq_right h]
    have hzero : angleBase m = 0 := by omega
    constructor
    · have hsin : Real.sin (Real.pi * (m : ℝ) / 36) = 0 := by
        rw [sin_angleBase, hzero]
        simp
      have hcast : ((0 : ℤ) : ℝ) = 0 := by norm_num
      simpa [hsin, hcast] using Enclosure.ofInt_holds (0 : ℤ)
    · have hcos : Real.cos (Real.pi * (m : ℝ) / 36) = 1 := by
        rw [cos_angleBase, hzero]
        simp
      have hcast : ((1 : ℤ) : ℝ) = 1 := by norm_num
      simpa [hcos, hcast] using Enclosure.ofInt_holds (1 : ℤ)

end Hyperu.Minorant
