module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

@[expose] public section

/-! # Exact change of basis used by the sign certificate -/

open Finset

namespace Hyperu.Minorant.SignCertificate

noncomputable def weight (d i : ℕ) (t : ℝ) : ℝ := t ^ i * (1-t) ^ (d-i) * d.choose i

theorem weight_sum (d : ℕ) (t : ℝ) : ∑ i ∈ range (d+1), weight d i t = 1 := by
  simpa [weight] using (add_pow t (1-t) d).symm

theorem weight_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 1) (d i : ℕ) : 0 ≤ weight d i t :=
  mul_nonneg (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _)) (Nat.cast_nonneg _)

/-- In degree `d`, the Bernstein ordinates of the monomial `t^r` are
`choose(i,r)/choose(d,r)`. This includes the constant and the top degree. -/
theorem weight_reproduces_power {d r : ℕ} (hr : r ≤ d) (t : ℝ) :
    ∑ i ∈ range (d+1), weight d i t * ((i.choose r : ℝ) / d.choose r) = t^r := by
  have hzero : (∑ i ∈ range r, weight d i t * ((i.choose r : ℝ) / d.choose r)) = 0 := by
    exact sum_eq_zero fun i hi => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  rw [← sum_range_add_sum_Ico _ (by omega : r ≤ d+1), hzero, zero_add, sum_Ico_eq_sum_range,
    show d+1-r = d-r+1 by omega]
  calc
    _ = ∑ k ∈ range (d-r+1), t^r * weight (d-r) k t := by
      apply sum_congr rfl
      intro k _
      have h := Nat.choose_mul (n := d) (k := r+k) (s := r) (by omega)
      simp only [Nat.add_sub_cancel_left] at h
      have h' : (d.choose (r+k) : ℝ) * ((r+k).choose r : ℝ) =
          (d.choose r : ℝ) * ((d-r).choose k : ℝ) := by exact_mod_cast h
      have hn : (d.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
      simp only [weight, pow_add, Nat.sub_add_eq]
      field_simp [hn]
      linear_combination t ^ r * t ^ k * (1-t) ^ (d-r-k) * h'
    _ = t^r := by rw [← mul_sum, weight_sum, mul_one]

/-- The power series truncated at degree `d` is exactly the Bernstein combination
evaluated by the finite arithmetic checker. -/
theorem bernstein_change_basis (c : ℕ → ℝ) (d : ℕ) (t : ℝ) :
    (∑ i ∈ range (d+1), weight d i t *
      ∑ r ∈ range (i+1), c r * ((i.choose r : ℝ) / d.choose r)) =
    ∑ r ∈ range (d+1), t^r * c r := by
  have extend (i : ℕ) (hi : i ∈ range (d+1)) :
      (∑ r ∈ range (i+1), c r * ((i.choose r : ℝ) / d.choose r)) =
        ∑ r ∈ range (d+1), c r * ((i.choose r : ℝ) / d.choose r) := by
    apply sum_subset (range_mono (mem_range.mp hi))
    intro r _ hr
    simp [Nat.choose_eq_zero_of_lt (by simpa using hr : i < r)]
  simp_rw [sum_congr rfl (fun i hi => congrArg (weight d i t * ·) (extend i hi)), mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [← weight_reproduces_power (by simpa using hr : r ≤ d) t, sum_mul]
  apply sum_congr rfl
  intro i _
  ring

end Hyperu.Minorant.SignCertificate
