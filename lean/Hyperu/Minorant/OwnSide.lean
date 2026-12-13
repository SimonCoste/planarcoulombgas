module

public import Hyperu.Minorant.Ansatz
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Own-side tail.

The geometric series that bounds the map sending a periodic column to its
copies at `n + 36ℓ`.
-/

namespace Hyperu.Minorant

lemma ownSide_ratio_norm :
    ‖Real.exp (-(36 * Real.pi * (minorantEta : ℝ)))‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_lt_one_iff.mpr ?_
  unfold minorantEta
  nlinarith [Real.pi_pos]

/-- `∑_{k ≥ 0} exp(-36 π η (k + 1)) = exp(-36 π η) / (1 - exp(-36 π η))`. -/
lemma ownSide_geometric :
    ∑' k : ℕ, Real.exp (-(36 * Real.pi * (minorantEta : ℝ)) * ((k : ℝ) + 1)) =
      Real.exp (-(36 * Real.pi * (minorantEta : ℝ))) /
        (1 - Real.exp (-(36 * Real.pi * (minorantEta : ℝ)))) := by
  set r : ℝ := Real.exp (-(36 * Real.pi * (minorantEta : ℝ)))
  have hr : ‖r‖ < 1 := ownSide_ratio_norm
  have hterm : ∀ k : ℕ,
      Real.exp (-(36 * Real.pi * (minorantEta : ℝ)) * ((k : ℝ) + 1)) = r ^ (k + 1) := by
    intro k
    have hcast : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast, mul_comm]
    simpa [r] using Real.exp_nat_mul (-(36 * Real.pi * (minorantEta : ℝ))) (k + 1)
  simp_rw [hterm]
  have hsum : Summable fun k : ℕ => r ^ k := summable_geometric_of_norm_lt_one hr
  have hshift : ∑' k : ℕ, r ^ (k + 1) = r * ∑' k : ℕ, r ^ k := by
    rw [← hsum.tsum_mul_left]
    refine tsum_congr ?_
    intro k
    rw [pow_succ, mul_comm]
  rw [hshift, tsum_geometric_of_norm_lt_one hr]
  field_simp

/-- The value-and-slope jet `Q (c, d + D c)`. -/
noncomputable def jetOf (Q D c d : ℂ) : ℂ × ℂ :=
  (Q * c, Q * (d + D * c))

/-- The change in `(c, d)` produced by cancelling a contribution of jet `(z, z')`. -/
noncomputable def jetCorrection (Q D z z' : ℂ) : ℂ × ℂ :=
  (Q⁻¹ * -z, Q⁻¹ * (D * z - z'))

lemma jet_correction (Q D c d z z' : ℂ) (hQ : Q ≠ 0) :
    jetOf Q D (c + Q⁻¹ * -z) (d + Q⁻¹ * (D * z - z')) =
      (Q * c - z, Q * (d + D * c) - z') := by
  unfold jetOf
  apply Prod.ext
  · field_simp [hQ]
    ring
  · field_simp [hQ]
    ring

/-- One opposite-side wave of amplitude `lam * w` and slope factor `i π ζ`. -/
lemma wave_jet (Q D lam w ζ : ℂ) :
    jetCorrection Q D (lam * w) (lam * w * (I * Real.pi * ζ)) =
      (Q⁻¹ * lam * w * -1, Q⁻¹ * lam * w * (D - I * Real.pi * ζ)) := by
  unfold jetCorrection
  apply Prod.ext <;> ring

/-- The own-side factor `(1 + π η) / (exp(36 π η) - 1)`. -/
lemma ownSide_factor :
    (1 + Real.pi * (minorantEta : ℝ)) *
        (Real.exp (-(36 * Real.pi * (minorantEta : ℝ))) /
          (1 - Real.exp (-(36 * Real.pi * (minorantEta : ℝ))))) =
      (1 + Real.pi * (minorantEta : ℝ)) /
        (Real.exp (36 * Real.pi * (minorantEta : ℝ)) - 1) := by
  rw [Real.exp_neg]
  field_simp

end Hyperu.Minorant
