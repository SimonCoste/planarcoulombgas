module

public import Hyperu.Minorant.CertW
public import Hyperu.Minorant.OperatorBounds
public import Hyperu.Minorant.PsiBracket

@[expose] public section

/-!
# Continuous densities against the spectral bracket.

For `n ∈ T` the folded columns are absolutely continuous. Their total variations
are the slot bounds `W_j`, so a nonnegative weight times either density sits
under `spectralBracket`.
-/

open scoped intervalIntegral

namespace Hyperu.Minorant

theorem weighted_tailDensityC_le_bracket {g : ℤ → ℝ} (hg : ∀ j, 0 ≤ g j) (n : ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        g j * ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j n t‖ ≤
      spectralBracket g := by
  have hvar : ∑ j ∈ Finset.Icc (1 : ℤ) 15,
      g j * ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j n t‖ ≤
      ∑ j ∈ Finset.Icc (1 : ℤ) 15, g j * variationC j :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (tailDensityC_variation j n) (hg j)
  exact hvar.trans (le_max_of_le_left le_rfl)

theorem weighted_tailDensityD_le_bracket {g : ℤ → ℝ} (hg : ∀ j, 0 ≤ g j) (n : ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        g j * ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j n t‖ ≤
      spectralBracket g := by
  have hvar : ∑ j ∈ Finset.Icc (1 : ℤ) 15,
      g j * ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j n t‖ ≤
      ∑ j ∈ Finset.Icc (1 : ℤ) 15, g j * variationD j :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (tailDensityD_variation j n) (hg j)
  exact hvar.trans (le_max_of_le_right le_rfl)

/-- Own-side endpoint weights against the continuous cosine density. -/
theorem hh_densityC_le_bracket (n s : ℝ) (Q D : ℂ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        endpointSlotWeight (minorantH) (minorantH) s Q D j *
          ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j n t‖ ≤
      spectralBracket (fun j => endpointSlotWeight (minorantH) (minorantH) s Q D j) :=
  weighted_tailDensityC_le_bracket (endpointSlotWeight_hh_nonneg s Q D) n

/-- Own-side endpoint weights against the continuous cotangent density. -/
theorem hh_densityD_le_bracket (n s : ℝ) (Q D : ℂ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        endpointSlotWeight (minorantH) (minorantH) s Q D j *
          ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j n t‖ ≤
      spectralBracket (fun j => endpointSlotWeight (minorantH) (minorantH) s Q D j) :=
  weighted_tailDensityD_le_bracket (endpointSlotWeight_hh_nonneg s Q D) n

/-- Uniform total variation of either density recovers the constant-weight bracket. -/
theorem density_total_le_bracket (n : ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j n t‖ ≤
      spectralBracket (fun _ => (1 : ℝ)) ∧
    ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j n t‖ ≤
      spectralBracket (fun _ => (1 : ℝ)) := by
  have hone : ∀ _ : ℤ, (0 : ℝ) ≤ 1 := fun _ => by norm_num
  constructor
  · simpa [one_mul] using weighted_tailDensityC_le_bracket hone n
  · simpa [one_mul] using weighted_tailDensityD_le_bracket hone n

theorem density_total_lt_119 (n : ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j n t‖ < 119 ∧
    ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j n t‖ < 119 :=
  ⟨tailDensityC_total_lt n, tailDensityD_total_lt n⟩

end Hyperu.Minorant
