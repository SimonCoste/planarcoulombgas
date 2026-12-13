module

public import Hyperu.Minorant.Columns
public import Hyperu.Minorant.OperatorBounds
public import Hyperu.Minorant.WaveProfile

@[expose] public section

/-!
# Analytic Ψ brackets against the spectral measure.

`Ψ_{f,k,H}(W)` and `Ψ_{T,k,h}(W)` from Appendix C are the spectral brackets of
the endpoint jet weights.
-/

namespace Hyperu.Minorant

/-- Slot weight of the endpoint jet envelope at atom `j`, for fixed node data. -/
noncomputable def endpointSlotWeight (k v n : ℝ) (Q D : ℂ) (j : ℤ) : ℝ :=
  endpointJetWeight k v n Q D (waveDamp k v (minorantAtom j))

/-- Finite-node bracket `Ψ_{f,k,v}` against the slot variations. -/
noncomputable def PsiFinite (k v : ℝ) (nodes : Finset ℕ) (Q D : ℕ → ℂ) : ℝ :=
  spectralBracket fun j =>
    ∑ n ∈ nodes, endpointSlotWeight k v (n : ℝ) (Q n) (D n) j

/-- Tail bracket `Ψ_{T,k,v}` with one geometric period factor. -/
noncomputable def PsiTail (k v E : ℝ) (nodes : Finset ℕ) (Q D : ℕ → ℂ)
    (hE : 0 < E) : ℝ :=
  spectralBracket fun j =>
    (∑ n ∈ nodes, endpointSlotWeight k v (n : ℝ) (Q n) (D n) j) /
      (1 - Real.exp (-(36 * E)))

lemma endpointSlotWeight_nonneg {k v n : ℝ} {Q D : ℂ} {j : ℤ}
    (hB : 2 * k * v ≤ (minorantB : ℝ)) :
    0 ≤ endpointSlotWeight k v n Q D j := by
  unfold endpointSlotWeight endpointJetWeight
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (add_nonneg (add_nonneg (by norm_num) (norm_nonneg _)) (waveDamp_nonneg hB _)))
      (Real.sqrt_nonneg _))
    (Real.exp_pos _).le

lemma endpointSlotWeight_eq_phase {k v n : ℝ} (hk : k ≠ 0) (Q D : ℂ) (j : ℤ) :
    endpointSlotWeight k v n Q D j =
      ‖Q‖⁻¹ * (1 + ‖D‖ + ‖Complex.I * Real.pi * waveZeta k v (minorantAtom j)‖) *
        Real.sqrt (waveX k (5 / 6)) * Real.exp (-waveE k v (5 / 6) * n) := by
  unfold endpointSlotWeight endpointJetWeight
  rw [wave_phase_curvature hk]

/-- Weighted discrete cosine masses sit under the spectral bracket of the weights. -/
theorem weighted_columnCsc_le_bracket {g : ℤ → ℝ} (hg : ∀ j, 0 ≤ g j) (n : ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15, g j * ‖columnCsc j n‖ ≤ spectralBracket g :=
  spectralBracket_columnCsc hg n

/-- Weighted discrete cotangent masses sit under the spectral bracket of the weights. -/
theorem weighted_columnCot_le_bracket {g : ℤ → ℝ} (hg : ∀ j, 0 ≤ g j) (n : ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15, g j * ‖columnCot j n‖ ≤ spectralBracket g :=
  spectralBracket_columnCot hg n

/-- Own-side endpoint slot weights are nonnegative. -/
theorem endpointSlotWeight_hh_nonneg (n : ℝ) (Q D : ℂ) (j : ℤ) :
    0 ≤ endpointSlotWeight (minorantH) (minorantH) n Q D j :=
  endpointSlotWeight_nonneg waveDamp_hh_coef

/-- The spectral bracket of the own-side endpoint weights dominates both columns. -/
theorem hh_bracket_dominates_columns (n s : ℝ) (Q D : ℂ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        endpointSlotWeight (minorantH) (minorantH) s Q D j * ‖columnCsc j n‖ ≤
      spectralBracket (fun j => endpointSlotWeight (minorantH) (minorantH) s Q D j) ∧
    ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        endpointSlotWeight (minorantH) (minorantH) s Q D j * ‖columnCot j n‖ ≤
      spectralBracket (fun j => endpointSlotWeight (minorantH) (minorantH) s Q D j) :=
  ⟨weighted_columnCsc_le_bracket (endpointSlotWeight_hh_nonneg s Q D) n,
    weighted_columnCot_le_bracket (endpointSlotWeight_hh_nonneg s Q D) n⟩

/-- Geometric period factor from the own-side damping rate. -/
noncomputable def hhPeriodFactor : ℝ :=
  1 / (1 - Real.exp (-(36 * waveE (minorantH) (minorantH) (5 / 6))))

lemma hhPeriodFactor_pos : 0 < hhPeriodFactor := by
  unfold hhPeriodFactor
  have hE : 0 < waveE (minorantH) (minorantH) (5 / 6) := by
    have := damping_hh_step
    linarith
  have hr : Real.exp (-(36 * waveE (minorantH) (minorantH) (5 / 6))) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  exact one_div_pos.mpr (by linarith)

/-- Far-copy majorant: variation times the geometric period sits under `schurDelta`. -/
theorem hh_period_variation_lt :
    119 * (Real.exp (-waveE (minorantH) (minorantH) (5 / 6) * 36) / 
      (1 - Real.exp (-(36 * waveE (minorantH) (minorantH) (5 / 6))))) <
      schurDelta :=
  hh_far_copy_lt (s := 36) le_rfl

theorem hh_period_variation_lt' :
    119 * (Real.exp (-waveE (minorantH) (minorantH) (5 / 6) * 36) * hhPeriodFactor) <
      schurDelta := by
  unfold hhPeriodFactor
  simpa [div_eq_mul_inv] using hh_period_variation_lt

end Hyperu.Minorant
