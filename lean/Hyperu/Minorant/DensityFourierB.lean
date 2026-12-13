module

public import Hyperu.Minorant.FourierIdBridge
public import Hyperu.Minorant.WaveProfile
public import Hyperu.Minorant.DensityBracket

@[expose] public section

/-!
# Continuous-density Fourier B-columns (Lemma~\ref{lem:spectral-cols}(2)).

For tail sources the opposite-side spectral measures are absolutely continuous
on the fifteen slots `(t_{j-1}, t_j)`. Integrating the wave jet envelope against
those densities recovers a column mass under `densityBGain`.
-/

open Complex
open scoped intervalIntegral ENNReal lp

namespace Hyperu.Minorant

/-- Slotwise density mass against the atom `(h,H)` weight at one finite node. -/
noncomputable def slotDensityMassC (src : ℕ) (n : minorantNodes) (j : ℤ) : ℝ :=
  (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j src t‖) *
    atomEndpointWeight n j

theorem slotDensityMassC_sum_le (src : ℕ) :
    ∑ n : minorantNodes, ∑ j ∈ Finset.Icc (1 : ℤ) 15, slotDensityMassC src n j ≤
      densityBGain := by
  simpa [slotDensityMassC] using density_columnC_le_gain src

/-- Obligation: cosine B-column pair mass under continuous slot densities. -/
def DensityCscColumn_le_mass : Prop :=
  ∀ src : ℕ, ∀ n : minorantNodes,
    |columnCscJetRe src (n, false)| + |columnCscJetRe src (n, true)| ≤
      ∑ j ∈ Finset.Icc (1 : ℤ) 15, slotDensityMassC src n j

/-- Obligation: cotangent B-column pair mass under continuous slot densities. -/
def DensityCotColumn_le_mass : Prop :=
  ∀ src : ℕ, ∀ n : minorantNodes,
    |columnCotJetRe src (n, false)| + |columnCotJetRe src (n, true)| ≤
      ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j src t‖) *
          atomEndpointWeight n j

private lemma sum_pair_abs (f : minorantNodes × Bool → ℝ) :
    (∑ dst : minorantNodes × Bool, |f dst|) =
      ∑ n : minorantNodes, (|f (n, false)| + |f (n, true)|) := by
  classical
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp [add_comm]

theorem fourierBColumn_ell1 (src : minorantTail × Bool) :
    ‖fourierBColumn src‖ = ∑ dst : minorantNodes × Bool, |fourierBEntry src dst| := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by norm_num
  have hℓ1 : ‖fourierBColumn src‖ =
      ∑ dst : minorantNodes × Bool, |fourierBColumn src dst| := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one, tsum_fintype] using
      (lp.norm_eq_tsum_rpow
        (E := fun _ : minorantNodes × Bool ↦ ℝ) (p := (1 : ℝ≥0∞)) hp
        (fourierBColumn src))
  refine hℓ1.trans (Finset.sum_congr rfl fun dst _ => ?_)
  rw [fourierBColumn_apply]

/-- Slotwise density jet bounds yield `DiscreteColumn_le_densityMass`. -/
theorem DiscreteColumn_le_densityMass.of_slot_bounds
    (hc : DensityCscColumn_le_mass) (hd : DensityCotColumn_le_mass) :
    DiscreteColumn_le_densityMass := by
  intro src
  rw [fourierBColumn_ell1, sum_pair_abs]
  by_cases hbit : src.2
  · let g : minorantNodes → ℝ := fun n =>
      ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j src.1.val t‖) *
          atomEndpointWeight n j
    have hsum : ∑ n : minorantNodes,
        (|fourierBEntry src (n, false)| + |fourierBEntry src (n, true)|) ≤
          ∑ n : minorantNodes, g n := by
      refine Finset.sum_le_sum fun n _ => ?_
      have hent :
          |fourierBEntry src (n, false)| + |fourierBEntry src (n, true)| =
            |columnCotJetRe src.1.val (n, false)| + |columnCotJetRe src.1.val (n, true)| := by
        simp [fourierBEntry, hbit]
      rw [hent]
      exact hd src.1.val n
    refine hsum.trans ?_
    simp only [hbit, ↓reduceIte, g]
    unfold densityColumnMassD
    rw [Finset.sum_comm]
  · let g : minorantNodes → ℝ := fun n =>
      ∑ j ∈ Finset.Icc (1 : ℤ) 15, slotDensityMassC src.1.val n j
    have hsum : ∑ n : minorantNodes,
        (|fourierBEntry src (n, false)| + |fourierBEntry src (n, true)|) ≤
          ∑ n : minorantNodes, g n := by
      refine Finset.sum_le_sum fun n _ => ?_
      have hent :
          |fourierBEntry src (n, false)| + |fourierBEntry src (n, true)| =
            |columnCscJetRe src.1.val (n, false)| + |columnCscJetRe src.1.val (n, true)| := by
        simp [fourierBEntry, hbit]
      rw [hent]
      exact hc src.1.val n
    refine hsum.trans ?_
    simp only [hbit, Bool.false_eq_true, ↓reduceIte, g]
    unfold densityColumnMassC slotDensityMassC
    rw [Finset.sum_comm]

end Hyperu.Minorant
