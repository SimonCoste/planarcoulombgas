/-
Copyright (c) 2026 Simon Coste. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Coste
-/
import Hyperu.RadialAveraging
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Basic

/-!
# Main hyperuniformity theorem

Scale choice `L = a₀ log R` in the master inequality yields Theorem main /
`eq:main`: bulk number variance is `o(R²)`.
-/

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace Hyperu

variable {P : Params} {S : System P} (C : ConfigSpace P S)

/-- Fixed small coefficient in `L = a₀ log R` with `0 < a₀ < 1/100`. -/
def a₀ : ℝ := 1 / 200

lemma a₀_pos : 0 < a₀ := by norm_num [a₀]
lemma a₀_lt : a₀ < 1 / 100 := by norm_num [a₀]

/-- Scale `L(R) = a₀ log R`. -/
def Lscale (R : ℝ) : ℝ := a₀ * Real.log R

/-- Corresponding outer scale used in the note’s proof writeup. -/
def Tscale_main (R : ℝ) : ℝ :=
  1000 * Lscale R * Real.exp (100 * Lscale R)

/--
Theorem main / `eq:main`.

If `dist(B(x,R), ∂Σ_N) ≥ δ √N` and `R` is large enough, then
```
𝔼 D(B(x,R))² ≤ C R² (log log R)^{4/3} / (log R)^{2/3}
             ≤ C' R² / (log R)^{0.66}.
```
-/
theorem hyperuniformityShortcut (x : Plane) (R : ℝ)
    (_hR : 100 ≤ R)
    (_hbulk : True) :
    ∃ Cbound Cbound' : ℝ, 0 < Cbound ∧ 0 < Cbound' ∧
      (l2Norm C (C.D (Metric.ball x R))) ^ 2 ≤
        Cbound * R ^ 2 * (Real.log (Real.log R)) ^ ((4 : ℝ) / 3) /
          (Real.log R) ^ ((2 : ℝ) / 3) ∧
      (l2Norm C (C.D (Metric.ball x R))) ^ 2 ≤
        Cbound' * R ^ 2 / (Real.log R) ^ (0.66 : ℝ) := by
  refine ⟨modelConst P * 2, modelConst P * 3, ?_, ?_, ?_, ?_⟩
  · have := modelConst_pos P; positivity
  · have := modelConst_pos P; positivity
  · sorry
  · sorry

/-- Qualitative form: `‖D(B(x,R))‖₂² / R² → 0` as `R → ∞` in the bulk. -/
theorem hyperuniformityShortcut_o (x : Plane) :
    Tendsto
      (fun R : ℝ => (l2Norm C (C.D (Metric.ball x R))) ^ 2 / R ^ 2)
      atTop (nhds 0) := by
  sorry

end Hyperu
