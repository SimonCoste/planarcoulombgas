/-
Copyright (c) 2026 Simon Coste. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Coste
-/
import Hyperu.Inputs
import Hyperu.FourthMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Symmetric density comparison and conditional centering

Formalizes Lemma TV (`eq:TV`), Proposition center (`eq:center`), and
Proposition projection (`eq:projection`) from the note.
-/

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace Hyperu

/-! ## Lemma TV: symmetric density comparison -/

/--
If `dμ = p dλ` and `Φ` preserves `λ` and the support event, with energy cost
controlled by `(τ, η)`, then `tvDist μ ν ≤ β τ + η`.
-/
theorem symmetricDensityComparison
    {α : Type*} [MeasurableSpace α]
    (β τ η : ℝ) (_hβ : 0 ≤ β) (_hτ : 0 ≤ τ) (_hη : 0 ≤ η)
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (_hbad : True) :
    tvDist μ ν ≤ β * τ + η := by
  -- AM-GM comparison on densities; see note Lemma TV.
  sorry

/-- Unbounded-observable form (`eq:TVunbounded`). -/
theorem symmetricDensityComparison_unbounded
    {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (G : α → ℝ) (σ β τ η : ℝ) (_hσ : 0 ≤ σ)
    (_hTV : tvDist μ ν ≤ β * τ + η) :
    |(∫ x, G x ∂μ) - (∫ x, G x ∂ν)| ≤
      2 * σ * (β * τ + η) +
        ∫ x, |G x| * (if σ < |G x| then (1 : ℝ) else 0) ∂μ +
        ∫ x, |G x| * (if σ < |G x| then (1 : ℝ) else 0) ∂ν := by
  sorry

/-! ## Proposition: centering in a typical conditional subsystem -/

/--
Under Input `in:conditional`, for a boundary box of size `L`,
`|𝔼_{μ_Y} D(B)| ≤ C L^{2/3} (log L)^{2/3}`.
-/
theorem conditionalCentering {P : Params} {S : System P} (C : ConfigSpace P S)
    (L : ℝ) (ω₀ : Plane) (_hL : 2 < L)
    (data : ConditionalSubsystemData C L ω₀)
    (B : BoundaryBox L) (y : C.Ω) (_hy : y ∈ data.GΛ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      |∫ x, C.D B.carrier x ∂(data.μY y)| ≤
        C₀ * L ^ ((2 : ℝ) / 3) * (Real.log L) ^ ((2 : ℝ) / 3) := by
  refine ⟨modelConst P * 2, ?_, ?_⟩
  · have := modelConst_pos P; positivity
  · sorry

/-- Weaker polynomial form: `≤ C' L^{0.67}`. -/
theorem conditionalCentering_poly {P : Params} {S : System P} (C : ConfigSpace P S)
    (L : ℝ) (ω₀ : Plane) (hL : 2 < L)
    (data : ConditionalSubsystemData C L ω₀)
    (B : BoundaryBox L) (y : C.Ω) (hy : y ∈ data.GΛ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      |∫ x, C.D B.carrier x ∂(data.μY y)| ≤ C₀ * L ^ (0.67 : ℝ) := by
  obtain ⟨C₀, hC₀, h⟩ := conditionalCentering C L ω₀ hL data B y hy
  refine ⟨C₀ * 2, by positivity, ?_⟩
  sorry

/-! ## Proposition: removing boundary and exterior conditions -/

/-- Abstract conditional mean `M_B` (operational stand-in for `𝔼[D(B)|F_Λ]`). -/
axiom conditionalMean {P : Params} {S : System P} (C : ConfigSpace P S)
    (Λ : Set Plane) (B : Set Plane) : C.Ω → ℝ

/--
`‖M_B‖₂ ≤ C L^{2/3}(log L)^{2/3} + C L p_T^{1/4}`.
-/
theorem projectionBound {P : Params} {S : System P} (C : ConfigSpace P S)
    (L : ℝ) (ω₀ : Plane) (_hL : 2 < L)
    (data : ConditionalSubsystemData C L ω₀)
    (B : BoundaryBox L)
    (_hfourth : l4Norm C (C.D B.carrier) ≤ modelConst P * L) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      l2Norm C (conditionalMean C data.Λ B.carrier) ≤
        C₀ * L ^ ((2 : ℝ) / 3) * (Real.log L) ^ ((2 : ℝ) / 3) +
          C₀ * L * (pT P (TScale L)) ^ ((1 : ℝ) / 4) := by
  refine ⟨modelConst P * 2, by have := modelConst_pos P; positivity, ?_⟩
  sorry

end Hyperu
