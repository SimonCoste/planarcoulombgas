/-
Copyright (c) 2026 Simon Coste. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Coste
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.Support

/-!
# Stationary spectral transfer (independent of the finite-volume proof)

Theorem spectral from the note: a stationary point process with a uniform
smooth-scale variance bound has disk number variance `O(R)`.

The Bochner / spectral representation is axiomatized; the transfer argument is
stated for subsequent formalization.
-/

noncomputable section

open MeasureTheory Real Set Filter ProbabilityTheory

namespace Hyperu.Spectral

/-- Ambient plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

instance : MeasurableSpace Plane := borel Plane
instance : BorelSpace Plane := ⟨rfl⟩

/-- Stationary second-order point process interface. -/
structure StationaryProcess where
  Ω : Type*
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [isProb : IsProbabilityMeasure μ]
  /-- Number of points in a Borel set. -/
  count : Set Plane → Ω → ℝ
  /-- Linear statistic against a test function. -/
  pair : (Plane → ℝ) → Ω → ℝ
  finite_second_moments :
    ∀ A : Set Plane, Bornology.IsBounded A →
      Integrable (fun ω => (count A ω) ^ 2) μ

attribute [instance] StationaryProcess.mΩ StationaryProcess.isProb

/-- Spectral measure of a stationary second-order random measure. -/
axiom spectralMeasure (X : StationaryProcess) : Measure Plane

/-- Abstract Fourier multiplier weight `|f̂(k)|²`. -/
axiom fourierWeight (f : Plane → ℝ) : Plane → ℝ
axiom fourierWeight_nonneg (f : Plane → ℝ) (k : Plane) : 0 ≤ fourierWeight f k

/-- Operational stand-in for `∫ ψ ≠ 0`. -/
axiom nonzeroIntegral (ψ : Plane → ℝ) : Prop

/--
Bochner-type spectral representation:
`Var(X(f)) = ∫ |f̂(k)|² dρ(k)` for smooth compactly supported `f`.
-/
axiom spectralRepresentation (X : StationaryProcess) (f : Plane → ℝ)
    (_hf : ContDiff ℝ ⊤ f) (_hsupp : HasCompactSupport f) :
    variance (X.pair f) X.μ = ∫ k, fourierWeight f k ∂(spectralMeasure X)

/-- Disk Fourier bound: `|1̂_{B_R}(k)|² ≤ C min(R⁴, R/|k|³)`. -/
axiom diskFourierBound (R : ℝ) (_hR : 1 ≤ R) (k : Plane) :
    fourierWeight ((Metric.ball (0 : Plane) R).indicator (fun _ => (1 : ℝ))) k ≤
      100 * min (R ^ 4) (R / (‖k‖ ^ 3 + 1))

/-- Low-frequency mass bound from a uniform smooth variance hypothesis. -/
axiom lowFrequencyMass (X : StationaryProcess) (ψ : Plane → ℝ)
    (_hψ : ContDiff ℝ ⊤ ψ) (_hsupp : HasCompactSupport ψ)
    (_hint : nonzeroIntegral ψ)
    (_hvar : ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s →
      variance (X.pair (fun y => ψ (s⁻¹ • y))) X.μ ≤ C)
    {u : ℝ} (_hu : 0 < u) (_hu1 : u ≤ 1) :
    (spectralMeasure X (Metric.ball (0 : Plane) u)).toReal ≤ 100 * u ^ 4

/-- High-frequency / translation-boundedness from local second moments. -/
axiom translationBounded (X : StationaryProcess) :
    ∃ C : ℝ, 0 < C ∧
      ∀ _z : Plane, (spectralMeasure X (Metric.ball _z 1)).toReal ≤ C

/--
Theorem spectral: smooth-scale variance bound ⇒ disk variance `O(R)`.
-/
theorem stationarySpectralTransfer (X : StationaryProcess)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ⊤ ψ) (hsupp : HasCompactSupport ψ)
    (hint : nonzeroIntegral ψ)
    (hvar : ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s →
      variance (X.pair (fun y => ψ (s⁻¹ • y))) X.μ ≤ C) :
    ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, 1 ≤ R →
        variance (X.count (Metric.ball (0 : Plane) R)) X.μ ≤ C * R := by
  refine ⟨1000, by norm_num, ?_⟩
  intro R _hR
  -- Split spectral integral into |k|≤1/R, 1/R<|k|≤1, |k|>1.
  sorry

end Hyperu.Spectral
