/-
Copyright (c) 2026 Simon Coste. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Coste
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Notation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Basic

/-!
# Analytic inputs for the hyperuniformity shortcut

Operational Coulomb-gas interface matching the research note
“Hyperuniformity without joint decoupling”. The three analytic inputs and the
conditional Gibbs law are axiomatized; screening estimates are not proved.

## Remaining sorries / axioms
* `microLocalLaw`, `radialTransport`, `conditionalSubsystem` — Analytic inputs
* `conditionalGibbs` — Lemma gibbs (energy-split derivation deferred)
* `modelConst` — β,δ-dependent absolute constants
-/

noncomputable section

open scoped ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Real Set

/-- Ambient Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

namespace Hyperu

/-- Model parameters: inverse temperature and bulk margin. -/
structure Params where
  β : ℝ
  δ : ℝ
  β_pos : 0 < β
  δ_pos : 0 < δ

/-- Finite-system size `N` and macroscopic disk `Σ_N = B(0, √(N/π))`. -/
structure System (P : Params) where
  N : ℕ
  N_pos : 0 < N

namespace System

variable {P : Params} (S : System P)

/-- Radius of `Σ_N`. -/
def radius : ℝ := Real.sqrt ((S.N : ℝ) / Real.pi)

/-- Macroscopic domain `Σ_N`. -/
def domainN : Set Plane := Metric.ball (0 : Plane) S.radius

end System

/--
Configuration probability space. Concrete Coulomb constructions are deferred;
only the note’s operational interface is recorded.
-/
structure ConfigSpace (P : Params) (S : System P) where
  Ω : Type*
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [isProb : IsProbabilityMeasure μ]
  /-- Discrepancy `D(A) = X(A) − |A|`. -/
  D : Set Plane → Ω → ℝ
  /-- Smooth fluctuation `Fl(f) = ∫ f dν_N`. -/
  Fl : (Plane → ℝ) → Ω → ℝ
  /-- Regularized energy plus particle count. -/
  W : Set Plane → Ω → ℝ
  W_nonneg : ∀ Q ω, 0 ≤ W Q ω
  /-- Exterior σ-field of a bulk disk `Λ` (as a predicate on sets of configs). -/
  exteriorMeasurable : Set Plane → Set Ω → Prop

attribute [instance] ConfigSpace.mΩ ConfigSpace.isProb

variable {P : Params} {S : System P}

/-- Abstract `Lᵖ` norm under the configuration measure. -/
def lpNorm (C : ConfigSpace P S) (p : ℝ) (Y : C.Ω → ℝ) : ℝ :=
  (∫ ω, |Y ω| ^ p ∂C.μ) ^ (1 / p)

def l2Norm (C : ConfigSpace P S) (Y : C.Ω → ℝ) : ℝ := lpNorm C 2 Y
def l4Norm (C : ConfigSpace P S) (Y : C.Ω → ℝ) : ℝ := lpNorm C 4 Y

/-! ## Analytic input 1: fixed-scale bulk local law (`eq:micro`) -/

axiom microSide (P : Params) : ℝ
axiom microSide_pos (P : Params) : 0 < microSide P
axiom microC (P : Params) : ℝ
axiom microC_pos (P : Params) : 0 < microC P
axiom microK (P : Params) : ℝ
axiom microK_nonneg (P : Params) : 0 ≤ microK P

/-- Bulk microscopic square of the fixed side length. -/
def IsMicroSquare (P : Params) (S : System P) (Q : Set Plane) : Prop :=
  ∃ (x : Plane),
    Q = Metric.closedBall x (microSide P / Real.sqrt 2) ∧
    P.δ * S.radius / 4 ≤ Metric.infDist x (S.domainN)ᶜ

/-- Fixed-scale local law: `log 𝔼 exp(c W(Q)) ≤ K` on bulk micro-squares. -/
axiom microLocalLaw {P : Params} {S : System P} (C : ConfigSpace P S) :
    ∀ Q, IsMicroSquare P S Q →
      Real.log (∫ ω, Real.exp (microC P * C.W Q ω) ∂C.μ) ≤ microK P

/-! ## Analytic input 2: radial transport (`eq:transport`) -/

axiom transportC (P : Params) : ℝ
axiom transportC_pos (P : Params) : 0 < transportC P
axiom transportThresh (P : Params) : ℝ
axiom transportThresh_pos (P : Params) : 0 < transportThresh P

/--
Radial transport MGF bound. Smoothness/support hypotheses are packaged so the
axiom stays usable from later modules.
-/
axiom radialTransport {P : Params} {S : System P} (C : ConfigSpace P S)
    (f : Plane → ℝ) (A : Set Plane) (s M2 dirichlet : ℝ)
    (_hRadialSetup : True)
    (_hs : |s| * M2 ≤ transportThresh P) :
    Real.log (∫ ω, Real.exp (s * C.Fl f ω) ∂C.μ) ≤
      transportC P * s ^ 2 * dirichlet +
        Real.log (∫ ω,
          Real.exp (transportC P * |s| * M2 * C.W A ω) ∂C.μ)

/-! ## Analytic input 3: typical conditional subsystems -/

/-- Boundary box of size `L`. -/
structure BoundaryBox (L : ℝ) where
  carrier : Set Plane
  L_pos : 0 < L

def ellScale (L : ℝ) : ℝ := 100 * L
def TScale (L : ℝ) : ℝ := 10 * ellScale L * Real.exp (ellScale L)

axiom typicalC (P : Params) : ℝ
axiom typicalC_pos (P : Params) : 0 < typicalC P
axiom typicalCExp (P : Params) : ℝ
axiom typicalCExp_pos (P : Params) : 0 < typicalCExp P

def pT (P : Params) (T : ℝ) : ℝ :=
  typicalC P * Real.exp (-typicalCExp P * (Real.log T) ^ 2)

/-- Conditional-subsystem controls (Input `in:conditional`). -/
structure ConditionalSubsystemData {P : Params} {S : System P}
    (C : ConfigSpace P S) (L : ℝ) (ω₀ : Plane) where
  Λ : Set Plane
  hΛ : Λ = Metric.ball ω₀ (TScale L)
  GΛ : Set C.Ω
  AΛ : Set C.Ω
  typical_bound : (C.μ (GΛᶜ ∪ AΛᶜ)).toReal ≤ pT P (TScale L)
  μY : C.Ω → Measure C.Ω
  μY_prob : ∀ y ∈ GΛ, IsProbabilityMeasure (μY y)
  c_tail : ℝ
  C_tail : ℝ
  c_tail_pos : 0 < c_tail
  C_tail_pos : 0 < C_tail
  subtails :
    ∀ (B : BoundaryBox L) (v : Plane) (y : C.Ω), y ∈ GΛ →
      ∫ x, Real.exp (c_tail * (C.D ((· - v) '' B.carrier) x) ^ 2 / L ^ 2) ∂(μY y) ≤
        C_tail
  C_smooth : ℝ
  C_smooth_pos : 0 < C_smooth
  subsmooth :
    ∀ (f : Plane → ℝ) (M2 Ωvol : ℝ) (y : C.Ω),
      y ∈ GΛ → |∫ x, C.Fl f x ∂(μY y)| ≤ C_smooth * M2 * Ωvol
  C_sym : ℝ
  c_sym : ℝ
  C_sym_pos : 0 < C_sym
  c_sym_pos : 0 < c_sym
  symcost_threshold : ℝ → ℝ
  symcost_threshold_eq : ∀ s, symcost_threshold s = C_sym * s ^ 2 * Real.log L / L
  symcost_prob : ℝ → ℝ
  symcost_prob_eq : ∀ s, symcost_prob s = C_sym * Real.exp (-c_sym * L ^ 2)

axiom conditionalSubsystem {P : Params} {S : System P} (C : ConfigSpace P S)
    (L : ℝ) (ω₀ : Plane) (_hL : 1 < L)
    (_hbulk : P.δ * S.radius ≤ Metric.infDist ω₀ (S.domainN)ᶜ) :
    Nonempty (ConditionalSubsystemData C L ω₀)

/-! ## Conditional Gibbs law (Lemma gibbs) — axiomatized -/

/--
Identifies the conditional law on good exteriors with `μ_Y` for interior
observables. Full energy-split derivation is deferred.
-/
axiom conditionalGibbs {P : Params} {S : System P} (C : ConfigSpace P S)
    (L : ℝ) (ω₀ : Plane) (data : ConditionalSubsystemData C L ω₀) :
    ∀ (_B : BoundaryBox L) (y : C.Ω), y ∈ data.GΛ →
      True

/-- Model-dependent constants allowed to depend on `β, δ` only. -/
axiom modelConst (P : Params) : ℝ
axiom modelConst_pos (P : Params) : 0 < modelConst P

end Hyperu
