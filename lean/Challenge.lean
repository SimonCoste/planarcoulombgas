module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Sharp planar Gaussian minorants (Theorem C.1)

This is the Palomar Challenge surface for Appendix C of
Simon Coste, *The Planar Coulomb Gas* (2026). It restates the existence of a
radial real Schwartz minorant of the planar Gaussian on the unit-covolume
triangular lattice `A₂`, for every inverse temperature `α > 0`.

The Fourier transform is Mathlib's `𝓕`, namely
`∫ exp(-2π i ⟨x, ξ⟩) f(x) dx`. The Gaussian is `k_α(x) = exp(-π α ‖x‖²)`.

The Lean structure `MinorantAt` takes values in `ℂ` with a real-valuedness
hypothesis `(f x).im = 0`, rather than in `ℝ` as in the paper. That is a
representation choice, not a change of the mathematical claim: the real part
is the minorant, the Fourier transform is real and nonnegative, contact holds
on `A₂ \ {0}`, and vanishing holds on `A₂* \ {0}`.
-/

open scoped RealInnerProductSpace FourierTransform
open Complex

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Point with the given orthonormal coordinates. -/
def ofCoords (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

/-- `b = √3 / 2`. -/
noncomputable def triB : ℝ := Real.sqrt 3 / 2

/-- `b^{-1/2}`. -/
noncomputable def triScale : ℝ := Real.sqrt (triB⁻¹)

/-- Integer combination of the two unit-covolume `A₂` basis vectors. -/
noncomputable def latticePoint (m n : ℤ) : Plane :=
  ofCoords (triScale * (m : ℝ) + triScale / 2 * (n : ℝ))
    (triScale * triB * (n : ℝ))

/-- Unit-covolume triangular lattice `A₂`. -/
noncomputable def A2 : Set Plane :=
  Set.range fun p : ℤ × ℤ => latticePoint p.1 p.2

/-- Dual lattice: pairings against `A₂` are integers. -/
noncomputable def A2dual : Set Plane :=
  {ξ | ∀ m n : ℤ, ∃ k : ℤ, ⟪ξ, latticePoint m n⟫ = (k : ℝ)}

/-- Real Gaussian `k_α`. -/
noncomputable def gauss (α : ℝ) (x : Plane) : ℝ :=
  Real.exp (-Real.pi * α * ‖x‖ ^ 2)

/-- A sharp planar Gaussian minorant at inverse temperature `α`. -/
structure MinorantAt (α : ℝ) where
  f : SchwartzMap Plane ℂ
  realValued : ∀ x, (f x).im = 0
  radial : ∀ x y, ‖x‖ = ‖y‖ → f x = f y
  le_gauss : ∀ x, (f x).re ≤ gauss α x
  fourierReal : ∀ ξ, (𝓕 f ξ).im = 0
  fourierNonneg : ∀ ξ, 0 ≤ (𝓕 f ξ).re
  contact : ∀ a, a ∈ A2 → a ≠ 0 → f a = (gauss α a : ℂ)
  vanish : ∀ w, w ∈ A2dual → w ≠ 0 → 𝓕 f w = 0

/-- **Theorem C.1 (Sharp planar Gaussian minorants).**
For every inverse temperature `α > 0`, there exists a radial real-valued
Schwartz function `f : SchwartzMap Plane ℂ` with real nonnegative Fourier
transform `𝓕 f`, satisfying `f(x) ≤ exp(-π α ‖x‖²)` on `ℝ²`,
`f(a) = exp(-π α ‖a‖²)` for all nonzero `a ∈ A₂`, and `𝓕 f(w) = 0` for all
nonzero `w ∈ A₂*`. -/
theorem theorem_C1 {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) := by
  sorry
