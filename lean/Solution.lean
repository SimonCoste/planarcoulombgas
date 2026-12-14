module

public import Hyperu.Minorant.TheoremC1Unconditional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Proved solution

Same statement as `Challenge.lean`. The construction is
`Hyperu.Minorant.theorem_C1`; the conversion below identifies the Challenge
surface with the library types. `Plane` is definitionally
`EuclideanSpace ℝ (Fin 2)` in both developments.
-/

open scoped RealInnerProductSpace FourierTransform
open Complex

abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

def ofCoords (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

noncomputable def triB : ℝ := Real.sqrt 3 / 2

noncomputable def triScale : ℝ := Real.sqrt (triB⁻¹)

noncomputable def latticePoint (m n : ℤ) : Plane :=
  ofCoords (triScale * (m : ℝ) + triScale / 2 * (n : ℝ))
    (triScale * triB * (n : ℝ))

noncomputable def A2 : Set Plane :=
  Set.range fun p : ℤ × ℤ => latticePoint p.1 p.2

noncomputable def A2dual : Set Plane :=
  {ξ | ∀ m n : ℤ, ∃ k : ℤ, ⟪ξ, latticePoint m n⟫ = (k : ℝ)}

noncomputable def gauss (α : ℝ) (x : Plane) : ℝ :=
  Real.exp (-Real.pi * α * ‖x‖ ^ 2)

structure MinorantAt (α : ℝ) where
  f : SchwartzMap Plane ℂ
  realValued : ∀ x, (f x).im = 0
  radial : ∀ x y, ‖x‖ = ‖y‖ → f x = f y
  le_gauss : ∀ x, (f x).re ≤ gauss α x
  fourierReal : ∀ ξ, (𝓕 f ξ).im = 0
  fourierNonneg : ∀ ξ, 0 ≤ (𝓕 f ξ).re
  contact : ∀ a, a ∈ A2 → a ≠ 0 → f a = (gauss α a : ℂ)
  vanish : ∀ w, w ∈ A2dual → w ≠ 0 → 𝓕 f w = 0

private lemma latticePoint_lib (m n : ℤ) :
    latticePoint m n = Hyperu.Minorant.latticePoint m n := by
  simp [latticePoint, ofCoords, triB, triScale, Hyperu.Minorant.latticePoint_eq_coords,
    Hyperu.Minorant.ofCoords, Hyperu.Minorant.triB, Hyperu.Minorant.triScale]

private lemma A2_lib : A2 = Hyperu.Minorant.A2 := by
  ext a
  constructor
  · rintro ⟨⟨m, n⟩, rfl⟩
    exact ⟨(m, n), (latticePoint_lib m n).symm⟩
  · rintro ⟨⟨m, n⟩, rfl⟩
    exact ⟨(m, n), latticePoint_lib m n⟩

private lemma A2dual_lib : A2dual = Hyperu.Minorant.A2dual := by
  ext ξ
  simp only [A2dual, Hyperu.Minorant.A2dual, Set.mem_ofPred_eq, latticePoint_lib]

private lemma gauss_lib (α : ℝ) (x : Plane) :
    gauss α x = Hyperu.Minorant.gauss α x := by
  simp [gauss, Hyperu.Minorant.gauss]

private def convert {α : ℝ} (m : Hyperu.Minorant.MinorantAt α) : MinorantAt α where
  f := m.f
  realValued := m.realValued
  radial := m.radial
  le_gauss := by
    intro x
    simpa [gauss_lib] using m.le_gauss x
  fourierReal := m.fourierReal
  fourierNonneg := m.fourierNonneg
  contact := by
    intro a ha hne
    have ha' : a ∈ Hyperu.Minorant.A2 := by simpa [A2_lib] using ha
    simpa [gauss_lib] using m.contact a ha' hne
  vanish := by
    intro w hw hne
    have hw' : w ∈ Hyperu.Minorant.A2dual := by simpa [A2dual_lib] using hw
    exact m.vanish w hw' hne

theorem theorem_C1 {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  (Hyperu.Minorant.theorem_C1 hα).map convert
