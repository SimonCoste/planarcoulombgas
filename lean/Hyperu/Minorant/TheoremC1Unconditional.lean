module

public import Hyperu.Minorant.ProfileBounds
public import Hyperu.Minorant.Theorem

@[expose] public section

/-!
# Unconditional formalization of Theorem C.1 (Sharp planar Gaussian minorants)

Assembles `trueJetBlocks_bounds`, `matchesJets_iff_trueJetBlocks`, and
`profileAccuracy_of_residuals` into `LargeBlockInput` and invokes
`gaussian_minorant_of_block_inputs` to prove Theorem C.1 unconditionally for all `α > 0`.
-/

namespace Hyperu.Minorant

noncomputable def largeBlockInput_unconditional {α : ℝ} (hα : 1 ≤ α) : LargeBlockInput hα where
  plus := trueJetBlocks hα true
  minus := trueJetBlocks hα false
  a₁ := compA1 hα
  a₂ := compA2 hα
  hplus := trueJetBlocks_bounds hα true
  hminus := trueJetBlocks_bounds hα false
  jets := matchesJets_iff_trueJetBlocks hα
  accuracy := profileAccuracy_of_residuals hα

/-- **Theorem C.1 (Sharp planar Gaussian minorants)**:
For every inverse temperature `α > 0`, there exists a radial real-valued Schwartz function
`f : SchwartzMap Plane ℂ` with real nonnegative Fourier transform `𝓕 f`, satisfying
`f(x) ≤ exp(-π α ‖x‖²)` on `ℝ²`, `f(a) = exp(-π α ‖a‖²)` for all nonzero `a ∈ A₂`,
and `𝓕 f(w) = 0` for all nonzero `w ∈ A₂*`. -/
theorem theorem_C1 {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  gaussian_minorant_of_block_inputs (fun _ hβ => ⟨largeBlockInput_unconditional hβ⟩) hα

end Hyperu.Minorant
