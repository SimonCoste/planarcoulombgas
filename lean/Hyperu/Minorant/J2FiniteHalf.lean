module

public import Hyperu.Minorant.J1FiniteHalf

@[expose] public section

/-!
# Finite half of `J₂` at nodal radii.

Symmetric to `J1FiniteHalf`: the weight `e^{π h s}` times `U₂` contributes the
weighted finite and tail profiles, and `J₂` adds the Fourier partner of `U₁`.
-/

open scoped FourierTransform

namespace Hyperu.Minorant

/-- `U₂` contribution to `J₂` before the Fourier partner. -/
theorem J2_U2_radial (p : CoefficientPair) (s : ℝ) (hs : 0 ≤ s) :
    minorantJWeight s * (U2 p (radiusPoint s)).re =
      weightedFiniteProfile p.2 s + tailProfile p.2 minorantC2 s := by
  simpa [U2] using weighted_nodeInput_re p.2 minorantC2 s hs

/-- Decompose `J₂` into the own-side weighted input plus the Fourier partner. -/
theorem J2_decomp (p : CoefficientPair) (s : ℝ) (hs : 0 ≤ s) :
    J2 p s =
      weightedFiniteProfile p.2 s + tailProfile p.2 minorantC2 s +
        minorantJWeight s * (𝓕 (U1 p) (radiusPoint s)).re := by
  unfold J2 F2
  have hU := J2_U2_radial p s hs
  change minorantJWeight s * ((U2 p + 𝓕 (U1 p)) (radiusPoint s)).re = _
  rw [add_apply, Complex.add_re, mul_add, hU]

/-- Weighted finite profile at a finite node, ready for the Schur finite block. -/
theorem weightedFiniteProfile_at_node (p : NodeList) (m : minorantNodes) :
    weightedFiniteProfile p m.val =
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) *
        minorantQN m.val * p.c m :=
  weightedFiniteProfile_value p m

/-- Slope of the weighted finite profile at a finite node. -/
theorem weightedFiniteProfile_slope_at_node (p : NodeList) (m : minorantNodes) :
    deriv (weightedFiniteProfile p) m.val =
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * minorantQN m.val *
        (p.d m + (minorantDN m.val - Real.pi * (minorantEta : ℝ)) * p.c m) :=
  weightedFiniteProfile_deriv p m

end Hyperu.Minorant
