module

public import Hyperu.Minorant.WeightedNodalJets
public import Hyperu.Minorant.ExactPair
public import Hyperu.Minorant.SpectralInput

@[expose] public section

/-!
# Finite half of `J₁` at nodal radii.

The `H`-damped finite profile, after multiplication by `e^{π h s}`, contributes
`weightedFiniteProfile` to the radial jet. The remaining pieces are the tail
profile and the Fourier transform of the opposite side.
-/

open scoped FourierTransform

namespace Hyperu.Minorant

/-- Radial evaluation of the finite part of `nodeInput` before the jet weight. -/
theorem nodeInput_finite_radial (p : NodeList) (C : ℝ) (s : ℝ) (hs : 0 ≤ s) :
    (nodeInput p C (radiusPoint s)).re =
      finiteProfile p s * Real.exp (-(Real.pi * (minorantHH : ℝ)) * s) +
        tailProfile p C s * Real.exp (-(Real.pi * (minorantH : ℝ)) * s) := by
  have h := nodeInput_apply p C (radiusPoint s)
  have hS : minorantS (radiusPoint s) = s := minorantS_radiusPoint hs
  rw [h, hS, Complex.ofReal_re]

/-- Jet weight times the finite+tail radial input (before Fourier of the other side). -/
theorem weighted_nodeInput_re (p : NodeList) (C : ℝ) (s : ℝ) (hs : 0 ≤ s) :
    minorantJWeight s * (nodeInput p C (radiusPoint s)).re =
      weightedFiniteProfile p s + tailProfile p C s := by
  rw [nodeInput_finite_radial p C s hs, minorantJWeight, weightedFiniteProfile]
  have hη : Real.exp (-(Real.pi * (minorantHH : ℝ)) * s) =
      Real.exp (-(Real.pi * (minorantHH : ℝ) * s)) := by
    congr 1; ring
  have hηH : Real.exp (-(Real.pi * (minorantH : ℝ)) * s) =
      Real.exp (-(Real.pi * (minorantH : ℝ) * s)) := by
    congr 1; ring
  rw [hη, hηH, mul_add]
  have hfin :
      Real.exp (Real.pi * (minorantH : ℝ) * s) *
          (finiteProfile p s * Real.exp (-(Real.pi * (minorantHH : ℝ) * s))) =
        Real.exp (Real.pi * (minorantH : ℝ) * s) *
          (Real.exp (-(Real.pi * (minorantHH : ℝ) * s)) * finiteProfile p s) := by ring
  have htail :
      Real.exp (Real.pi * (minorantH : ℝ) * s) *
          (tailProfile p C s * Real.exp (-(Real.pi * (minorantH : ℝ) * s))) =
        tailProfile p C s := by
    calc
      Real.exp (Real.pi * (minorantH : ℝ) * s) *
          (tailProfile p C s * Real.exp (-(Real.pi * (minorantH : ℝ) * s))) =
        (Real.exp (Real.pi * (minorantH : ℝ) * s) *
          Real.exp (-(Real.pi * (minorantH : ℝ) * s))) * tailProfile p C s := by ring
      _ = Real.exp 0 * tailProfile p C s := by
          rw [← Real.exp_add]; congr 1; ring
      _ = tailProfile p C s := by simp
  rw [hfin, htail]

/-- `U₁` contribution to `J₁` before the Fourier partner. -/
theorem J1_U1_radial (p : CoefficientPair) (s : ℝ) (hs : 0 ≤ s) :
    minorantJWeight s * (U1 p (radiusPoint s)).re =
      weightedFiniteProfile p.1 s + tailProfile p.1 minorantC1 s := by
  simpa [U1] using weighted_nodeInput_re p.1 minorantC1 s hs

/-- Decompose `J₁` into the own-side weighted input plus the Fourier partner. -/
theorem J1_decomp (p : CoefficientPair) (s : ℝ) (hs : 0 ≤ s) :
    J1 p s =
      weightedFiniteProfile p.1 s + tailProfile p.1 minorantC1 s +
        minorantJWeight s * (𝓕 (U2 p) (radiusPoint s)).re := by
  unfold J1 F1
  have hU := J1_U1_radial p s hs
  change minorantJWeight s * ((U1 p + 𝓕 (U2 p)) (radiusPoint s)).re = _
  rw [add_apply, Complex.add_re, mul_add, hU]

end Hyperu.Minorant
