module

public import Hyperu.Minorant.J1FiniteHalf
public import Hyperu.Minorant.J2FiniteHalf
public import Hyperu.Minorant.NodalEquations
public import Hyperu.Minorant.LinearJets

@[expose] public section

/-!
# Nodal bridge from weighted finite profiles to `MatchesJets`.

At a finite node the weighted finite profile contributes the standard
`e^{-π η n} Q (c, d+(D-π η)c)` jet. The remaining pieces of `Jᵢ` are the
tail profile and the Fourier partner; matching the Gaussian targets is
equivalent to a linear system on the coefficient jets once those remainders
are identified with the Schur blocks `r + B w` and `s + C u + D w`.
-/

open scoped FourierTransform

namespace Hyperu.Minorant

/-- Finite-node value of `J₁` before the Fourier partner of `U₂`. -/
theorem J1_finite_value (p : CoefficientPair) (m : minorantNodes) :
    weightedFiniteProfile p.1 m.val =
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) *
        minorantQN m.val * p.1.c m :=
  weightedFiniteProfile_value p.1 m

/-- Finite-node slope of the weighted finite profile on side one. -/
theorem J1_finite_slope (p : CoefficientPair) (m : minorantNodes) :
    deriv (weightedFiniteProfile p.1) m.val =
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * minorantQN m.val *
        (p.1.d m + (minorantDN m.val - Real.pi * (minorantEta : ℝ)) * p.1.c m) :=
  weightedFiniteProfile_deriv p.1 m

/-- Finite-node value of the weighted finite profile on side two. -/
theorem J2_finite_value (p : CoefficientPair) (m : minorantNodes) :
    weightedFiniteProfile p.2 m.val =
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) *
        minorantQN m.val * p.2.c m :=
  weightedFiniteProfile_value p.2 m

/-- Finite-node slope of the weighted finite profile on side two. -/
theorem J2_finite_slope (p : CoefficientPair) (m : minorantNodes) :
    deriv (weightedFiniteProfile p.2) m.val =
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * minorantQN m.val *
        (p.2.d m + (minorantDN m.val - Real.pi * (minorantEta : ℝ)) * p.2.c m) :=
  weightedFiniteProfile_deriv p.2 m

/-- Radial nonnegativity of every finite node (needed for `Jᵢ_decomp`). -/
theorem minorantNodes_nonneg (m : minorantNodes) : (0 : ℝ) ≤ m.val := by
  exact_mod_cast Nat.zero_le m.val

/-- Every finite interpolation node lies on the shell lattice. -/
theorem minorantNodes_mem_shellN (m : minorantNodes) : m.val ∈ shellN := by
  refine ⟨Nat.pos_of_ne_zero ?_, ?_⟩
  · have hmin : ∀ k ∈ minorantNodes, 1 ≤ k := by decide
    exact Nat.pos_iff_ne_zero.mp (Nat.succ_le_iff.mp (hmin m.val m.property))
  · have hmod : m.val % 36 = m.val := Nat.mod_eq_of_lt (by
      have hle : ∀ k ∈ minorantNodes, k ≤ 21 := by decide
      exact Nat.lt_of_le_of_lt (hle m.val m.property) (by decide))
    rw [hmod]
    exact minorantNodes_subset m.property

/-- `J₁` at a finite node splits into weighted finite + tail + Fourier partner. -/
theorem J1_at_finite_node (p : CoefficientPair) (m : minorantNodes) :
    J1 p m.val =
      weightedFiniteProfile p.1 m.val + tailProfile p.1 minorantC1 m.val +
        minorantJWeight m.val * (𝓕 (U2 p) (radiusPoint m.val)).re :=
  J1_decomp p m.val (minorantNodes_nonneg m)

/-- `J₂` at a finite node splits into weighted finite + tail + Fourier partner. -/
theorem J2_at_finite_node (p : CoefficientPair) (m : minorantNodes) :
    J2 p m.val =
      weightedFiniteProfile p.2 m.val + tailProfile p.2 minorantC2 m.val +
        minorantJWeight m.val * (𝓕 (U1 p) (radiusPoint m.val)).re :=
  J2_decomp p m.val (minorantNodes_nonneg m)

/-- Local finite jet coordinates of a `NodeList` recover `(c,d)`. -/
theorem finite_local_coords (p : NodeList) (m : minorantNodes) :
    localJetCoords p m = (p.c m, p.d m) :=
  localJetCoords_eq_coeff p m (by
    have := nodeQ_ne_zero_finite m
    simpa [nodeQD, Complex.ofReal_eq_zero] using this)

/-- The finite coefficient jet is the ℓ¹ packaging of `(c,d)`. -/
theorem finiteCoeffJet_eq_nodeVectors (p : NodeList) :
    finiteCoeffJet p = (nodeVectors p).1 :=
  (nodeVectors_finiteCoeff p).symm

end Hyperu.Minorant
