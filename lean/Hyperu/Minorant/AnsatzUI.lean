module

public import Hyperu.Minorant.ExactPair

@[expose] public section

/-! # Public names for the modulo-36 Fourier ansatz

The inputs depend on both coefficient lists, including their summable tails.
Choosing coefficients for a specified Gaussian is the interpolation problem. -/

open scoped FourierTransform
namespace Hyperu.Minorant

noncomputable abbrev ansatzU1 := U1
noncomputable abbrev ansatzU2 := U2
noncomputable abbrev ansatzF1 := F1
noncomputable abbrev ansatzF2 := F2

theorem ansatz_fourier_pair (p : CoefficientPair) :
    𝓕 (ansatzF1 p) = ansatzF2 p ∧ 𝓕 (ansatzF2 p) = ansatzF1 p :=
  fourier_F1_F2 p

end Hyperu.Minorant
