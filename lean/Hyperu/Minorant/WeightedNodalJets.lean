module

public import Hyperu.Minorant.NodalEquations
public import Hyperu.Minorant.ExactPair
public import Hyperu.Minorant.Profiles

@[expose] public section

/-!
# Weighted nodal jets of the finite profile.

Multiplication by `e^{π h s}` converts the `H`-damped finite input into the
weighted jet coordinate. At a finite node the resulting value/slope are the
standard `Q (c, d+(D-π η)c)` factors times `e^{-π η n}`.
-/

namespace Hyperu.Minorant

/-- Gap `H - h = η = 1/5`. -/
lemma minorantEta_real : (minorantEta : ℝ) = (minorantHH : ℝ) - (minorantH : ℝ) := by
  unfold minorantEta minorantHH minorantH
  norm_num

/-- The weight `e^{π h s}` times the `H`-damped finite profile. -/
noncomputable def weightedFiniteProfile (p : NodeList) (s : ℝ) : ℝ :=
  Real.exp (Real.pi * (minorantH : ℝ) * s) *
    (Real.exp (-(Real.pi * (minorantHH : ℝ) * s)) * finiteProfile p s)

theorem weightedFiniteProfile_eq (p : NodeList) (s : ℝ) :
    weightedFiniteProfile p s =
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * s) * finiteProfile p s := by
  unfold weightedFiniteProfile
  have hη := minorantEta_real
  calc
    Real.exp (Real.pi * (minorantH : ℝ) * s) *
        (Real.exp (-(Real.pi * (minorantHH : ℝ) * s)) * finiteProfile p s) =
      (Real.exp (Real.pi * (minorantH : ℝ) * s) *
        Real.exp (-(Real.pi * (minorantHH : ℝ) * s))) * finiteProfile p s := by ring
    _ = Real.exp (Real.pi * (minorantH : ℝ) * s + (-(Real.pi * (minorantHH : ℝ) * s))) *
        finiteProfile p s := by rw [Real.exp_add]
    _ = Real.exp (-(Real.pi * (minorantEta : ℝ)) * s) * finiteProfile p s := by
        congr 1
        rw [hη]
        ring

/-- Value of the weighted finite profile at a finite node. -/
theorem weightedFiniteProfile_value (p : NodeList) (m : minorantNodes) :
    weightedFiniteProfile p m.val =
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) *
        minorantQN m.val * p.c m := by
  rw [weightedFiniteProfile_eq, (finiteProfile_value_slope p m).1]
  ring

/-- Derivative of the weighted finite profile at a finite node. -/
theorem weightedFiniteProfile_hasDerivAt (p : NodeList) (m : minorantNodes) :
    HasDerivAt (weightedFiniteProfile p)
      (Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * minorantQN m.val *
        (p.d m + (minorantDN m.val - Real.pi * (minorantEta : ℝ)) * p.c m))
      m.val := by
  have h := finiteProfile_damped_jet p m (minorantEta : ℝ)
  have heq : weightedFiniteProfile p = fun s =>
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * s) * finiteProfile p s := by
    funext s; exact weightedFiniteProfile_eq p s
  rwa [heq]

theorem weightedFiniteProfile_deriv (p : NodeList) (m : minorantNodes) :
    deriv (weightedFiniteProfile p) m.val =
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * minorantQN m.val *
        (p.d m + (minorantDN m.val - Real.pi * (minorantEta : ℝ)) * p.c m) :=
  (weightedFiniteProfile_hasDerivAt p m).deriv

end Hyperu.Minorant
