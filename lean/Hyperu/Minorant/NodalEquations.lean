module

public import Hyperu.Minorant.FiniteJets
public import Hyperu.Minorant.LinearJets
public import Hyperu.Minorant.ExactPair
public import Hyperu.Minorant.JetIdReduction

@[expose] public section

/-!
# Nodal equations from finite-profile jets.

`finiteProfile_jet` converts the value/slope of the finite input at a finite
node into the linear form `Q c` / `Q (d + D c)`. Combining with the weighted
jet `Jᵢ` and the target `G_z` is the finite half of the Schur system.
-/

namespace Hyperu.Minorant

/-- Finite-node value/slope of `finiteProfile` as a pair. -/
theorem finiteProfile_value_slope (p : NodeList) (m : minorantNodes) :
    finiteProfile p m.val = minorantQN m.val * p.c m ∧
      deriv (finiteProfile p) m.val =
        minorantQN m.val * (p.d m + minorantDN m.val * p.c m) := by
  have ⟨hv, hd⟩ := finiteProfile_jet p m
  exact ⟨hv, hd.deriv⟩

/-- The finite-block coefficient of a `NodeList` as an ℓ¹ finite jet. -/
noncomputable def finiteCoeffJet (p : NodeList) : FiniteJets :=
  ⟨fun i => if i.2 then p.d i.1 else p.c i.1, Memℓp.all _⟩

theorem finiteCoeffJet_c (p : NodeList) (m : minorantNodes) :
    finiteCoeffJet p (m, false) = p.c m := rfl

theorem finiteCoeffJet_d (p : NodeList) (m : minorantNodes) :
    finiteCoeffJet p (m, true) = p.d m := rfl

/-- Local finite jet coordinates `(value/Q, slope/Q - D·value/Q)`. -/
noncomputable def localJetCoords (p : NodeList) (m : minorantNodes) : ℝ × ℝ :=
  let Q := minorantQN m.val
  let v := finiteProfile p m.val
  let s := deriv (finiteProfile p) m.val
  (v / Q, s / Q - minorantDN m.val * (v / Q))

theorem localJetCoords_eq_coeff (p : NodeList) (m : minorantNodes)
    (hQ : minorantQN m.val ≠ 0) :
    localJetCoords p m = (p.c m, p.d m) := by
  have ⟨hv, hs⟩ := finiteProfile_value_slope p m
  apply Prod.ext
  · -- value/Q = c
    simp only [localJetCoords, hv]
    field_simp [hQ]
  · -- slope/Q - D*(value/Q) = d
    simp only [localJetCoords, hv, hs]
    field_simp [hQ]
    ring

/-- `nodeVectors` recovers the finite coefficient jet. -/
theorem nodeVectors_finiteCoeff (p : NodeList) :
    (nodeVectors p).1 = finiteCoeffJet p := by
  apply lp.ext
  funext ⟨m, b⟩
  cases b <;> rfl

end Hyperu.Minorant
