module

public import Hyperu.Minorant.ExactPair
public import Hyperu.Minorant.JetIdReduction

@[expose] public section

/-!
# Nodal form of `MatchesJets`.

Records the four target families and the transport of jet equality into
`MatchesJets`, as algebraic preparation for the Schur identification.
-/

namespace Hyperu.Minorant

/-- Target jets of the Gaussian minorant at shell nodes. -/
noncomputable def targetJet (z : ℝ) (n : ℕ) (slope side : Bool) : ℝ :=
  if side then
    (if slope then deriv (minorantGz z) n else minorantGz z n)
  else
    0

/-- `MatchesJets` as four families of nodal equations. -/
theorem MatchesJets_iff_targets (p : CoefficientPair) (z : ℝ) :
    MatchesJets p z ↔
      (∀ n ∈ shellN, J1 p n = targetJet z n false true) ∧
        (∀ n ∈ shellN, deriv (J1 p) n = targetJet z n true true) ∧
        (∀ n ∈ shellN, J2 p n = targetJet z n false false) ∧
        (∀ n ∈ shellN, deriv (J2 p) n = targetJet z n true false) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n hn; simpa [targetJet] using h.value₁ n hn
    · intro n hn; simpa [targetJet] using h.slope₁ n hn
    · intro n hn; simpa [targetJet] using h.value₂ n hn
    · intro n hn; simpa [targetJet] using h.slope₂ n hn
  · intro ⟨h1, h2, h3, h4⟩
    exact ⟨fun n hn => by simpa [targetJet] using h1 n hn,
      fun n hn => by simpa [targetJet] using h2 n hn,
      fun n hn => by simpa [targetJet] using h3 n hn,
      fun n hn => by simpa [targetJet] using h4 n hn⟩

/-- `MatchesJets` depends only on the four nodal jet families of the pair. -/
theorem MatchesJets.of_jet_eq {p q : CoefficientPair} {z : ℝ}
    (h1 : ∀ n ∈ shellN, J1 p n = J1 q n ∧ deriv (J1 p) n = deriv (J1 q) n)
    (h2 : ∀ n ∈ shellN, J2 p n = J2 q n ∧ deriv (J2 p) n = deriv (J2 q) n)
    (hj : MatchesJets q z) : MatchesJets p z where
  value₁ := fun n hn => (h1 n hn).1.trans (hj.value₁ n hn)
  slope₁ := fun n hn => (h1 n hn).2.trans (hj.slope₁ n hn)
  value₂ := fun n hn => (h2 n hn).1.trans (hj.value₂ n hn)
  slope₂ := fun n hn => (h2 n hn).2.trans (hj.slope₂ n hn)

/-- Finite profile column is linear in `(c,d)`. -/
theorem finiteProfileColumn_linear (n : ℕ) (c₁ c₂ d₁ d₂ s : ℝ) :
    finiteProfileColumn n (c₁ + c₂) (d₁ + d₂) s =
      finiteProfileColumn n c₁ d₁ s + finiteProfileColumn n c₂ d₂ s := by
  unfold finiteProfileColumn
  ring

theorem finiteProfileColumn_smul (n : ℕ) (r c d s : ℝ) :
    finiteProfileColumn n (r * c) (r * d) s =
      r * finiteProfileColumn n c d s := by
  unfold finiteProfileColumn
  ring

end Hyperu.Minorant
