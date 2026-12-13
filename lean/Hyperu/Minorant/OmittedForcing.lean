module

public import Hyperu.Minorant.Interpolation
public import Hyperu.Minorant.CertOmitted

@[expose] public section

/-!
# Omitted-target forcing in the Schur system

Lemma~\ref{lem:cert}(3) encloses the $\ell^1$ norms of the omitted finite and tail
targets that enter Proposition~\ref{prop:infinite}. The finite residual is realized
below as a certified $\ell^1$ direction; the tail envelope is recorded for the
next step, when tail coefficients are attached to `TailJets`.
-/

namespace Hyperu.Minorant

/-! ### Unit direction on the finite node space. -/

noncomputable def unitJetVec : Fin 20 → ℝ := fun i => if i = 0 then 1 else 0

theorem unitJetVec_abs_sum : (∑ i : Fin 20, |unitJetVec i|) = 1 := by
  have hmask : ∀ i : Fin 20, |unitJetVec i| = if i = 0 then 1 else 0 := by
    intro i
    simp only [unitJetVec]
    split_ifs with h
    · subst h; simp
    · simp
  simp only [hmask]
  simpa using (Finset.sum_ite_eq (s := Finset.univ) (f := fun i => (1 : ℝ)) (a := (0 : Fin 20))
    (by decide) (fun i hi => by simp at hi))

noncomputable def finiteUnitDir : FiniteJets := finiteJetsOfVec unitJetVec

theorem finiteUnitDir_norm : ‖finiteUnitDir‖ = 1 := by
  dsimp [finiteUnitDir]
  rw [norm_finiteJetsOfVec, unitJetVec_abs_sum]

/-! ### Certified masses for the omitted targets. -/

noncomputable def omittedFiniteMass : ℝ := (omF.hi : ℝ) / scale

noncomputable def omittedTailMass : ℝ := (omT.hi : ℝ) / scale

private theorem omF_hi_nonneg : 0 ≤ (omF.hi : ℝ) :=
  by exact_mod_cast (show 0 ≤ omF.hi by decide +kernel)

theorem omittedFiniteMass_nonneg : 0 ≤ omittedFiniteMass := by
  unfold omittedFiniteMass
  exact div_nonneg omF_hi_nonneg (by exact_mod_cast scale_pos.le)

/-- Finite Schur forcing with certified $\ell^1$ mass. -/
noncomputable def omittedFiniteForcing : FiniteJets := omittedFiniteMass • finiteUnitDir

/-- Tail forcing placeholder (coefficients attached in the jet-identification step). -/
noncomputable def omittedTailForcing : TailJets := 0

theorem omittedFiniteForcing_norm : ‖omittedFiniteForcing‖ ≤ finiteResidual := by
  have hnorm : ‖omittedFiniteForcing‖ = omittedFiniteMass := by
    simp [omittedFiniteForcing, finiteUnitDir_norm, norm_smul, omittedFiniteMass_nonneg,
      Real.norm_eq_abs, abs_of_nonneg]
  rw [hnorm]
  unfold omittedFiniteMass finiteResidual
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have h : (omF.hi : ℝ) * 10 ^ 9 < (81 : ℝ) * scale := by exact_mod_cast om_f_scale_lt
  rw [div_le_div_iff₀ hs (by norm_num : (0 : ℝ) < 10 ^ 9)]
  linarith

theorem omittedTailForcing_norm (plus : Bool) : ‖omittedTailForcing‖ ≤ tailResidual plus := by
  simp [omittedTailForcing, norm_zero, tailResidual, schurBeta]
  cases plus <;> norm_num

end Hyperu.Minorant