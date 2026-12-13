module

public import Hyperu.Minorant.Ansatz
public import Hyperu.Minorant.CertifiedInverse
public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section

/-! # The finite jet matrix as a bounded map on the correct ℓ¹ space -/

open scoped lp ENNReal Matrix
namespace Hyperu.Minorant

abbrev J := ℓ¹(minorantNodes × Bool, ℝ)
abbrev Mat := Matrix (Fin 20) (Fin 20) ℝ

/-- Increasing node order; the value row precedes the slope row at every node. -/
noncomputable def finiteJetOrder : Fin 20 ≃ minorantNodes × Bool :=
  finProdFinEquiv.symm.trans
    ((minorantNodes.orderIsoOfFin minorantNodes_card).toEquiv.prodCongr finTwoEquiv)

noncomputable def finiteJetsToVec (v : J) (i : Fin 20) := v (finiteJetOrder i)

noncomputable def finiteJetsOfVec (v : Fin 20 → ℝ) : J :=
  ⟨fun i => v (finiteJetOrder.symm i), Memℓp.all _⟩

theorem finiteJets_vec_roundtrip (v : Fin 20 → ℝ) : finiteJetsToVec (finiteJetsOfVec v) = v := by
  funext i
  change v (finiteJetOrder.symm (finiteJetOrder i)) = v i
  rw [Equiv.symm_apply_apply]

theorem finiteJets_roundtrip (v : J) : finiteJetsOfVec (finiteJetsToVec v) = v := by
  apply lp.ext
  funext i
  change v (finiteJetOrder (finiteJetOrder.symm i)) = v i
  rw [Equiv.apply_symm_apply]

private lemma finiteJetNorm (v : J) : ‖v‖ = ∑ i, |finiteJetsToVec v i| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1:ENNReal).toReal)]
  simpa [tsum_fintype, Real.norm_eq_abs, finiteJetsToVec, one_div_one] using
    (finiteJetOrder.sum_comp (fun j => |v j|)).symm

theorem norm_finiteJetsOfVec (v : Fin 20 → ℝ) :
    ‖finiteJetsOfVec v‖ = ∑ i, |v i| := by
  rw [← finiteJets_roundtrip (finiteJetsOfVec v), finiteJetNorm]
  simp [finiteJets_vec_roundtrip]

noncomputable def jetMatrixLinear (A : Mat) : J →ₗ[ℝ] J where
  toFun x := finiteJetsOfVec (A *ᵥ finiteJetsToVec x)
  map_add' x y := by
    have h : finiteJetsToVec (x+y) = finiteJetsToVec x + finiteJetsToVec y := rfl
    rw [h, Matrix.mulVec_add]; rfl
  map_smul' r x := by
    have h : finiteJetsToVec (r • x) = r • finiteJetsToVec x := rfl
    rw [h, Matrix.mulVec_smul]; rfl

lemma jetMatrix_bound (A : Mat) (v : J) :
    ‖jetMatrixLinear A v‖ ≤ colSumNorm A * ‖v‖ := by
  rw [finiteJetNorm, finiteJetNorm]
  change ∑ i, |finiteJetsToVec (finiteJetsOfVec (A *ᵥ finiteJetsToVec v)) i| ≤ _
  rw [finiteJets_vec_roundtrip]
  exact colSumNorm_mulVec A _

noncomputable def jetMatrix (A : Mat) : J →L[ℝ] J :=
  (jetMatrixLinear A).mkContinuous _ (jetMatrix_bound A)

theorem jetMatrix_norm_le (A : Mat) : ‖jetMatrix A‖ ≤ colSumNorm A :=
  (jetMatrixLinear A).mkContinuous_norm_le (colSumNorm_nonneg _) _

theorem jetMatrix_mul (A B : Mat) : jetMatrix (A*B) = (jetMatrix A).comp (jetMatrix B) := by
  ext1 v
  change finiteJetsOfVec ((A*B) *ᵥ finiteJetsToVec v) =
      finiteJetsOfVec (A *ᵥ finiteJetsToVec (finiteJetsOfVec (B *ᵥ finiteJetsToVec v)))
  rw [finiteJets_vec_roundtrip, Matrix.mulVec_mulVec]

theorem jetMatrix_one : jetMatrix 1 = 1 := by
  ext1 v
  change finiteJetsOfVec ((1:Mat) *ᵥ finiteJetsToVec v) = v
  rw [Matrix.one_mulVec, finiteJets_roundtrip]

private lemma jet_inverse_of_matrix {A : Mat} {N : ℝ}
    (h : ∃ B, A*B = 1 ∧ B*A = 1 ∧ colSumNorm B < N) :
    ∃ L : J →L[ℝ] J, (jetMatrix A).comp L = 1 ∧ L.comp (jetMatrix A) = 1 ∧ ‖L‖ < N := by
  obtain ⟨B,h₁,h₂,hN⟩ := h
  exact ⟨jetMatrix B, by rw [← jetMatrix_mul,h₁,jetMatrix_one],
    by rw [← jetMatrix_mul,h₂,jetMatrix_one], (jetMatrix_norm_le B).trans_lt hN⟩

theorem jetMatrix_minus_resolvent {A : Mat} (hA : entryIn resolventPack.minusA A) :
    ∃ L : J →L[ℝ] J, (jetMatrix A).comp L = 1 ∧ L.comp (jetMatrix A) = 1 ∧ ‖L‖ < 1616/100 :=
  jet_inverse_of_matrix (certified_minus_inverse hA)

theorem jetMatrix_plus_resolvent {A : Mat} (hA : entryIn resolventPack.plusA A) :
    ∃ L : J →L[ℝ] J, (jetMatrix A).comp L = 1 ∧ L.comp (jetMatrix A) = 1 ∧ ‖L‖ < 389/100 :=
  jet_inverse_of_matrix (certified_plus_inverse hA)

end Hyperu.Minorant
