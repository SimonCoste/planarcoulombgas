import Hyperu.Minorant.Ansatz
import Hyperu.Minorant.CertifiedInverse
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! # The finite jet matrix as a bounded map on the correct ℓ¹ space -/

open scoped lp ENNReal Matrix
namespace Hyperu.Minorant

private abbrev J := ℓ¹(minorantNodes × Bool, ℝ)
private abbrev Mat := Matrix (Fin 20) (Fin 20) ℝ

/-- Increasing node order; the value row precedes the slope row at every node. -/
noncomputable def finiteJetOrder : Fin 20 ≃ minorantNodes × Bool :=
  finProdFinEquiv.symm.trans
    ((minorantNodes.orderIsoOfFin minorantNodes_card).toEquiv.prodCongr finTwoEquiv)

private noncomputable def unpack (v : J) (i : Fin 20) := v (finiteJetOrder i)

private noncomputable def pack (v : Fin 20 → ℝ) : J :=
  ⟨fun i => v (finiteJetOrder.symm i), Memℓp.all _⟩

private lemma unpack_pack (v : Fin 20 → ℝ) : unpack (pack v) = v := by
  funext i
  change v (finiteJetOrder.symm (finiteJetOrder i)) = v i
  rw [Equiv.symm_apply_apply]

private lemma pack_unpack (v : J) : pack (unpack v) = v := by
  apply lp.ext
  funext i
  change v (finiteJetOrder (finiteJetOrder.symm i)) = v i
  rw [Equiv.apply_symm_apply]

private lemma finiteJetNorm (v : J) : ‖v‖ = ∑ i, |unpack v i| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1:ENNReal).toReal)]
  simpa [tsum_fintype, Real.norm_eq_abs, unpack] using
    (finiteJetOrder.sum_comp (fun j => |v j|)).symm

private noncomputable def jetMatrixLinear (A : Mat) : J →ₗ[ℝ] J where
  toFun x := pack (A *ᵥ unpack x)
  map_add' x y := by
    have h : unpack (x+y) = unpack x + unpack y := rfl
    rw [h, Matrix.mulVec_add]; rfl
  map_smul' r x := by
    have h : unpack (r • x) = r • unpack x := rfl
    rw [h, Matrix.mulVec_smul]; rfl

private lemma jetMatrix_bound (A : Mat) (v : J) :
    ‖jetMatrixLinear A v‖ ≤ colSumNorm A * ‖v‖ := by
  rw [finiteJetNorm, finiteJetNorm]
  change ∑ i, |unpack (pack (A *ᵥ unpack v)) i| ≤ _
  rw [unpack_pack]
  exact colSumNorm_mulVec A _

noncomputable def jetMatrix (A : Mat) : J →L[ℝ] J :=
  (jetMatrixLinear A).mkContinuous _ (jetMatrix_bound A)

theorem jetMatrix_norm_le (A : Mat) : ‖jetMatrix A‖ ≤ colSumNorm A :=
  (jetMatrixLinear A).mkContinuous_norm_le (colSumNorm_nonneg _) _

theorem jetMatrix_mul (A B : Mat) : jetMatrix (A*B) = (jetMatrix A).comp (jetMatrix B) := by
  ext1 v
  change pack ((A*B) *ᵥ unpack v) = pack (A *ᵥ unpack (pack (B *ᵥ unpack v)))
  rw [unpack_pack, Matrix.mulVec_mulVec]

theorem jetMatrix_one : jetMatrix 1 = 1 := by
  ext1 v
  change pack ((1:Mat) *ᵥ unpack v) = v
  rw [Matrix.one_mulVec, pack_unpack]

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
