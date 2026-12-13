module

public import Hyperu.Minorant.TrueOperators

@[expose] public section

/-!
# Equivalence between `MatchesJets` and the signed Schur block equations

Proves `matchesJets_iff_trueJetBlocks`: for every `α ≥ 1` and every pair of
signed residuals `v w : FiniteJets × TailJets`, the four infinite-dimensional
nodal jet interpolation equations `MatchesJets (restoreNodes (compA1 hα) (compA2 hα) v w) (minorantZ α hα)`
are equivalent to `(trueJetBlocks hα true).Equations v ∧ (trueJetBlocks hα false).Equations w`.
-/

open Complex (I)
open Finset Filter
open scoped BigOperators lp ENNReal intervalIntegral Matrix Topology

noncomputable section
namespace Hyperu.Minorant

/-! ### 1. Explicit formulas for `J1`, `J2`, and `exp(π η s) * Jᵢ` on `[0, ∞)` -/

lemma J1_eq_sum (p : CoefficientPair) {s : ℝ} (hs : 0 ≤ s) :
    J1 p s = weightedFiniteProfile p.1 s + tailProfile p.1 minorantC1 s +
      fourierSpectral p.2 minorantC2 minorantH s := by
  unfold J1 F1 U1 U2 minorantJWeight
  simp only [SchwartzMap.add_apply, Complex.add_re, mul_add]
  rw [nodeInput_apply, minorantS_radiusPoint hs, Complex.ofReal_re,
    fourierSpectral_eq p.2 minorantC2 minorantH s hs]
  rw [mul_add, weightedFiniteProfile_eq]
  have h1 : Real.exp (Real.pi * (minorantH : ℝ) * s) *
      (finiteProfile p.1 s * Real.exp (-(Real.pi * (minorantHH : ℝ)) * s)) =
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * s) * finiteProfile p.1 s := by
    rw [mul_left_comm, ← Real.exp_add]
    have he : Real.pi * (minorantH : ℝ) * s + -(Real.pi * (minorantHH : ℝ)) * s =
        -(Real.pi * (minorantEta : ℝ)) * s := by
      unfold minorantH minorantHH minorantEta; push_cast; ring
    rw [he, mul_comm]
  have h2 : Real.exp (Real.pi * (minorantH : ℝ) * s) *
      (tailProfile p.1 minorantC1 s * Real.exp (-(Real.pi * (minorantH : ℝ)) * s)) =
      tailProfile p.1 minorantC1 s := by
    rw [mul_left_comm, ← Real.exp_add]
    have : Real.pi * (minorantH : ℝ) * s + -(Real.pi * (minorantH : ℝ)) * s = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  rw [h1, h2]

lemma J2_eq_sum (p : CoefficientPair) {s : ℝ} (hs : 0 ≤ s) :
    J2 p s = weightedFiniteProfile p.2 s + tailProfile p.2 minorantC2 s +
      fourierSpectral p.1 minorantC1 minorantH s := by
  unfold J2 F2 U1 U2 minorantJWeight
  simp only [SchwartzMap.add_apply, Complex.add_re, mul_add]
  rw [nodeInput_apply, minorantS_radiusPoint hs, Complex.ofReal_re,
    fourierSpectral_eq p.1 minorantC1 minorantH s hs]
  rw [mul_add, weightedFiniteProfile_eq]
  have h1 : Real.exp (Real.pi * (minorantH : ℝ) * s) *
      (finiteProfile p.2 s * Real.exp (-(Real.pi * (minorantHH : ℝ)) * s)) =
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * s) * finiteProfile p.2 s := by
    rw [mul_left_comm, ← Real.exp_add]
    have he : Real.pi * (minorantH : ℝ) * s + -(Real.pi * (minorantHH : ℝ)) * s =
        -(Real.pi * (minorantEta : ℝ)) * s := by
      unfold minorantH minorantHH minorantEta; push_cast; ring
    rw [he, mul_comm]
  have h2 : Real.exp (Real.pi * (minorantH : ℝ) * s) *
      (tailProfile p.2 minorantC2 s * Real.exp (-(Real.pi * (minorantH : ℝ)) * s)) =
      tailProfile p.2 minorantC2 s := by
    rw [mul_left_comm, ← Real.exp_add]
    have : Real.pi * (minorantH : ℝ) * s + -(Real.pi * (minorantH : ℝ)) * s = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  rw [h1, h2]

lemma exp_eta_mul_J1_eq (p : CoefficientPair) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (Real.pi * (minorantEta : ℝ) * s) * J1 p s =
      finiteProfile p.1 s +
      Real.exp (Real.pi * (minorantEta : ℝ) * s) * tailProfile p.1 minorantC1 s +
      fourierSpectral p.2 minorantC2 minorantHH s := by
  unfold J1 F1 U1 U2 minorantJWeight
  simp only [SchwartzMap.add_apply, Complex.add_re]
  rw [← mul_assoc, ← Real.exp_add]
  have he : Real.pi * (minorantEta : ℝ) * s + Real.pi * (minorantH : ℝ) * s =
      Real.pi * (minorantHH : ℝ) * s := by
    unfold minorantEta minorantH minorantHH; push_cast; ring
  rw [he, mul_add, nodeInput_apply, minorantS_radiusPoint hs, Complex.ofReal_re,
    fourierSpectral_eq p.2 minorantC2 minorantHH s hs, mul_add]
  have h1 : Real.exp (Real.pi * (minorantHH : ℝ) * s) *
      (finiteProfile p.1 s * Real.exp (-(Real.pi * (minorantHH : ℝ)) * s)) =
      finiteProfile p.1 s := by
    rw [mul_left_comm, ← Real.exp_add]
    have : Real.pi * (minorantHH : ℝ) * s + -(Real.pi * (minorantHH : ℝ)) * s = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  have h2 : Real.exp (Real.pi * (minorantHH : ℝ) * s) *
      (tailProfile p.1 minorantC1 s * Real.exp (-(Real.pi * (minorantH : ℝ)) * s)) =
      Real.exp (Real.pi * (minorantEta : ℝ) * s) * tailProfile p.1 minorantC1 s := by
    rw [mul_left_comm, ← Real.exp_add, mul_comm]
    congr 2
    unfold minorantEta minorantH minorantHH; push_cast; ring
  rw [h1, h2]

lemma exp_eta_mul_J2_eq (p : CoefficientPair) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (Real.pi * (minorantEta : ℝ) * s) * J2 p s =
      finiteProfile p.2 s +
      Real.exp (Real.pi * (minorantEta : ℝ) * s) * tailProfile p.2 minorantC2 s +
      fourierSpectral p.1 minorantC1 minorantHH s := by
  unfold J2 F2 U1 U2 minorantJWeight
  simp only [SchwartzMap.add_apply, Complex.add_re]
  rw [← mul_assoc, ← Real.exp_add]
  have he : Real.pi * (minorantEta : ℝ) * s + Real.pi * (minorantH : ℝ) * s =
      Real.pi * (minorantHH : ℝ) * s := by
    unfold minorantEta minorantH minorantHH; push_cast; ring
  rw [he, mul_add, nodeInput_apply, minorantS_radiusPoint hs, Complex.ofReal_re,
    fourierSpectral_eq p.1 minorantC1 minorantHH s hs, mul_add]
  have h1 : Real.exp (Real.pi * (minorantHH : ℝ) * s) *
      (finiteProfile p.2 s * Real.exp (-(Real.pi * (minorantHH : ℝ)) * s)) =
      finiteProfile p.2 s := by
    rw [mul_left_comm, ← Real.exp_add]
    have : Real.pi * (minorantHH : ℝ) * s + -(Real.pi * (minorantHH : ℝ)) * s = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  have h2 : Real.exp (Real.pi * (minorantHH : ℝ) * s) *
      (tailProfile p.2 minorantC2 s * Real.exp (-(Real.pi * (minorantH : ℝ)) * s)) =
      Real.exp (Real.pi * (minorantEta : ℝ) * s) * tailProfile p.2 minorantC2 s := by
    rw [mul_left_comm, ← Real.exp_add, mul_comm]
    congr 2
    unfold minorantEta minorantH minorantHH; push_cast; ring
  rw [h1, h2]

/-! ### 2. Derivatives of `minorantGz` and weighted jet equivalence -/

lemma minorantGz_hasDerivAt {z : ℝ} (hz : z ≠ 0) (s : ℝ) :
    HasDerivAt (minorantGz z) (-(minorantQN 1) * Real.exp ((1 - s) / z)) s := by
  unfold minorantGz
  have hlin : HasDerivAt (fun r : ℝ => (1 - r) / z) (-1 / z) s := by
    simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).div_const z
  have hexp := hlin.exp
  exact (hexp.const_mul (minorantQN 1 * z)).congr_deriv (by field_simp [hz])

lemma exp_eta_mul_Gz_hasDerivAt {z : ℝ} (hz : z ≠ 0) (s : ℝ) :
    HasDerivAt (fun r => Real.exp (Real.pi * (minorantEta : ℝ) * r) * minorantGz z r)
      (minorantQN 1 * Real.exp (Real.pi * (minorantEta : ℝ) * s + (1 - s) / z) *
        (Real.pi * (minorantEta : ℝ) * z - 1)) s := by
  have he : HasDerivAt (fun r => Real.exp (Real.pi * (minorantEta : ℝ) * r))
      (Real.exp (Real.pi * (minorantEta : ℝ) * s) * (Real.pi * (minorantEta : ℝ))) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul (Real.pi * (minorantEta : ℝ))).exp
  have hg := minorantGz_hasDerivAt hz s
  refine (he.mul hg).congr_deriv ?_
  unfold minorantGz
  rw [Real.exp_add]; ring

/-- Multiplying two differentiable functions by `exp(c * s)` preserves jet equality at `s`. -/
lemma jet_eq_iff_exp_mul_jet_eq {f g : ℝ → ℝ} {s c f' g' : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    (f s = g s ∧ deriv f s = deriv g s) ↔
      (Real.exp (c * s) * f s = Real.exp (c * s) * g s ∧
       deriv (fun r => Real.exp (c * r) * f r) s = deriv (fun r => Real.exp (c * r) * g r) s) := by
  have he : HasDerivAt (fun r => Real.exp (c * r)) (Real.exp (c * s) * c) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp
  have hef : deriv (fun r => Real.exp (c * r) * f r) s =
      Real.exp (c * s) * c * f s + Real.exp (c * s) * f' := (he.mul hf).deriv
  have heg : deriv (fun r => Real.exp (c * r) * g r) s =
      Real.exp (c * s) * c * g s + Real.exp (c * s) * g' := (he.mul hg).deriv
  rw [hf.deriv, hg.deriv, hef, heg]
  have hexp_ne : Real.exp (c * s) ≠ 0 := (Real.exp_pos _).ne'
  constructor
  · rintro ⟨hv, hd⟩; exact ⟨by rw [hv], by rw [hv, hd]⟩
  · rintro ⟨hv, hd⟩
    have hv' : f s = g s := mul_left_cancel₀ hexp_ne hv
    refine ⟨hv', ?_⟩
    rw [hv'] at hd
    have hmul : Real.exp (c * s) * f' = Real.exp (c * s) * g' := by linarith
    exact mul_left_cancel₀ hexp_ne hmul

/-- Invertible linear transformation `(V, V') ↦ (V / Q, (V' - D * V) / Q)` preserves equality. -/
lemma jet_pair_eq_iff_div {Q : ℝ} (hQ : Q ≠ 0) (D v₁ d₁ v₂ d₂ : ℝ) :
    (v₁ = v₂ ∧ d₁ = d₂) ↔ (v₁ / Q = v₂ / Q ∧ (d₁ - D * v₁) / Q = (d₂ - D * v₂) / Q) := by
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨hv, hd⟩
    have hv' : v₁ = v₂ := by
      have := congrArg (· * Q) hv
      simpa [div_mul_cancel₀ _ hQ] using this
    subst hv'
    have hd' : d₁ - D * v₁ = d₂ - D * v₁ := by
      have := congrArg (· * Q) hd
      simpa [div_mul_cancel₀ _ hQ] using this
    exact ⟨rfl, by linarith⟩

/-! ### 3. Identifying `fourierSpectral` jets with `realR`, `realR0`, `realB`, `realC_opp`, `realD` -/

private lemma realApplyColumn_eq (D Q : ℝ) (n : ℕ) (k v : ℝ) (col : Fin 16 → ℂ) :
    let val := ∑ j : Fin 16,
      (col j * waveLambda k (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta k v (minorantAtom (j.val : ℤ)) * n)).re
    let der := ∑ j : Fin 16,
      (col j * waveLambda k (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta k v (minorantAtom (j.val : ℤ))) *
        Complex.exp (I * Real.pi * waveZeta k v (minorantAtom (j.val : ℤ)) * n)).re
    (realApplyColumn D Q n k v col).1 = -(val / Q) ∧
    (realApplyColumn D Q n k v col).2 = -((der - D * val) / Q) := by
  intro val der
  unfold realApplyColumn; dsimp only
  constructor
  · rw [div_eq_mul_inv, ← neg_mul]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ => congrArg Complex.re (by ring)
  · rw [div_eq_mul_inv, ← neg_mul]
    congr 1
    have hsum : ∑ j : Fin 16,
        (((D : ℂ) - I * Real.pi * waveZeta k v (minorantAtom (j.val : ℤ))) *
          (waveLambda k (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta k v (minorantAtom (j.val : ℤ)) * n) * col j)).re =
        D * val - der := by
      simp only [val, der, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hre : D * (col j * waveLambda k (minorantAtom (j.val : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta k v (minorantAtom (j.val : ℤ)) * n)).re =
          ((D : ℂ) * (col j * waveLambda k (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta k v (minorantAtom (j.val : ℤ)) * n))).re := by
        simp [Complex.mul_re]
      rw [hre, ← Complex.sub_re]; congr 1; ring
    rw [hsum]; ring

private lemma sum_range16_re_eq_fin (f : ℕ → ℂ) :
    (∑ j ∈ Finset.range 16, f j).re = ∑ j : Fin 16, (f j.val).re := by
  rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range (fun j => (f j).re) 16]

private lemma sum_minorantNodes_eq_fin20 (u : FiniteJets) (g : Fin 22 → ℝ) :
    ∑ n : minorantNodes,
      (u (n, false) * g ⟨2 * (minorantNodes.orderIsoOfFin minorantNodes_card).symm n + 2, by omega⟩ +
       u (n, true) * g ⟨2 * (minorantNodes.orderIsoOfFin minorantNodes_card).symm n + 3, by omega⟩) =
    ∑ k : Fin 20, finiteJetsToVec u k * g ⟨k.val + 2, by omega⟩ := by
  have heq : ∑ k : Fin 20, finiteJetsToVec u k * g ⟨k.val + 2, by omega⟩ =
      ∑ p : Fin 10 × Fin 2, finiteJetsToVec u (finProdFinEquiv p) * g ⟨(finProdFinEquiv p).val + 2, by omega⟩ :=
    (Equiv.sum_comp (finProdFinEquiv (m := 10) (n := 2)) (fun k : Fin 20 => finiteJetsToVec u k * g ⟨k.val + 2, by omega⟩)).symm
  rw [heq, Fintype.sum_prod_type]
  have h10 : ∑ a : Fin 10, ∑ b : Fin 2,
      finiteJetsToVec u (finProdFinEquiv (a, b)) * g ⟨(finProdFinEquiv (a, b)).val + 2, by omega⟩ =
      ∑ n : minorantNodes,
        (u (n, false) * g ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val + 2, by omega⟩ +
         u (n, true) * g ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val + 3, by omega⟩) := by
    rw [← (minorantNodes.orderIsoOfFin minorantNodes_card).toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_two]
    simp only [RelIso.coe_fn_toEquiv, OrderIso.symm_apply_apply]
    have h0 : (finProdFinEquiv (a, (0 : Fin 2))).val = 2 * a.val := by
      simp [finProdFinEquiv]
    have h1 : (finProdFinEquiv (a, (1 : Fin 2))).val = 2 * a.val + 1 := by
      simp [finProdFinEquiv]; omega
    have hf0 : finiteJetsToVec u (finProdFinEquiv (a, (0 : Fin 2))) =
        u ((minorantNodes.orderIsoOfFin minorantNodes_card) a, false) := by
      simp [finiteJetsToVec, finiteJetOrder, finTwoEquiv]
    have hf1 : finiteJetsToVec u (finProdFinEquiv (a, (1 : Fin 2))) =
        u ((minorantNodes.orderIsoOfFin minorantNodes_card) a, true) := by
      simp [finiteJetsToVec, finiteJetOrder, finTwoEquiv]
    rw [hf0, hf1]
    congr 1
    · congr 2; ext; dsimp; omega
    · congr 2; ext; dsimp; omega
  exact h10.symm

private lemma realLCol_finite_eq (n : minorantNodes) (j : Fin 16) :
    let idx := ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val
    realLCol ⟨2 * idx + 2, by omega⟩ j = columnCsc (j.val : ℤ) n.val ∧
    realLCol ⟨2 * idx + 3, by omega⟩ j = columnCot (j.val : ℤ) n.val := by
  intro idx
  have hn : fNodeAt ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n) = n.val := by
    have h := minorantNodes_orderIso_val ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n)
    simpa using h.symm
  have hln : lNodes.getD (idx + 1) 0 = n.val := by
    have h1 : lNodes = 0 :: fNodes := rfl
    rw [h1, List.getD_cons_succ]
    have hlt : idx < fNodes.length := by
      have : idx < 10 := ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).isLt
      have hlen : fNodes.length = 10 := by decide
      omega
    rw [List.getD_eq_getElem _ _ hlt, ← List.getD_eq_getElem _ 1 hlt]
    exact hn
  constructor
  · dsimp only [realLCol]
    rw [if_pos (by omega)]
    have hpos : (2 * idx + 2) / 2 = idx + 1 := by omega
    rw [hpos, hln]
  · dsimp only [realLCol]
    rw [if_neg (by omega)]
    have hpos : (2 * idx + 3) / 2 = idx + 1 := by omega
    rw [hpos, hln]

private lemma realLCol_zero_eq (j : Fin 16) :
    realLCol ⟨0, by decide⟩ j = columnCsc (j.val : ℤ) 0 := by
  unfold realLCol; simp [lNodes]

private lemma realR0_mulVec_gamma_eq (C : ℝ) (i : Fin 20) :
    let n := fNodeAt ⟨i.val / 2, by omega⟩
    let p0 := realApplyColumn (minorantDN n) (minorantQN n) n minorantHH minorantHH (realLCol ⟨0, by decide⟩)
    let pv := realApplyColumn (minorantDN n) (minorantQN n) n minorantH minorantHH realVCol
    (realR0 *ᵥ (fun j : Fin 3 => if j.val = 0 then (minorantC0 : ℝ) else if j.val = 2 then C else 0)) i =
      (minorantC0 : ℝ) * (if i.val % 2 = 0 then p0.1 else p0.2) +
      C * (if i.val % 2 = 0 then pv.1 else pv.2) := by
  intro n p0 pv
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
    show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide,
    mul_zero, add_zero]
  unfold realR0
  simp only [Fin.val_zero, Fin.val_two]
  dsimp only [p0, pv, n]
  unfold realVCol
  ring

private lemma realGamma1_mulVec (e : SignCertificate.Parameters) :
    realGamma1 *ᵥ e.coord = fun j : Fin 3 =>
      if j.val = 0 then (minorantC0 : ℝ) else if j.val = 2 then (minorantC1 : ℝ) else 0 := by
  funext j
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · simp [realGamma1, SignCertificate.Parameters.coord]
  · intro k _ hk
    have : k.val ≠ 1 := fun h => hk (Fin.ext h)
    simp [realGamma1, this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma realGamma2_mulVec (e : SignCertificate.Parameters) :
    realGamma2 *ᵥ e.coord = fun j : Fin 3 =>
      if j.val = 0 then (minorantC0 : ℝ) else if j.val = 2 then (minorantC2 : ℝ) else 0 := by
  funext j
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · simp [realGamma2, SignCertificate.Parameters.coord]
  · intro k _ hk
    have : k.val ≠ 1 := fun h => hk (Fin.ext h)
    simp [realGamma2, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- At a finite node `n`, the normalized jet of `fourierSpectral (jetsToNodes u w) C minorantHH`
equals the negated finite-node operator action `-(jetMatrix realR u + R₀ γ + realB w)`. -/
lemma fourierSpectral_finite_node_jet (u : FiniteJets) (w : TailJets) (C : ℝ) (n : minorantNodes) :
    let Q := minorantQN n.val
    let D := minorantDN n.val
    let val := fourierSpectral (jetsToNodes u w) C minorantHH n.val
    let der := fourierSpectralDeriv (jetsToNodes u w) C minorantHH 1 n.val
    let gvec : Fin 3 → ℝ := fun j => if j.val = 0 then (minorantC0 : ℝ) else if j.val = 2 then C else 0
    val / Q = -(jetMatrix realR u (n, false) + finiteJetsOfVec (realR0 *ᵥ gvec) (n, false) + realB w (n, false)) ∧
    (der - D * val) / Q = -(jetMatrix realR u (n, true) + finiteJetsOfVec (realR0 *ᵥ gvec) (n, true) + realB w (n, true)) := by
  intro Q D val der gvec
  -- Split val and der into the 4 pieces of fourierSpectral
  let idx := ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val
  let i0 : Fin 20 := finiteJetOrder.symm (n, false)
  let i1 : Fin 20 := finiteJetOrder.symm (n, true)
  have hi0 : finiteJetOrder i0 = (n, false) := finiteJetOrder.apply_symm_apply _
  have hi1 : finiteJetOrder i1 = (n, true) := finiteJetOrder.apply_symm_apply _
  have hi0_node : fNodeAt ⟨i0.val / 2, by omega⟩ = n.val := by
    have h := (finiteJetOrder_eq i0).1; rw [hi0] at h; exact h.symm
  have hi1_node : fNodeAt ⟨i1.val / 2, by omega⟩ = n.val := by
    have h := (finiteJetOrder_eq i1).1; rw [hi1] at h; exact h.symm
  have hi0_mod : i0.val % 2 = 0 := by
    have h := (finiteJetOrder_eq i0).2; rw [hi0] at h; dsimp at h
    have : i0.val % 2 = 0 ∨ i0.val % 2 = 1 := by omega
    rcases this with hm | hm
    · exact hm
    · simp [hm] at h
  have hi1_mod : i1.val % 2 = 1 := by
    have h := (finiteJetOrder_eq i1).2; rw [hi1] at h; dsimp at h
    have : i1.val % 2 = 0 ∨ i1.val % 2 = 1 := by omega
    rcases this with hm | hm
    · simp [hm] at h
    · exact hm
  -- Helper for a single 16-atom column (on Fin 16)
  have hcol (κ : ℝ) (col : Fin 16 → ℂ) (c : ℝ) :
      let v0 := ∑ j : Fin 16, ((c : ℂ) * col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta κ minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re
      let d0 := ∑ j : Fin 16, ((c : ℂ) * col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta κ minorantHH (minorantAtom (j.val : ℤ))) *
        Complex.exp (I * Real.pi * waveZeta κ minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re
      v0 / Q = -(c * (realApplyColumn D Q n.val κ minorantHH col).1) ∧
      (d0 - D * v0) / Q = -(c * (realApplyColumn D Q n.val κ minorantHH col).2) := by
    intro v0 d0
    have hre_mul (z : ℂ) : ((c : ℂ) * z).re = c * z.re := by simp [Complex.mul_re]
    have hv : v0 = c * ∑ j : Fin 16, (col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta κ minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re := by
      simp only [v0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hre_mul]; congr 1; ring
    have hd : d0 = c * ∑ j : Fin 16, (col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta κ minorantHH (minorantAtom (j.val : ℤ))) *
        Complex.exp (I * Real.pi * waveZeta κ minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re := by
      simp only [d0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hre_mul]; congr 1; ring
    obtain ⟨h1, h2⟩ := realApplyColumn_eq D Q n.val κ minorantHH col
    rw [hv, hd, h1, h2]
    constructor <;> ring
  -- Rewrite the 4 pieces of val and der
  have hval_c0 : (∑ j ∈ Finset.range 16,
      ((minorantC0 : ℂ) * columnCsc (j : ℤ) 0) * waveLambda minorantHH (minorantAtom (j : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j : ℤ)) * n.val)).re =
      ∑ j : Fin 16, ((minorantC0 : ℂ) * realLCol ⟨0, by decide⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re := by
    rw [sum_range16_re_eq_fin]
    refine Finset.sum_congr rfl fun j _ => by rw [realLCol_zero_eq]
  have hder_c0 : (∑ j ∈ Finset.range 16,
      ((minorantC0 : ℂ) * columnCsc (j : ℤ) 0) * waveLambda minorantHH (minorantAtom (j : ℤ)) *
        (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j : ℤ))) ^ 1 *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j : ℤ)) * n.val)).re =
      ∑ j : Fin 16, ((minorantC0 : ℂ) * realLCol ⟨0, by decide⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ))) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re := by
    rw [sum_range16_re_eq_fin]
    refine Finset.sum_congr rfl fun j _ => by simp only [pow_one, realLCol_zero_eq]
  have hval_C : (∑ j ∈ Finset.range 16,
      ((C : ℂ) * foldWeight (j : ℤ) * minorantPCoeff (j : ℤ)) * waveLambda minorantH (minorantAtom (j : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantHH (minorantAtom (j : ℤ)) * n.val)).re =
      ∑ j : Fin 16, ((C : ℂ) * realVCol j * waveLambda minorantH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re := by
    rw [sum_range16_re_eq_fin]
    refine Finset.sum_congr rfl fun j _ => by unfold realVCol; congr 1; ring
  have hder_C : (∑ j ∈ Finset.range 16,
      ((C : ℂ) * foldWeight (j : ℤ) * minorantPCoeff (j : ℤ)) * waveLambda minorantH (minorantAtom (j : ℤ)) *
        (I * Real.pi * waveZeta minorantH minorantHH (minorantAtom (j : ℤ))) ^ 1 *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantHH (minorantAtom (j : ℤ)) * n.val)).re =
      ∑ j : Fin 16, ((C : ℂ) * realVCol j * waveLambda minorantH (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta minorantH minorantHH (minorantAtom (j.val : ℤ))) *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re := by
    rw [sum_range16_re_eq_fin]
    refine Finset.sum_congr rfl fun j _ => by unfold realVCol; simp only [pow_one]; congr 1; ring
  have hval_fin : ∑ m : minorantNodes,
      (∑ j ∈ Finset.range 16,
        (((jetsToNodes u w).c m : ℂ) * columnCsc (j : ℤ) m + ((jetsToNodes u w).d m : ℂ) * columnCot (j : ℤ) m) *
          waveLambda minorantHH (minorantAtom (j : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j : ℤ)) * n.val)).re =
      ∑ k : Fin 20,
        ∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
          waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re := by
    have hsplit (m : minorantNodes) :
        (∑ j ∈ Finset.range 16,
          (((jetsToNodes u w).c m : ℂ) * columnCsc (j : ℤ) m + ((jetsToNodes u w).d m : ℂ) * columnCot (j : ℤ) m) *
            waveLambda minorantHH (minorantAtom (j : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j : ℤ)) * n.val)).re =
        u (m, false) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm m).val + 2, by omega⟩ j *
            waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re) +
        u (m, true) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm m).val + 3, by omega⟩ j *
            waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re) := by
      rw [sum_range16_re_eq_fin, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨hc, hd⟩ := realLCol_finite_eq m j
      rw [hc, hd]
      have h1 : ∀ (r : ℝ) (z : ℂ), r * z.re = ((r : ℂ) * z).re := fun r z => by simp [Complex.mul_re]
      rw [h1, h1, ← Complex.add_re]
      congr 1; simp only [jetsToNodes]; ring
    simp_rw [hsplit]
    rw [sum_minorantNodes_eq_fin20 u (fun idx => ∑ j : Fin 16, (realLCol idx j *
      waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
      Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [Complex.mul_re]; ring
  have hder_fin : ∑ m : minorantNodes,
      (∑ j ∈ Finset.range 16,
        (((jetsToNodes u w).c m : ℂ) * columnCsc (j : ℤ) m + ((jetsToNodes u w).d m : ℂ) * columnCot (j : ℤ) m) *
          waveLambda minorantHH (minorantAtom (j : ℤ)) *
          (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j : ℤ))) ^ 1 *
          Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j : ℤ)) * n.val)).re =
      ∑ k : Fin 20,
        ∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
          waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
          (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ))) *
          Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re := by
    have hsplit (m : minorantNodes) :
        (∑ j ∈ Finset.range 16,
          (((jetsToNodes u w).c m : ℂ) * columnCsc (j : ℤ) m + ((jetsToNodes u w).d m : ℂ) * columnCot (j : ℤ) m) *
            waveLambda minorantHH (minorantAtom (j : ℤ)) *
            (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j : ℤ))) ^ 1 *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j : ℤ)) * n.val)).re =
        u (m, false) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm m).val + 2, by omega⟩ j *
            waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
            (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ))) *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re) +
        u (m, true) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm m).val + 3, by omega⟩ j *
            waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
            (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ))) *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re) := by
      rw [sum_range16_re_eq_fin, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨hc, hd⟩ := realLCol_finite_eq m j
      rw [hc, hd]
      have h1 : ∀ (r : ℝ) (z : ℂ), r * z.re = ((r : ℂ) * z).re := fun r z => by simp [Complex.mul_re]
      rw [h1, h1, ← Complex.add_re]
      congr 1; simp only [jetsToNodes, pow_one]; ring
    simp_rw [hsplit]
    rw [sum_minorantNodes_eq_fin20 u (fun idx => ∑ j : Fin 16, (realLCol idx j *
      waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
      (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ))) *
      Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [Complex.mul_re]; ring
  -- Evaluate the RHS pieces at (n, false) and (n, true)
  have hslot_eq :
      (∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes u w) j t * waveLambda minorantH t *
          Complex.exp (I * Real.pi * waveZeta minorantH minorantHH t * n.val)).re) / Q =
        -(realB w (n, false)) ∧
      ((∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes u w) j t * waveLambda minorantH t *
          (I * Real.pi * waveZeta minorantH minorantHH t) ^ 1 *
          Complex.exp (I * Real.pi * waveZeta minorantH minorantHH t * n.val)).re) -
        D * (∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes u w) j t * waveLambda minorantH t *
          Complex.exp (I * Real.pi * waveZeta minorantH minorantHH t * n.val)).re)) / Q =
        -(realB w (n, true)) := by
    have hsd (j : ℤ) (t : ℝ) : slotDensity (jetsToNodes u w) j t = slotDensity (jetsToNodes 0 w) j t := rfl
    simp_rw [hsd, pow_one, realB_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, slotJetPair, Q, D]
    exact ⟨rfl, rfl⟩
  have hR_eval_0 : jetMatrix realR u (n, false) =
      ∑ k : Fin 20, (realApplyColumn D Q n.val minorantHH minorantHH (realLCol ⟨k.val + 2, by omega⟩)).1 *
        finiteJetsToVec u k := by
    change (finiteJetsOfVec (realR *ᵥ finiteJetsToVec u)) (n, false) = _
    simp only [finiteJetsOfVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold realR
    change (if i0.val % 2 = 0 then _ else _) * _ = _
    rw [if_pos hi0_mod, hi0_node]
  have hR_eval_1 : jetMatrix realR u (n, true) =
      ∑ k : Fin 20, (realApplyColumn D Q n.val minorantHH minorantHH (realLCol ⟨k.val + 2, by omega⟩)).2 *
        finiteJetsToVec u k := by
    change (finiteJetsOfVec (realR *ᵥ finiteJetsToVec u)) (n, true) = _
    simp only [finiteJetsOfVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold realR
    change (if i1.val % 2 = 0 then _ else _) * _ = _
    rw [if_neg (by omega : ¬ i1.val % 2 = 0), hi1_node]
  have hR0_eval_0 : finiteJetsOfVec (realR0 *ᵥ gvec) (n, false) =
      (minorantC0 : ℝ) * (realApplyColumn D Q n.val minorantHH minorantHH (realLCol ⟨0, by decide⟩)).1 +
      C * (realApplyColumn D Q n.val minorantH minorantHH realVCol).1 := by
    change (realR0 *ᵥ gvec) i0 = _
    rw [realR0_mulVec_gamma_eq C i0, if_pos hi0_mod, if_pos hi0_mod, hi0_node]
  have hR0_eval_1 : finiteJetsOfVec (realR0 *ᵥ gvec) (n, true) =
      (minorantC0 : ℝ) * (realApplyColumn D Q n.val minorantHH minorantHH (realLCol ⟨0, by decide⟩)).2 +
      C * (realApplyColumn D Q n.val minorantH minorantHH realVCol).2 := by
    change (realR0 *ᵥ gvec) i1 = _
    rw [realR0_mulVec_gamma_eq C i1, if_neg (by omega : ¬ i1.val % 2 = 0),
      if_neg (by omega : ¬ i1.val % 2 = 0), hi1_node]
  -- Assemble the 4 pieces
  have hc0_pair := hcol minorantHH (realLCol ⟨0, by decide⟩) (minorantC0 : ℝ)
  have hC_pair := hcol minorantH realVCol C
  have hfin_pair : ∀ k : Fin 20,
      (∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re) / Q =
        -(finiteJetsToVec u k * (realApplyColumn D Q n.val minorantHH minorantHH (realLCol ⟨k.val + 2, by omega⟩)).1) ∧
      ((∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ))) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re) -
        D * (∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
          waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re)) / Q =
        -(finiteJetsToVec u k * (realApplyColumn D Q n.val minorantHH minorantHH (realLCol ⟨k.val + 2, by omega⟩)).2) :=
    fun k => hcol minorantHH (realLCol ⟨k.val + 2, by omega⟩) (finiteJetsToVec u k)
  simp only [Complex.ofReal_natCast] at hslot_eq
  simp only [Complex.ofReal_ratCast] at hc0_pair
  constructor
  · dsimp only [val]; unfold fourierSpectral
    simp only [Complex.ofReal_natCast]
    rw [hval_c0, hval_fin, hval_C, add_div, add_div, add_div,
      hc0_pair.1, hC_pair.1, hslot_eq.1, Finset.sum_div, hR_eval_0, hR0_eval_0]
    have hsum : ∑ k : Fin 20, (∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re) / Q =
        -∑ k : Fin 20, (realApplyColumn D Q n.val minorantHH minorantHH (realLCol ⟨k.val + 2, by omega⟩)).1 *
          finiteJetsToVec u k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [(hfin_pair k).1]; ring
    rw [hsum]; ring
  · dsimp only [val, der]; unfold fourierSpectral fourierSpectralDeriv
    simp only [Complex.ofReal_natCast]
    rw [hval_c0, hval_fin, hval_C, hder_c0, hder_fin, hder_C]
    have hlin (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ) :
        ((b1 + b2 + b3 + b4) - D * (a1 + a2 + a3 + a4)) / Q =
          (b1 - D * a1) / Q + (b2 - D * a2) / Q + (b3 - D * a3) / Q + (b4 - D * a4) / Q := by ring
    rw [hlin, hc0_pair.2, hC_pair.2, hslot_eq.2, hR_eval_1, hR0_eval_1]
    have hsum : ((∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
          waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
          (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ))) *
          Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re) -
        D * (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
          waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta minorantHH minorantHH (minorantAtom (j.val : ℤ)) * n.val)).re)) / Q =
        -∑ k : Fin 20, (realApplyColumn D Q n.val minorantHH minorantHH (realLCol ⟨k.val + 2, by omega⟩)).2 *
          finiteJetsToVec u k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [(hfin_pair k).2]; ring
    rw [hsum]; ring

/-- At a tail node `m`, the normalized jet of `fourierSpectral (jetsToNodes u w) C minorantH`
equals `realC_opp u + realC_opp_c0 + C • realC_v + realD w`. -/
lemma fourierSpectral_tail_node_jet (u : FiniteJets) (w : TailJets) (C : ℝ) (m : minorantTail) :
    let r := m.val % 36
    let Q := minorantQN r
    let D := minorantDN r
    let val := fourierSpectral (jetsToNodes u w) C minorantH m.val
    let der := fourierSpectralDeriv (jetsToNodes u w) C minorantH 1 m.val
    val / Q = (realC_opp u + realC_opp_c0 + C • realC_v + realD w) (m, false) ∧
    (der - D * val) / Q = (realC_opp u + realC_opp_c0 + C • realC_v + realD w) (m, true) := by
  intro r Q D val der
  have hcol (κ : ℝ) (col : Fin 16 → ℂ) (c : ℝ) :
      let v0 := ∑ j : Fin 16, ((c : ℂ) * col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta κ minorantH (minorantAtom (j.val : ℤ)) * m.val)).re
      let d0 := ∑ j : Fin 16, ((c : ℂ) * col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta κ minorantH (minorantAtom (j.val : ℤ))) *
        Complex.exp (I * Real.pi * waveZeta κ minorantH (minorantAtom (j.val : ℤ)) * m.val)).re
      v0 / Q = c * colTailJetFun κ col (m, false) ∧
      (d0 - D * v0) / Q = c * colTailJetFun κ col (m, true) := by
    intro v0 d0
    have hre_mul (z : ℂ) : ((c : ℂ) * z).re = c * z.re := by simp [Complex.mul_re]
    have hv : v0 = c * ∑ j : Fin 16, (col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta κ minorantH (minorantAtom (j.val : ℤ)) * m.val)).re := by
      simp only [v0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hre_mul]; congr 1; ring
    have hd : d0 = c * ∑ j : Fin 16, (col j * waveLambda κ (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta κ minorantH (minorantAtom (j.val : ℤ))) *
        Complex.exp (I * Real.pi * waveZeta κ minorantH (minorantAtom (j.val : ℤ)) * m.val)).re := by
      simp only [d0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hre_mul]; congr 1; ring
    rw [hv, hd]
    unfold colTailJetFun
    simp only [Bool.false_eq_true, ↓reduceIte, r, Q, D]
    constructor <;> ring
  have hval_c0 : (∑ j ∈ Finset.range 16,
      ((minorantC0 : ℂ) * columnCsc (j : ℤ) 0) * waveLambda minorantHH (minorantAtom (j : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j : ℤ)) * m.val)).re =
      ∑ j : Fin 16, ((minorantC0 : ℂ) * realLCol ⟨0, by decide⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * m.val)).re := by
    rw [sum_range16_re_eq_fin]
    refine Finset.sum_congr rfl fun j _ => by rw [realLCol_zero_eq]
  have hder_c0 : (∑ j ∈ Finset.range 16,
      ((minorantC0 : ℂ) * columnCsc (j : ℤ) 0) * waveLambda minorantHH (minorantAtom (j : ℤ)) *
        (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j : ℤ))) ^ 1 *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j : ℤ)) * m.val)).re =
      ∑ j : Fin 16, ((minorantC0 : ℂ) * realLCol ⟨0, by decide⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * m.val)).re := by
    rw [sum_range16_re_eq_fin]
    refine Finset.sum_congr rfl fun j _ => by simp only [pow_one, realLCol_zero_eq]
  have hval_C : (∑ j ∈ Finset.range 16,
      ((C : ℂ) * foldWeight (j : ℤ) * minorantPCoeff (j : ℤ)) * waveLambda minorantH (minorantAtom (j : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j : ℤ)) * m.val)).re =
      ∑ j : Fin 16, ((C : ℂ) * realVCol j * waveLambda minorantH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ)) * m.val)).re := by
    rw [sum_range16_re_eq_fin]
    refine Finset.sum_congr rfl fun j _ => by unfold realVCol; congr 1; ring
  have hder_C : (∑ j ∈ Finset.range 16,
      ((C : ℂ) * foldWeight (j : ℤ) * minorantPCoeff (j : ℤ)) * waveLambda minorantH (minorantAtom (j : ℤ)) *
        (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j : ℤ))) ^ 1 *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j : ℤ)) * m.val)).re =
      ∑ j : Fin 16, ((C : ℂ) * realVCol j * waveLambda minorantH (minorantAtom (j.val : ℤ)) *
        (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ))) *
        Complex.exp (I * Real.pi * waveZeta minorantH minorantH (minorantAtom (j.val : ℤ)) * m.val)).re := by
    rw [sum_range16_re_eq_fin]
    refine Finset.sum_congr rfl fun j _ => by unfold realVCol; simp only [pow_one]; congr 1; ring
  have hval_fin : ∑ n : minorantNodes,
      (∑ j ∈ Finset.range 16,
        (((jetsToNodes u w).c n : ℂ) * columnCsc (j : ℤ) n + ((jetsToNodes u w).d n : ℂ) * columnCot (j : ℤ) n) *
          waveLambda minorantHH (minorantAtom (j : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j : ℤ)) * m.val)).re =
      ∑ k : Fin 20,
        ∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
          waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * m.val)).re := by
    have hsplit (n : minorantNodes) :
        (∑ j ∈ Finset.range 16,
          (((jetsToNodes u w).c n : ℂ) * columnCsc (j : ℤ) n + ((jetsToNodes u w).d n : ℂ) * columnCot (j : ℤ) n) *
            waveLambda minorantHH (minorantAtom (j : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j : ℤ)) * m.val)).re =
        u (n, false) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val + 2, by omega⟩ j *
            waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * m.val)).re) +
        u (n, true) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val + 3, by omega⟩ j *
            waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * m.val)).re) := by
      rw [sum_range16_re_eq_fin, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨hc, hd⟩ := realLCol_finite_eq n j
      rw [hc, hd]
      have h1 : ∀ (r : ℝ) (z : ℂ), r * z.re = ((r : ℂ) * z).re := fun r z => by simp [Complex.mul_re]
      rw [h1, h1, ← Complex.add_re]
      congr 1; simp only [jetsToNodes]; ring
    simp_rw [hsplit]
    rw [sum_minorantNodes_eq_fin20 u (fun idx => ∑ j : Fin 16, (realLCol idx j *
      waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
      Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * m.val)).re)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [Complex.mul_re]; ring
  have hder_fin : ∑ n : minorantNodes,
      (∑ j ∈ Finset.range 16,
        (((jetsToNodes u w).c n : ℂ) * columnCsc (j : ℤ) n + ((jetsToNodes u w).d n : ℂ) * columnCot (j : ℤ) n) *
          waveLambda minorantHH (minorantAtom (j : ℤ)) *
          (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j : ℤ))) ^ 1 *
          Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j : ℤ)) * m.val)).re =
      ∑ k : Fin 20,
        ∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
          waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
          (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) *
          Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * m.val)).re := by
    have hsplit (n : minorantNodes) :
        (∑ j ∈ Finset.range 16,
          (((jetsToNodes u w).c n : ℂ) * columnCsc (j : ℤ) n + ((jetsToNodes u w).d n : ℂ) * columnCot (j : ℤ) n) *
            waveLambda minorantHH (minorantAtom (j : ℤ)) *
            (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j : ℤ))) ^ 1 *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j : ℤ)) * m.val)).re =
        u (n, false) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val + 2, by omega⟩ j *
            waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
            (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * m.val)).re) +
        u (n, true) * (∑ j : Fin 16, (realLCol ⟨2 * ((minorantNodes.orderIsoOfFin minorantNodes_card).symm n).val + 3, by omega⟩ j *
            waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
            (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) *
            Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * m.val)).re) := by
      rw [sum_range16_re_eq_fin, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨hc, hd⟩ := realLCol_finite_eq n j
      rw [hc, hd]
      have h1 : ∀ (r : ℝ) (z : ℂ), r * z.re = ((r : ℂ) * z).re := fun r z => by simp [Complex.mul_re]
      rw [h1, h1, ← Complex.add_re]
      congr 1; simp only [jetsToNodes, pow_one]; ring
    simp_rw [hsplit]
    rw [sum_minorantNodes_eq_fin20 u (fun idx => ∑ j : Fin 16, (realLCol idx j *
      waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
      (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) *
      Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * m.val)).re)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [Complex.mul_re]; ring
  have hslot_eq :
      (∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes u w) j t * waveLambda minorantH t *
          Complex.exp (I * Real.pi * waveZeta minorantH minorantH t * m.val)).re) / Q = realD w (m, false) ∧
      ((∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes u w) j t * waveLambda minorantH t *
          (I * Real.pi * waveZeta minorantH minorantH t) ^ 1 *
          Complex.exp (I * Real.pi * waveZeta minorantH minorantH t * m.val)).re) -
        D * (∑ j ∈ Finset.Icc (1 : ℤ) 15, (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity (jetsToNodes u w) j t * waveLambda minorantH t *
          Complex.exp (I * Real.pi * waveZeta minorantH minorantH t * m.val)).re)) / Q = realD w (m, true) := by
    have hsd (j : ℤ) (t : ℝ) : slotDensity (jetsToNodes u w) j t = slotDensity (jetsToNodes 0 w) j t := rfl
    simp_rw [hsd, pow_one, realD_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, slotJetPair, r, Q, D]
    exact ⟨rfl, rfl⟩
  have hc0_pair := hcol minorantHH (realLCol ⟨0, by decide⟩) (minorantC0 : ℝ)
  have hC_pair := hcol minorantH realVCol C
  have hfin_pair (k : Fin 20) := hcol minorantHH (realLCol ⟨k.val + 2, by omega⟩) (finiteJetsToVec u k)
  simp only [Complex.ofReal_natCast] at hslot_eq
  simp only [Complex.ofReal_ratCast] at hc0_pair
  constructor
  · dsimp only [val]; unfold fourierSpectral
    simp only [Complex.ofReal_natCast]
    rw [hval_c0, hval_fin, hval_C, add_div, add_div, add_div,
      hc0_pair.1, hC_pair.1, hslot_eq.1, Finset.sum_div]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      realC_opp_apply, realC_opp_c0_apply, realC_v_apply]
    have hsum : ∑ k : Fin 20, (∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
        waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
        Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * m.val)).re) / Q =
        ∑ k : Fin 20, finiteJetsToVec u k * colTailJetFun minorantHH (realLCol ⟨k.val + 2, by omega⟩) (m, false) :=
      Finset.sum_congr rfl fun k _ => (hfin_pair k).1
    rw [hsum]; ring
  · dsimp only [val, der]; unfold fourierSpectral fourierSpectralDeriv
    simp only [Complex.ofReal_natCast]
    rw [hval_c0, hval_fin, hval_C, hder_c0, hder_fin, hder_C]
    have hlin (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ) :
        ((b1 + b2 + b3 + b4) - D * (a1 + a2 + a3 + a4)) / Q =
          (b1 - D * a1) / Q + (b2 - D * a2) / Q + (b3 - D * a3) / Q + (b4 - D * a4) / Q := by ring
    rw [hlin, hc0_pair.2, hC_pair.2, hslot_eq.2]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      realC_opp_apply, realC_opp_c0_apply, realC_v_apply]
    have hsum : ((∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
          waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
          (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ))) *
          Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * m.val)).re) -
        D * (∑ k : Fin 20, ∑ j : Fin 16, ((finiteJetsToVec u k : ℂ) * realLCol ⟨k.val + 2, by omega⟩ j *
          waveLambda minorantHH (minorantAtom (j.val : ℤ)) *
          Complex.exp (I * Real.pi * waveZeta minorantHH minorantH (minorantAtom (j.val : ℤ)) * m.val)).re)) / Q =
        ∑ k : Fin 20, finiteJetsToVec u k * colTailJetFun minorantHH (realLCol ⟨k.val + 2, by omega⟩) (m, true) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => (hfin_pair k).2
    rw [hsum]; ring

/-! ### 4. Target vector identification at finite nodes -/

private lemma target_finite_eq {α : ℝ} (hα : 1 ≤ α) (n : minorantNodes) :
    let z := minorantZ α hα
    let e := SignCertificate.gaussianParameters hα
    let Q := minorantQN n.val
    let D := minorantDN n.val
    let val := Real.exp (Real.pi * (minorantEta : ℝ) * n.val) * minorantGz z n.val
    let der := minorantQN 1 * Real.exp (Real.pi * (minorantEta : ℝ) * n.val + (1 - (n.val : ℝ)) / z) *
      (Real.pi * (minorantEta : ℝ) * z - 1)
    val / Q = (finiteJetsOfVec (realYf *ᵥ e.coord) + real_r hα) (n, false) ∧
    (der - D * val) / Q = (finiteJetsOfVec (realYf *ᵥ e.coord) + real_r hα) (n, true) := by
  intro z e Q D val der
  have hval : val / Q = (minorantQN 1 / Q) *
      Real.exp (Real.pi * (minorantEta : ℝ) * n.val + (1 - (n.val : ℝ)) / z) * z := by
    dsimp only [val, minorantGz]
    rw [Real.exp_add]; ring
  have hder : (der - D * val) / Q = (minorantQN 1 / Q) *
      Real.exp (Real.pi * (minorantEta : ℝ) * n.val + (1 - (n.val : ℝ)) / z) *
      (z * (Real.pi * (minorantEta : ℝ) - D) - 1) := by
    dsimp only [val, der, minorantGz]
    rw [Real.exp_add]; ring
  rw [hval, hder]
  let i0 : Fin 20 := finiteJetOrder.symm (n, false)
  let i1 : Fin 20 := finiteJetOrder.symm (n, true)
  have hi0 : finiteJetOrder i0 = (n, false) := finiteJetOrder.apply_symm_apply _
  have hi1 : finiteJetOrder i1 = (n, true) := finiteJetOrder.apply_symm_apply _
  have hi0_node : fNodeAt ⟨i0.val / 2, by omega⟩ = n.val := by
    have h := (finiteJetOrder_eq i0).1; rw [hi0] at h; exact h.symm
  have hi1_node : fNodeAt ⟨i1.val / 2, by omega⟩ = n.val := by
    have h := (finiteJetOrder_eq i1).1; rw [hi1] at h; exact h.symm
  have hi0_mod : i0.val % 2 = 0 := by
    have h := (finiteJetOrder_eq i0).2; rw [hi0] at h; dsimp at h
    have : i0.val % 2 = 0 ∨ i0.val % 2 = 1 := by omega
    rcases this with hm | hm
    · exact hm
    · simp [hm] at h
  have hi1_mod : i1.val % 2 = 1 := by
    have h := (finiteJetOrder_eq i1).2; rw [hi1] at h; dsimp at h
    have : i1.val % 2 = 0 ∨ i1.val % 2 = 1 := by omega
    rcases this with hm | hm
    · simp [hm] at h
    · exact hm
  have hpos_eq : i0.val / 2 = i1.val / 2 := by
    have h1 : fNodeAt ⟨i0.val / 2, by omega⟩ = fNodeAt ⟨i1.val / 2, by omega⟩ := hi0_node.trans hi1_node.symm
    have hinj : Function.Injective fNodeAt := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [fNodeAt, fNodes]
    exact congrArg Fin.val (hinj h1)
  simp only [lp.coeFn_add, Pi.add_apply, real_r_apply]
  by_cases hlt : i0.val / 2 < 4
  · have hlt1 : i1.val / 2 < 4 := by omega
    have hnotom : n.val ∉ omFNodes := by
      have hk : ⟨i0.val / 2, by omega⟩ = (⟨0, by decide⟩ : Fin 10) ∨
          ⟨i0.val / 2, by omega⟩ = (⟨1, by decide⟩ : Fin 10) ∨
          ⟨i0.val / 2, by omega⟩ = (⟨2, by decide⟩ : Fin 10) ∨
          ⟨i0.val / 2, by omega⟩ = (⟨3, by decide⟩ : Fin 10) := by
        have : i0.val / 2 = 0 ∨ i0.val / 2 = 1 ∨ i0.val / 2 = 2 ∨ i0.val / 2 = 3 := by omega
        rcases this with h | h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
      rw [← hi0_node]
      rcases hk with h | h | h | h <;> rw [h] <;> decide
    rw [if_neg hnotom, if_neg hnotom, add_zero, add_zero]
    -- Compute e.coord at 2*pos and 2*pos + 1
    have he_pair : e.coord ⟨2 * (i0.val / 2), by omega⟩ = z * Real.exp ((1 - (n.val : ℝ)) / z) ∧
        e.coord ⟨2 * (i0.val / 2) + 1, by omega⟩ = Real.exp ((1 - (n.val : ℝ)) / z) := by
      have hcases : i0.val / 2 = 0 ∨ i0.val / 2 = 1 ∨ i0.val / 2 = 2 ∨ i0.val / 2 = 3 := by omega
      rcases hcases with hp | hp | hp | hp
      · have hn1 : n.val = 1 := by rw [← hi0_node]; simp [hp, fNodeAt, fNodes]
        simp only [hp, hn1, e, SignCertificate.gaussianParameters, SignCertificate.Parameters.coord, z]
        norm_num
      · have hn3 : n.val = 3 := by rw [← hi0_node]; simp [hp, fNodeAt, fNodes]
        simp only [hp, hn3, e, SignCertificate.gaussianParameters, SignCertificate.Parameters.coord, z]
        norm_num; ring
      · have hn4 : n.val = 4 := by rw [← hi0_node]; simp [hp, fNodeAt, fNodes]
        simp only [hp, hn4, e, SignCertificate.gaussianParameters, SignCertificate.Parameters.coord, z]
        norm_num
      · have hn7 : n.val = 7 := by rw [← hi0_node]; simp [hp, fNodeAt, fNodes]
        simp only [hp, hn7, e, SignCertificate.gaussianParameters, SignCertificate.Parameters.coord, z]
        norm_num
    constructor
    · change _ = (realYf *ᵥ e.coord) i0
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ⟨2 * (i0.val / 2), by omega⟩]
      · unfold realYf
        rw [dif_pos hlt, if_pos hi0_mod, if_pos rfl, hi0_node, he_pair.1, Real.exp_add]
        ring
      · intro j _ hj
        unfold realYf
        rw [dif_pos hlt, if_pos hi0_mod]
        have hne : j.val ≠ 2 * (i0.val / 2) := fun h => hj (Fin.ext h)
        rw [if_neg hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · change _ = (realYf *ᵥ e.coord) i1
      simp only [Matrix.mulVec, dotProduct]
      let j0 : Fin 8 := ⟨2 * (i1.val / 2), by omega⟩
      let j1 : Fin 8 := ⟨2 * (i1.val / 2) + 1, by omega⟩
      have hne01 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
      have hsum2 : ∑ j : Fin 8, realYf i1 j * e.coord j =
          realYf i1 j0 * e.coord j0 + realYf i1 j1 * e.coord j1 := by
        rw [← Finset.sum_subset (s₁ := {j0, j1}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne01]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have hne0 : j.val ≠ 2 * (i1.val / 2) := fun h => hj.1 (Fin.ext h)
          have hne1 : j.val ≠ 2 * (i1.val / 2) + 1 := fun h => hj.2 (Fin.ext h)
          unfold realYf
          rw [dif_pos hlt1, if_neg (by omega : ¬ i1.val % 2 = 0), if_neg hne0, if_neg hne1, zero_mul]
      rw [hsum2]
      have hYf0 : realYf i1 j0 = (minorantQN 1 / Q) * Real.exp (Real.pi * (minorantEta : ℝ) * n.val) *
          (Real.pi * (minorantEta : ℝ) - D) := by
        unfold realYf
        rw [dif_pos hlt1, if_neg (by omega : ¬ i1.val % 2 = 0), if_pos rfl, hi1_node]
      have hYf1 : realYf i1 j1 = -((minorantQN 1 / Q) * Real.exp (Real.pi * (minorantEta : ℝ) * n.val)) := by
        unfold realYf
        rw [dif_pos hlt1, if_neg (by omega : ¬ i1.val % 2 = 0), if_neg (by dsimp [j1]; omega),
          if_pos rfl, hi1_node]
      have hj0_eq : j0 = ⟨2 * (i0.val / 2), by omega⟩ := Fin.ext (by dsimp [j0]; omega)
      have hj1_eq : j1 = ⟨2 * (i0.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp [j1]; omega)
      rw [hYf0, hYf1, hj0_eq, hj1_eq, he_pair.1, he_pair.2, Real.exp_add]
      ring
  · have hlt1 : ¬ i1.val / 2 < 4 := by omega
    have hom : n.val ∈ omFNodes := by
      have hk : ⟨i0.val / 2, by omega⟩ = (⟨4, by decide⟩ : Fin 10) ∨
          ⟨i0.val / 2, by omega⟩ = (⟨5, by decide⟩ : Fin 10) ∨
          ⟨i0.val / 2, by omega⟩ = (⟨6, by decide⟩ : Fin 10) ∨
          ⟨i0.val / 2, by omega⟩ = (⟨7, by decide⟩ : Fin 10) ∨
          ⟨i0.val / 2, by omega⟩ = (⟨8, by decide⟩ : Fin 10) ∨
          ⟨i0.val / 2, by omega⟩ = (⟨9, by decide⟩ : Fin 10) := by
        have : i0.val / 2 = 4 ∨ i0.val / 2 = 5 ∨ i0.val / 2 = 6 ∨
            i0.val / 2 = 7 ∨ i0.val / 2 = 8 ∨ i0.val / 2 = 9 := by omega
        rcases this with h | h | h | h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))
      rw [← hi0_node]
      rcases hk with h | h | h | h | h | h <;> rw [h] <;> decide
    have hYf0 : (realYf *ᵥ e.coord) i0 = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold realYf; rw [dif_neg hlt, zero_mul]
    have hYf1 : (realYf *ᵥ e.coord) i1 = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold realYf; rw [dif_neg hlt1, zero_mul]
    constructor
    · change _ = (realYf *ᵥ e.coord) i0 + _
      rw [hYf0, zero_add, if_pos hom, if_neg Bool.false_ne_true]
    · change _ = (realYf *ᵥ e.coord) i1 + _
      rw [hYf1, zero_add, if_pos hom]
      simp only [↓reduceIte, z, Q, D]

/-! ### 5. Finite-node and tail-node equivalences -/

lemma finite_nodes_iff {α : ℝ} (hα : 1 ≤ α) (u₁ u₂ : FiniteJets) (w₁ w₂ : TailJets) :
    let p : CoefficientPair := (jetsToNodes u₁ w₁, jetsToNodes u₂ w₂)
    let z := minorantZ α hα
    let e := SignCertificate.gaussianParameters hα
    (∀ n : minorantNodes,
      J1 p n.val = minorantGz z n.val ∧ deriv (J1 p) n.val = deriv (minorantGz z) n.val ∧
      J2 p n.val = 0 ∧ deriv (J2 p) n.val = 0) ↔
    (u₁ - jetMatrix realR u₂ - finiteJetsOfVec (realR0 *ᵥ (realGamma2 *ᵥ e.coord)) - realB w₂ =
        finiteJetsOfVec (realYf *ᵥ e.coord) + real_r hα ∧
     u₂ - jetMatrix realR u₁ - finiteJetsOfVec (realR0 *ᵥ (realGamma1 *ᵥ e.coord)) - realB w₁ = 0) := by
  intro p z e
  have hz0 : z ≠ 0 := (minorantZ_pos hα).ne'
  -- Step 1: pointwise equivalence at each finite node n : minorantNodes
  have hnode (n : minorantNodes) :
      (J1 p n.val = minorantGz z n.val ∧ deriv (J1 p) n.val = deriv (minorantGz z) n.val ∧
       J2 p n.val = 0 ∧ deriv (J2 p) n.val = 0) ↔
      ((u₁ - jetMatrix realR u₂ - finiteJetsOfVec (realR0 *ᵥ (realGamma2 *ᵥ e.coord)) - realB w₂) (n, false) =
          (finiteJetsOfVec (realYf *ᵥ e.coord) + real_r hα) (n, false) ∧
       (u₁ - jetMatrix realR u₂ - finiteJetsOfVec (realR0 *ᵥ (realGamma2 *ᵥ e.coord)) - realB w₂) (n, true) =
          (finiteJetsOfVec (realYf *ᵥ e.coord) + real_r hα) (n, true) ∧
       (u₂ - jetMatrix realR u₁ - finiteJetsOfVec (realR0 *ᵥ (realGamma1 *ᵥ e.coord)) - realB w₁) (n, false) = 0 ∧
       (u₂ - jetMatrix realR u₁ - finiteJetsOfVec (realR0 *ᵥ (realGamma1 *ᵥ e.coord)) - realB w₁) (n, true) = 0) := by
    have hn_res : n.val ∈ shellResidues := (by decide : ∀ k ∈ minorantNodes, k ∈ shellResidues) n.val n.property
    have hn_pos : (0 : ℝ) < (n.val : ℝ) := by
      have : 1 ≤ n.val := by have := n.property; fin_cases n <;> decide
      exact_mod_cast (by omega : 0 < n.val)
    have hQne : minorantQN n.val ≠ 0 := (minorantQN_pos_of_res hn_res).ne'
    -- Derivatives of exp(π η s) * J₁ and exp(π η s) * J₂ at n.val
    have hK1_eq : (fun s => Real.exp (Real.pi * (minorantEta : ℝ) * s) * J1 p s) =ᶠ[𝓝 (n.val : ℝ)]
        (fun s => finiteProfile p.1 s +
          Real.exp (Real.pi * (minorantEta : ℝ) * s) * tailProfile p.1 minorantC1 s +
          fourierSpectral p.2 minorantC2 minorantHH s) := by
      filter_upwards [Ioi_mem_nhds hn_pos] with s hs
      exact exp_eta_mul_J1_eq p hs.le
    have hK2_eq : (fun s => Real.exp (Real.pi * (minorantEta : ℝ) * s) * J2 p s) =ᶠ[𝓝 (n.val : ℝ)]
        (fun s => finiteProfile p.2 s +
          Real.exp (Real.pi * (minorantEta : ℝ) * s) * tailProfile p.2 minorantC2 s +
          fourierSpectral p.1 minorantC1 minorantHH s) := by
      filter_upwards [Ioi_mem_nhds hn_pos] with s hs
      exact exp_eta_mul_J2_eq p hs.le
    have hf1 := finiteProfile_jet_copy p.1 n 0
    have hf2 := finiteProfile_jet_copy p.2 n 0
    simp only [Int.cast_zero, zero_mul, add_zero] at hf1 hf2
    have ht1 := tailProfile_finite_node_jet p.1 minorantC1 n
    have ht2 := tailProfile_finite_node_jet p.2 minorantC2 n
    have hexp_d : HasDerivAt (fun r => Real.exp (Real.pi * (minorantEta : ℝ) * r))
        (Real.exp (Real.pi * (minorantEta : ℝ) * n.val) * (Real.pi * (minorantEta : ℝ))) n.val := by
      simpa [mul_comm] using ((hasDerivAt_id (n.val : ℝ)).const_mul (Real.pi * (minorantEta : ℝ))).exp
    have het1 : HasDerivAt (fun s => Real.exp (Real.pi * (minorantEta : ℝ) * s) * tailProfile p.1 minorantC1 s) 0 n.val := by
      simpa [ht1.1] using hexp_d.fun_mul ht1.2
    have het2 : HasDerivAt (fun s => Real.exp (Real.pi * (minorantEta : ℝ) * s) * tailProfile p.2 minorantC2 s) 0 n.val := by
      simpa [ht2.1] using hexp_d.fun_mul ht2.2
    have hfs1 : HasDerivAt (fourierSpectral p.2 minorantC2 minorantHH)
        (fourierSpectralDeriv p.2 minorantC2 minorantHH 1 n.val) n.val := by
      have h := fourierSpectralDeriv_hasDerivAt p.2 minorantC2 minorantHH 0 n.val
      simpa only [show fourierSpectralDeriv p.2 minorantC2 minorantHH 0 = fourierSpectral p.2 minorantC2 minorantHH from
        funext (fourierSpectralDeriv_zero _ _ _), zero_add] using h
    have hfs2 : HasDerivAt (fourierSpectral p.1 minorantC1 minorantHH)
        (fourierSpectralDeriv p.1 minorantC1 minorantHH 1 n.val) n.val := by
      have h := fourierSpectralDeriv_hasDerivAt p.1 minorantC1 minorantHH 0 n.val
      simpa only [show fourierSpectralDeriv p.1 minorantC1 minorantHH 0 = fourierSpectral p.1 minorantC1 minorantHH from
        funext (fourierSpectralDeriv_zero _ _ _), zero_add] using h
    have hK1_d : HasDerivAt (fun s => Real.exp (Real.pi * (minorantEta : ℝ) * s) * J1 p s)
        (minorantQN n.val * (u₁ (n, true) + minorantDN n.val * u₁ (n, false)) +
          fourierSpectralDeriv p.2 minorantC2 minorantHH 1 n.val) n.val := by
      have h := ((hf1.2.fun_add het1).fun_add hfs1).congr_of_eventuallyEq hK1_eq
      exact h.congr_deriv (by simp only [p, jetsToNodes]; ring)
    have hK2_d : HasDerivAt (fun s => Real.exp (Real.pi * (minorantEta : ℝ) * s) * J2 p s)
        (minorantQN n.val * (u₂ (n, true) + minorantDN n.val * u₂ (n, false)) +
          fourierSpectralDeriv p.1 minorantC1 minorantHH 1 n.val) n.val := by
      have h := ((hf2.2.fun_add het2).fun_add hfs2).congr_of_eventuallyEq hK2_eq
      exact h.congr_deriv (by simp only [p, jetsToNodes]; ring)
    -- Also J1 and J2 are differentiable at n.val
    have hJ1_d : ∃ d, HasDerivAt (J1 p) d n.val := by
      have hneg : HasDerivAt (fun s => Real.exp (-(Real.pi * (minorantEta : ℝ)) * s))
          (Real.exp (-(Real.pi * (minorantEta : ℝ)) * n.val) * -(Real.pi * (minorantEta : ℝ))) n.val := by
        simpa [mul_comm] using ((hasDerivAt_id (n.val : ℝ)).const_mul (-(Real.pi * (minorantEta : ℝ)))).exp
      refine ⟨_, (hneg.fun_mul hK1_d).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)⟩
      dsimp only
      rw [← mul_assoc, ← Real.exp_add]
      have : -(Real.pi * (minorantEta : ℝ)) * s + Real.pi * (minorantEta : ℝ) * s = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have hJ2_d : ∃ d, HasDerivAt (J2 p) d n.val := by
      have hneg : HasDerivAt (fun s => Real.exp (-(Real.pi * (minorantEta : ℝ)) * s))
          (Real.exp (-(Real.pi * (minorantEta : ℝ)) * n.val) * -(Real.pi * (minorantEta : ℝ))) n.val := by
        simpa [mul_comm] using ((hasDerivAt_id (n.val : ℝ)).const_mul (-(Real.pi * (minorantEta : ℝ)))).exp
      refine ⟨_, (hneg.fun_mul hK2_d).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)⟩
      dsimp only
      rw [← mul_assoc, ← Real.exp_add]
      have : -(Real.pi * (minorantEta : ℝ)) * s + Real.pi * (minorantEta : ℝ) * s = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    obtain ⟨d1, hd1⟩ := hJ1_d
    obtain ⟨d2, hd2⟩ := hJ2_d
    have hG_d := minorantGz_hasDerivAt hz0 n.val
    have hKG_d := exp_eta_mul_Gz_hasDerivAt hz0 n.val
    have h0_d : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 n.val := hasDerivAt_const _ _
    -- Equivalence for J1
    have hiff1 : (J1 p n.val = minorantGz z n.val ∧ deriv (J1 p) n.val = deriv (minorantGz z) n.val) ↔
        ((u₁ - jetMatrix realR u₂ - finiteJetsOfVec (realR0 *ᵥ (realGamma2 *ᵥ e.coord)) - realB w₂) (n, false) =
            (finiteJetsOfVec (realYf *ᵥ e.coord) + real_r hα) (n, false) ∧
         (u₁ - jetMatrix realR u₂ - finiteJetsOfVec (realR0 *ᵥ (realGamma2 *ᵥ e.coord)) - realB w₂) (n, true) =
            (finiteJetsOfVec (realYf *ᵥ e.coord) + real_r hα) (n, true)) := by
      rw [jet_eq_iff_exp_mul_jet_eq (c := Real.pi * (minorantEta : ℝ)) hd1 hG_d,
        hK1_d.deriv, hKG_d.deriv,
        exp_eta_mul_J1_eq p hn_pos.le, hf1.1, ht1.1, mul_zero, add_zero,
        jet_pair_eq_iff_div hQne (minorantDN n.val)]
      obtain ⟨hfs_v, hfs_d⟩ := fourierSpectral_finite_node_jet u₂ w₂ minorantC2 n
      obtain ⟨ht_v, ht_d⟩ := target_finite_eq hα n
      rw [add_div, mul_div_cancel_left₀ _ hQne, hfs_v, ht_v,
        show (minorantQN n.val * (u₁ (n, true) + minorantDN n.val * u₁ (n, false)) +
            fourierSpectralDeriv p.2 minorantC2 minorantHH 1 n.val -
            minorantDN n.val * (minorantQN n.val * p.1.c n + fourierSpectral p.2 minorantC2 minorantHH n.val)) /
            minorantQN n.val =
          u₁ (n, true) + (fourierSpectralDeriv p.2 minorantC2 minorantHH 1 n.val -
            minorantDN n.val * fourierSpectral p.2 minorantC2 minorantHH n.val) / minorantQN n.val by
          simp only [p, jetsToNodes]; field_simp [hQne]; ring,
        hfs_d, ht_d, realGamma2_mulVec e]
      simp only [p, jetsToNodes, lp.coeFn_sub, Pi.sub_apply]
      constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
    -- Equivalence for J2
    have hiff2 : (J2 p n.val = 0 ∧ deriv (J2 p) n.val = 0) ↔
        ((u₂ - jetMatrix realR u₁ - finiteJetsOfVec (realR0 *ᵥ (realGamma1 *ᵥ e.coord)) - realB w₁) (n, false) = 0 ∧
         (u₂ - jetMatrix realR u₁ - finiteJetsOfVec (realR0 *ᵥ (realGamma1 *ᵥ e.coord)) - realB w₁) (n, true) = 0) := by
      have h0_eq : (J2 p n.val = 0 ∧ deriv (J2 p) n.val = 0) ↔
          (J2 p n.val = (fun _ : ℝ => (0 : ℝ)) n.val ∧ deriv (J2 p) n.val = deriv (fun _ : ℝ => (0 : ℝ)) n.val) := by
        simp
      rw [h0_eq, jet_eq_iff_exp_mul_jet_eq (c := Real.pi * (minorantEta : ℝ)) hd2 h0_d,
        hK2_d.deriv, exp_eta_mul_J2_eq p hn_pos.le, hf2.1, ht2.1, mul_zero, add_zero]
      simp only [mul_zero, deriv_const]
      rw [jet_pair_eq_iff_div hQne (minorantDN n.val)]
      obtain ⟨hfs_v, hfs_d⟩ := fourierSpectral_finite_node_jet u₁ w₁ minorantC1 n
      rw [add_div, mul_div_cancel_left₀ _ hQne, hfs_v, zero_div,
        show (minorantQN n.val * (u₂ (n, true) + minorantDN n.val * u₂ (n, false)) +
            fourierSpectralDeriv p.1 minorantC1 minorantHH 1 n.val -
            minorantDN n.val * (minorantQN n.val * p.2.c n + fourierSpectral p.1 minorantC1 minorantHH n.val)) /
            minorantQN n.val =
          u₂ (n, true) + (fourierSpectralDeriv p.1 minorantC1 minorantHH 1 n.val -
            minorantDN n.val * fourierSpectral p.1 minorantC1 minorantHH n.val) / minorantQN n.val by
          simp only [p, jetsToNodes]; field_simp [hQne]; ring,
        hfs_d, mul_zero, sub_zero, zero_div, realGamma1_mulVec e]
      simp only [p, jetsToNodes, lp.coeFn_sub, Pi.sub_apply]
      constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
    tauto
  constructor
  · intro h
    constructor <;> (apply lp.ext; funext ⟨n, b⟩; have hn := (hnode n).mp (h n); cases b <;> tauto)
  · rintro ⟨h1, h2⟩ n
    refine (hnode n).mpr ?_
    exact ⟨congrArg (fun x : FiniteJets => x (n, false)) h1,
           congrArg (fun x : FiniteJets => x (n, true)) h1,
           congrArg (fun x : FiniteJets => x (n, false)) h2,
           congrArg (fun x : FiniteJets => x (n, true)) h2⟩

lemma tail_nodes_iff {α : ℝ} (hα : 1 ≤ α) (u₁ u₂ : FiniteJets) (w₁ w₂ : TailJets) :
    let p : CoefficientPair := (jetsToNodes u₁ w₁, jetsToNodes u₂ w₂)
    let z := minorantZ α hα
    (∀ m : minorantTail,
      J1 p m.val = minorantGz z m.val ∧ deriv (J1 p) m.val = deriv (minorantGz z) m.val ∧
      J2 p m.val = 0 ∧ deriv (J2 p) m.val = 0) ↔
    (w₁ + (realA_own u₁ + realA_own_c0) +
        (realC_opp u₂ + realC_opp_c0 + (minorantC2 : ℝ) • realC_v + realD w₂) = real_omT hα ∧
     w₂ + (realA_own u₂ + realA_own_c0) +
        (realC_opp u₁ + realC_opp_c0 + (minorantC1 : ℝ) • realC_v + realD w₁) = 0) := by
  intro p z
  have hz0 : z ≠ 0 := (minorantZ_pos hα).ne'
  have hown_eq (u : FiniteJets) (w : TailJets) (m : minorantTail) :
      let r := m.val % 36
      let Q := minorantQN r
      let D := minorantDN r
      let e_m := Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val)
      let c := if h : r ∈ minorantNodes then u (⟨r, h⟩, false) else if r = 0 then (minorantC0 : ℝ) else 0
      let d := if h : r ∈ minorantNodes then u (⟨r, h⟩, true) else 0
      (e_m * Q * c) / Q = (realA_own u + realA_own_c0) (m, false) ∧
      (e_m * Q * (d + (D - Real.pi * (minorantEta : ℝ)) * c) - D * (e_m * Q * c)) / Q =
        (realA_own u + realA_own_c0) (m, true) := by
    intro r Q D e_m c d
    have hQne : minorantQN (m.val % 36) ≠ 0 := (minorantQN_pos_of_res m.property.1.2).ne'
    simp only [lp.coeFn_add, Pi.add_apply, realA_own_apply, realA_own_c0_apply]
    dsimp only [r, Q, D, e_m, c, d]
    by_cases hrf : m.val % 36 ∈ minorantNodes
    · have hr0 : m.val % 36 ≠ 0 := fun h => (by decide : 0 ∉ minorantNodes) (h ▸ hrf)
      simp only [dif_pos hrf, if_neg hr0, Bool.false_eq_true, ↓reduceIte, add_zero]
      constructor <;> (field_simp [hQne]; try ring)
    · by_cases hr0 : m.val % 36 = 0
      · simp only [dif_neg hrf, if_pos hr0, Bool.false_eq_true, ↓reduceIte, zero_add]
        constructor <;> (field_simp [hQne]; try ring)
      · simp only [dif_neg hrf, if_neg hr0, add_zero, mul_zero, zero_div, sub_zero]
        exact ⟨trivial, trivial⟩
  have hnode (m : minorantTail) :
      (J1 p m.val = minorantGz z m.val ∧ deriv (J1 p) m.val = deriv (minorantGz z) m.val ∧
       J2 p m.val = 0 ∧ deriv (J2 p) m.val = 0) ↔
      ((w₁ + (realA_own u₁ + realA_own_c0) +
          (realC_opp u₂ + realC_opp_c0 + (minorantC2 : ℝ) • realC_v + realD w₂)) (m, false) = real_omT hα (m, false) ∧
       (w₁ + (realA_own u₁ + realA_own_c0) +
          (realC_opp u₂ + realC_opp_c0 + (minorantC2 : ℝ) • realC_v + realD w₂)) (m, true) = real_omT hα (m, true) ∧
       (w₂ + (realA_own u₂ + realA_own_c0) +
          (realC_opp u₁ + realC_opp_c0 + (minorantC1 : ℝ) • realC_v + realD w₁)) (m, false) = 0 ∧
       (w₂ + (realA_own u₂ + realA_own_c0) +
          (realC_opp u₁ + realC_opp_c0 + (minorantC1 : ℝ) • realC_v + realD w₁)) (m, true) = 0) := by
    have hm_pos : (0 : ℝ) < (m.val : ℝ) := by exact_mod_cast (by have := m.property.1.1; omega : 0 < m.val)
    have hQne : minorantQN (m.val % 36) ≠ 0 := (minorantQN_pos_of_res m.property.1.2).ne'
    have hJ1_eq : J1 p =ᶠ[𝓝 (m.val : ℝ)]
        (fun s => weightedFiniteProfile p.1 s + tailProfile p.1 minorantC1 s +
          fourierSpectral p.2 minorantC2 minorantH s) := by
      filter_upwards [Ioi_mem_nhds hm_pos] with s hs
      exact J1_eq_sum p hs.le
    have hJ2_eq : J2 p =ᶠ[𝓝 (m.val : ℝ)]
        (fun s => weightedFiniteProfile p.2 s + tailProfile p.2 minorantC2 s +
          fourierSpectral p.1 minorantC1 minorantH s) := by
      filter_upwards [Ioi_mem_nhds hm_pos] with s hs
      exact J2_eq_sum p hs.le
    have hwf1 := weightedFiniteProfile_tail_jet p.1 m
    have hwf2 := weightedFiniteProfile_tail_jet p.2 m
    have ht1 := tailProfile_tail_node_jet p.1 minorantC1 m
    have ht2 := tailProfile_tail_node_jet p.2 minorantC2 m
    have hfs1 : HasDerivAt (fourierSpectral p.2 minorantC2 minorantH)
        (fourierSpectralDeriv p.2 minorantC2 minorantH 1 m.val) m.val := by
      have h := fourierSpectralDeriv_hasDerivAt p.2 minorantC2 minorantH 0 m.val
      simpa only [show fourierSpectralDeriv p.2 minorantC2 minorantH 0 = fourierSpectral p.2 minorantC2 minorantH from
        funext (fourierSpectralDeriv_zero _ _ _), zero_add] using h
    have hfs2 : HasDerivAt (fourierSpectral p.1 minorantC1 minorantH)
        (fourierSpectralDeriv p.1 minorantC1 minorantH 1 m.val) m.val := by
      have h := fourierSpectralDeriv_hasDerivAt p.1 minorantC1 minorantH 0 m.val
      simpa only [show fourierSpectralDeriv p.1 minorantC1 minorantH 0 = fourierSpectral p.1 minorantC1 minorantH from
        funext (fourierSpectralDeriv_zero _ _ _), zero_add] using h
    have hJ1_d := ((hwf1.2.fun_add ht1.2).fun_add hfs1).congr_of_eventuallyEq hJ1_eq
    have hJ2_d := ((hwf2.2.fun_add ht2.2).fun_add hfs2).congr_of_eventuallyEq hJ2_eq
    have hG_d := minorantGz_hasDerivAt hz0 m.val
    obtain ⟨hown1_v, hown1_d⟩ := hown_eq u₁ w₁ m
    obtain ⟨hown2_v, hown2_d⟩ := hown_eq u₂ w₂ m
    obtain ⟨hfs1_v, hfs1_d⟩ := fourierSpectral_tail_node_jet u₂ w₂ minorantC2 m
    obtain ⟨hfs2_v, hfs2_d⟩ := fourierSpectral_tail_node_jet u₁ w₁ minorantC1 m
    have homT_v : minorantGz z m.val / minorantQN (m.val % 36) = real_omT hα (m, false) := by
      rw [real_omT_apply]; simp only [Bool.false_eq_true, ↓reduceIte, minorantGz, z]; ring
    have homT_d : (-(minorantQN 1) * Real.exp ((1 - (m.val : ℝ)) / z) -
        minorantDN (m.val % 36) * minorantGz z m.val) / minorantQN (m.val % 36) = real_omT hα (m, true) := by
      rw [real_omT_apply]; simp only [↓reduceIte, minorantGz, z]; ring
    have hiff1 : (J1 p m.val = minorantGz z m.val ∧ deriv (J1 p) m.val = deriv (minorantGz z) m.val) ↔
        ((w₁ + (realA_own u₁ + realA_own_c0) +
            (realC_opp u₂ + realC_opp_c0 + (minorantC2 : ℝ) • realC_v + realD w₂)) (m, false) = real_omT hα (m, false) ∧
         (w₁ + (realA_own u₁ + realA_own_c0) +
            (realC_opp u₂ + realC_opp_c0 + (minorantC2 : ℝ) • realC_v + realD w₂)) (m, true) = real_omT hα (m, true)) := by
      rw [J1_eq_sum p hm_pos.le, hJ1_d.deriv, hG_d.deriv, hwf1.1, ht1.1,
        jet_pair_eq_iff_div hQne (minorantDN (m.val % 36)), homT_v, homT_d]
      have hV : (Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * minorantQN (m.val % 36) *
            (if h : m.val % 36 ∈ minorantNodes then p.1.c ⟨m.val % 36, h⟩ else if m.val % 36 = 0 then (minorantC0 : ℝ) else 0) +
          minorantQN (m.val % 36) * p.1.a m + fourierSpectral p.2 minorantC2 minorantH m.val) / minorantQN (m.val % 36) =
          (w₁ + (realA_own u₁ + realA_own_c0) +
            (realC_opp u₂ + realC_opp_c0 + (minorantC2 : ℝ) • realC_v + realD w₂)) (m, false) := by
        rw [add_div, add_div, mul_div_cancel_left₀ _ hQne]
        change _ + w₁ (m, false) + _ = _
        rw [hfs1_v]
        simp only [p, jetsToNodes]
        rw [hown1_v]
        simp only [lp.coeFn_add, Pi.add_apply]; ring
      have hD : (Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * minorantQN (m.val % 36) *
            ((if h : m.val % 36 ∈ minorantNodes then p.1.d ⟨m.val % 36, h⟩ else 0) +
              (minorantDN (m.val % 36) - Real.pi * (minorantEta : ℝ)) *
                (if h : m.val % 36 ∈ minorantNodes then p.1.c ⟨m.val % 36, h⟩ else if m.val % 36 = 0 then (minorantC0 : ℝ) else 0)) +
          minorantQN (m.val % 36) * (p.1.b m + minorantDN (m.val % 36) * p.1.a m) +
          fourierSpectralDeriv p.2 minorantC2 minorantH 1 m.val -
          minorantDN (m.val % 36) *
            (Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * minorantQN (m.val % 36) *
              (if h : m.val % 36 ∈ minorantNodes then p.1.c ⟨m.val % 36, h⟩ else if m.val % 36 = 0 then (minorantC0 : ℝ) else 0) +
            minorantQN (m.val % 36) * p.1.a m + fourierSpectral p.2 minorantC2 minorantH m.val)) / minorantQN (m.val % 36) =
          (w₁ + (realA_own u₁ + realA_own_c0) +
            (realC_opp u₂ + realC_opp_c0 + (minorantC2 : ℝ) • realC_v + realD w₂)) (m, true) := by
        have hlin (a1 a2 a3 b1 b2 b3 : ℝ) :
            ((b1 + b2 + b3) - minorantDN (m.val % 36) * (a1 + a2 + a3)) / minorantQN (m.val % 36) =
            (b1 - minorantDN (m.val % 36) * a1) / minorantQN (m.val % 36) +
            (b2 - minorantDN (m.val % 36) * a2) / minorantQN (m.val % 36) +
            (b3 - minorantDN (m.val % 36) * a3) / minorantQN (m.val % 36) := by ring
        rw [hlin]
        have hmid : (minorantQN (m.val % 36) * (p.1.b m + minorantDN (m.val % 36) * p.1.a m) -
            minorantDN (m.val % 36) * (minorantQN (m.val % 36) * p.1.a m)) / minorantQN (m.val % 36) =
            w₁ (m, true) := by
          change _ = p.1.b m; field_simp [hQne]; ring
        rw [hmid]
        change _ + w₁ (m, true) + _ = _
        rw [hfs1_d]
        simp only [p, jetsToNodes]
        rw [hown1_d]
        simp only [lp.coeFn_add, Pi.add_apply]; ring
      rw [hV, hD]
    have hiff2 : (J2 p m.val = 0 ∧ deriv (J2 p) m.val = 0) ↔
        ((w₂ + (realA_own u₂ + realA_own_c0) +
            (realC_opp u₁ + realC_opp_c0 + (minorantC1 : ℝ) • realC_v + realD w₁)) (m, false) = 0 ∧
         (w₂ + (realA_own u₂ + realA_own_c0) +
            (realC_opp u₁ + realC_opp_c0 + (minorantC1 : ℝ) • realC_v + realD w₁)) (m, true) = 0) := by
      rw [J2_eq_sum p hm_pos.le, hJ2_d.deriv, hwf2.1, ht2.1,
        jet_pair_eq_iff_div hQne (minorantDN (m.val % 36)), zero_div, mul_zero, sub_zero, zero_div]
      have hV : (Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * minorantQN (m.val % 36) *
            (if h : m.val % 36 ∈ minorantNodes then p.2.c ⟨m.val % 36, h⟩ else if m.val % 36 = 0 then (minorantC0 : ℝ) else 0) +
          minorantQN (m.val % 36) * p.2.a m + fourierSpectral p.1 minorantC1 minorantH m.val) / minorantQN (m.val % 36) =
          (w₂ + (realA_own u₂ + realA_own_c0) +
            (realC_opp u₁ + realC_opp_c0 + (minorantC1 : ℝ) • realC_v + realD w₁)) (m, false) := by
        rw [add_div, add_div, mul_div_cancel_left₀ _ hQne]
        change _ + w₂ (m, false) + _ = _
        rw [hfs2_v]
        simp only [p, jetsToNodes]
        rw [hown2_v]
        simp only [lp.coeFn_add, Pi.add_apply]; ring
      have hD : (Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * minorantQN (m.val % 36) *
            ((if h : m.val % 36 ∈ minorantNodes then p.2.d ⟨m.val % 36, h⟩ else 0) +
              (minorantDN (m.val % 36) - Real.pi * (minorantEta : ℝ)) *
                (if h : m.val % 36 ∈ minorantNodes then p.2.c ⟨m.val % 36, h⟩ else if m.val % 36 = 0 then (minorantC0 : ℝ) else 0)) +
          minorantQN (m.val % 36) * (p.2.b m + minorantDN (m.val % 36) * p.2.a m) +
          fourierSpectralDeriv p.1 minorantC1 minorantH 1 m.val -
          minorantDN (m.val % 36) *
            (Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val) * minorantQN (m.val % 36) *
              (if h : m.val % 36 ∈ minorantNodes then p.2.c ⟨m.val % 36, h⟩ else if m.val % 36 = 0 then (minorantC0 : ℝ) else 0) +
            minorantQN (m.val % 36) * p.2.a m + fourierSpectral p.1 minorantC1 minorantH m.val)) / minorantQN (m.val % 36) =
          (w₂ + (realA_own u₂ + realA_own_c0) +
            (realC_opp u₁ + realC_opp_c0 + (minorantC1 : ℝ) • realC_v + realD w₁)) (m, true) := by
        have hlin (a1 a2 a3 b1 b2 b3 : ℝ) :
            ((b1 + b2 + b3) - minorantDN (m.val % 36) * (a1 + a2 + a3)) / minorantQN (m.val % 36) =
            (b1 - minorantDN (m.val % 36) * a1) / minorantQN (m.val % 36) +
            (b2 - minorantDN (m.val % 36) * a2) / minorantQN (m.val % 36) +
            (b3 - minorantDN (m.val % 36) * a3) / minorantQN (m.val % 36) := by ring
        rw [hlin]
        have hmid : (minorantQN (m.val % 36) * (p.2.b m + minorantDN (m.val % 36) * p.2.a m) -
            minorantDN (m.val % 36) * (minorantQN (m.val % 36) * p.2.a m)) / minorantQN (m.val % 36) =
            w₂ (m, true) := by
          change _ = p.2.b m; field_simp [hQne]; ring
        rw [hmid]
        change _ + w₂ (m, true) + _ = _
        rw [hfs2_d]
        simp only [p, jetsToNodes]
        rw [hown2_d]
        simp only [lp.coeFn_add, Pi.add_apply]; ring
      rw [hV, hD]
    tauto
  constructor
  · intro h
    constructor <;> (apply lp.ext; funext ⟨m, b⟩; have hm := (hnode m).mp (h m); cases b <;> tauto)
  · rintro ⟨h1, h2⟩ m
    refine (hnode m).mpr ?_
    exact ⟨congrArg (fun x : TailJets => x (m, false)) h1,
           congrArg (fun x : TailJets => x (m, true)) h1,
           congrArg (fun x : TailJets => x (m, false)) h2,
           congrArg (fun x : TailJets => x (m, true)) h2⟩

/-! ### 6. Main equivalence theorem -/

private lemma jetMatrix_eval (A : Matrix (Fin 20) (Fin 20) ℝ) (u : FiniteJets) (x : minorantNodes × Bool) :
    jetMatrix A u x = (A *ᵥ finiteJetsToVec u) (finiteJetOrder.symm x) := rfl

private lemma comp_sum_eq {α : ℝ} (hα : 1 ≤ α) :
    let e := SignCertificate.gaussianParameters hα
    (jetMatrix ((1 : Matrix (Fin 20) (Fin 20) ℝ) - realR)) (compA1 hα + compA2 hα) =
      finiteJetsOfVec (realYf *ᵥ e.coord) +
      finiteJetsOfVec (realR0 *ᵥ (realGamma2 *ᵥ e.coord)) +
      finiteJetsOfVec (realR0 *ᵥ (realGamma1 *ᵥ e.coord)) := by
  intro e
  have hsum : compA1 hα + compA2 hα = finiteJetsOfVec (realUp *ᵥ e.coord) := by
    apply lp.ext; funext x
    simp only [compA1, compA2, lp.coeFn_add, Pi.add_apply, finiteJetsOfVec]
    change (realA1f *ᵥ e.coord) (finiteJetOrder.symm x) + (realA2f *ᵥ e.coord) (finiteJetOrder.symm x) =
      (realUp *ᵥ e.coord) (finiteJetOrder.symm x)
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold realA1f realA2f; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
  rw [hsum]
  apply lp.ext; funext x
  rw [jetMatrix_eval, finiteJets_vec_roundtrip]
  simp only [lp.coeFn_add, Pi.add_apply, finiteJetsOfVec]
  rw [Matrix.mulVec_mulVec]
  have hmul : ((1 : Matrix (Fin 20) (Fin 20) ℝ) - realR) * realUp =
      realYf + realR0 * (realGamma2 + realGamma1) := by
    unfold realUp
    rw [← Matrix.mul_assoc, realInvMinus_spec.1, Matrix.one_mul]
  rw [hmul, Matrix.add_mulVec, Matrix.mul_add, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Pi.add_apply]; ring

private lemma comp_sub_eq {α : ℝ} (hα : 1 ≤ α) :
    let e := SignCertificate.gaussianParameters hα
    (jetMatrix ((1 : Matrix (Fin 20) (Fin 20) ℝ) + realR)) (compA1 hα - compA2 hα) =
      finiteJetsOfVec (realYf *ᵥ e.coord) +
      finiteJetsOfVec (realR0 *ᵥ (realGamma2 *ᵥ e.coord)) -
      finiteJetsOfVec (realR0 *ᵥ (realGamma1 *ᵥ e.coord)) := by
  intro e
  have hsub : compA1 hα - compA2 hα = finiteJetsOfVec (realUm *ᵥ e.coord) := by
    apply lp.ext; funext x
    simp only [compA1, compA2, lp.coeFn_sub, Pi.sub_apply, finiteJetsOfVec]
    change (realA1f *ᵥ e.coord) (finiteJetOrder.symm x) - (realA2f *ᵥ e.coord) (finiteJetOrder.symm x) =
      (realUm *ᵥ e.coord) (finiteJetOrder.symm x)
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold realA1f realA2f; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
  rw [hsub]
  apply lp.ext; funext x
  rw [jetMatrix_eval, finiteJets_vec_roundtrip]
  simp only [lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply, finiteJetsOfVec]
  rw [Matrix.mulVec_mulVec]
  have hmul : ((1 : Matrix (Fin 20) (Fin 20) ℝ) + realR) * realUm =
      realYf + realR0 * (realGamma2 - realGamma1) := by
    unfold realUm
    rw [← Matrix.mul_assoc, realInvPlus_spec.1, Matrix.one_mul]
  rw [hmul, Matrix.add_mulVec, Matrix.mul_sub, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply]; ring

private lemma jetMatrix_one_sub_realR (u : FiniteJets) :
    jetMatrix ((1 : Matrix (Fin 20) (Fin 20) ℝ) - realR) u = u - jetMatrix realR u := by
  apply lp.ext; funext x
  rw [lp.coeFn_sub, Pi.sub_apply, jetMatrix_eval, jetMatrix_eval, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, finiteJetsToVec, Equiv.apply_symm_apply]

private lemma jetMatrix_one_add_realR (u : FiniteJets) :
    jetMatrix ((1 : Matrix (Fin 20) (Fin 20) ℝ) + realR) u = u + jetMatrix realR u := by
  apply lp.ext; funext x
  rw [lp.coeFn_add, Pi.add_apply, jetMatrix_eval, jetMatrix_eval, Matrix.add_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply, finiteJetsToVec, Equiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
theorem matchesJets_iff_trueJetBlocks {α : ℝ} (hα : 1 ≤ α) (v w : FiniteJets × TailJets) :
    MatchesJets (restoreNodes (compA1 hα) (compA2 hα) v w) (minorantZ α hα) ↔
      (trueJetBlocks hα true).Equations v ∧ (trueJetBlocks hα false).Equations w := by
  set u₁ : FiniteJets := compA1 hα + (1 / 2 : ℝ) • (v.1 + w.1)
  set u₂ : FiniteJets := compA2 hα + (1 / 2 : ℝ) • (v.1 - w.1)
  set w₁ : TailJets := (1 / 2 : ℝ) • (v.2 + w.2)
  set w₂ : TailJets := (1 / 2 : ℝ) • (v.2 - w.2)
  set p : CoefficientPair := (jetsToNodes u₁ w₁, jetsToNodes u₂ w₂)
  change MatchesJets p (minorantZ α hα) ↔ _
  -- Partition shellN into minorantNodes and minorantTail
  have hpart : MatchesJets p (minorantZ α hα) ↔
      (∀ n : minorantNodes,
        J1 p n.val = minorantGz (minorantZ α hα) n.val ∧
        deriv (J1 p) n.val = deriv (minorantGz (minorantZ α hα)) n.val ∧
        J2 p n.val = 0 ∧ deriv (J2 p) n.val = 0) ∧
      (∀ m : minorantTail,
        J1 p m.val = minorantGz (minorantZ α hα) m.val ∧
        deriv (J1 p) m.val = deriv (minorantGz (minorantZ α hα)) m.val ∧
        J2 p m.val = 0 ∧ deriv (J2 p) m.val = 0) := by
    constructor
    · intro hm
      refine ⟨fun n => ?_, fun m => ?_⟩
      · have hn : n.val ∈ shellN := ⟨by have := n.property; fin_cases n <;> decide,
          by have := n.property; fin_cases n <;> decide⟩
        exact ⟨hm.value₁ _ hn, hm.slope₁ _ hn, hm.value₂ _ hn, hm.slope₂ _ hn⟩
      · exact ⟨hm.value₁ _ m.property.1, hm.slope₁ _ m.property.1,
          hm.value₂ _ m.property.1, hm.slope₂ _ m.property.1⟩
    · rintro ⟨hf, ht⟩
      refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
      · by_cases hmem : n ∈ minorantNodes
        · exact (hf ⟨n, hmem⟩).1
        · exact (ht ⟨n, hn, hmem⟩).1
      · by_cases hmem : n ∈ minorantNodes
        · exact (hf ⟨n, hmem⟩).2.1
        · exact (ht ⟨n, hn, hmem⟩).2.1
      · by_cases hmem : n ∈ minorantNodes
        · exact (hf ⟨n, hmem⟩).2.2.1
        · exact (ht ⟨n, hn, hmem⟩).2.2.1
      · by_cases hmem : n ∈ minorantNodes
        · exact (hf ⟨n, hmem⟩).2.2.2
        · exact (ht ⟨n, hn, hmem⟩).2.2.2
  have hfin_eq := finite_nodes_iff hα u₁ u₂ w₁ w₂
  have htail_eq := tail_nodes_iff hα u₁ u₂ w₁ w₂
  dsimp only at hfin_eq htail_eq
  rw [hpart, hfin_eq, htail_eq]
  -- Algebraic sum/difference equivalence for finite nodes
  have hu_sum : u₁ + u₂ = compA1 hα + compA2 hα + v.1 := by
    dsimp only [u₁, u₂]; module
  have hu_sub : u₁ - u₂ = compA1 hα - compA2 hα + w.1 := by
    dsimp only [u₁, u₂]; module
  have hw_sum : w₁ + w₂ = v.2 := by
    dsimp only [w₁, w₂]; module
  have hw_sub : w₁ - w₂ = w.2 := by
    dsimp only [w₁, w₂]; module
  have hfin_iff :
      (u₁ - jetMatrix realR u₂ - finiteJetsOfVec (realR0 *ᵥ (realGamma2 *ᵥ (SignCertificate.gaussianParameters hα).coord)) - realB w₂ =
          finiteJetsOfVec (realYf *ᵥ (SignCertificate.gaussianParameters hα).coord) + real_r hα ∧
       u₂ - jetMatrix realR u₁ - finiteJetsOfVec (realR0 *ᵥ (realGamma1 *ᵥ (SignCertificate.gaussianParameters hα).coord)) - realB w₁ = 0) ↔
      (v.1 = (trueJetBlocks hα true).L ((trueJetBlocks hα true).r + (trueJetBlocks hα true).B v.2) ∧
       w.1 = (trueJetBlocks hα false).L ((trueJetBlocks hα false).r + (trueJetBlocks hα false).B w.2)) := by
    set e := SignCertificate.gaussianParameters hα
    set g1 := finiteJetsOfVec (realR0 *ᵥ (realGamma1 *ᵥ e.coord))
    set g2 := finiteJetsOfVec (realR0 *ᵥ (realGamma2 *ᵥ e.coord))
    set yf := finiteJetsOfVec (realYf *ᵥ e.coord)
    have hL_plus (x y : FiniteJets) :
        jetMatrix ((1 : Matrix (Fin 20) (Fin 20) ℝ) - realR) x = y ↔ x = realL true y := by
      constructor
      · rintro rfl; exact (DFunLike.congr_fun (realL_comp_left true) x).symm
      · rintro rfl; exact DFunLike.congr_fun (realL_comp_right true) y
    have hL_minus (x y : FiniteJets) :
        jetMatrix ((1 : Matrix (Fin 20) (Fin 20) ℝ) + realR) x = y ↔ x = realL false y := by
      constructor
      · rintro rfl; exact (DFunLike.congr_fun (realL_comp_left false) x).symm
      · rintro rfl; exact DFunLike.congr_fun (realL_comp_right false) y
    have hsum_diff (a b c d : FiniteJets) : (a = c ∧ b = d) ↔ (a + b = c + d ∧ a - b = c - d) := by
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        have ha : (2 : ℝ) • a = (2 : ℝ) • c := by
          calc (2 : ℝ) • a = (a + b) + (a - b) := by module
            _ = (c + d) + (c - d) := by rw [h1, h2]
            _ = (2 : ℝ) • c := by module
        have hb : (2 : ℝ) • b = (2 : ℝ) • d := by
          calc (2 : ℝ) • b = (a + b) - (a - b) := by module
            _ = (c + d) - (c - d) := by rw [h1, h2]
            _ = (2 : ℝ) • d := by module
        exact ⟨smul_right_injective FiniteJets (by norm_num : (2 : ℝ) ≠ 0) ha,
               smul_right_injective FiniteJets (by norm_num : (2 : ℝ) ≠ 0) hb⟩
    rw [hsum_diff]
    simp only [trueJetBlocks, ↓reduceIte, Bool.false_eq_true, ContinuousLinearMap.neg_apply]
    rw [← hL_plus, ← hL_minus]
    have hcs := comp_sum_eq hα
    have hcd := comp_sub_eq hα
    dsimp only at hcs hcd
    have h1_eq : (u₁ - jetMatrix realR u₂ - g2 - realB w₂) + (u₂ - jetMatrix realR u₁ - g1 - realB w₁) =
        yf + real_r hα + 0 ↔ jetMatrix ((1 : Matrix (Fin 20) (Fin 20) ℝ) - realR) v.1 = real_r hα + realB v.2 := by
      have hL : (u₁ - jetMatrix realR u₂ - g2 - realB w₂) + (u₂ - jetMatrix realR u₁ - g1 - realB w₁) =
          (yf + g2 + g1) + jetMatrix ((1 : Matrix (Fin 20) (Fin 20) ℝ) - realR) v.1 - g2 - g1 - realB v.2 := by
        have h1 : (yf + g2 + g1) + jetMatrix ((1 : Matrix (Fin 20) (Fin 20) ℝ) - realR) v.1 =
            u₁ + u₂ - jetMatrix realR u₁ - jetMatrix realR u₂ := by
          rw [← hcs, ← map_add, ← hu_sum, jetMatrix_one_sub_realR, map_add]; module
        have h2 : realB v.2 = realB w₁ + realB w₂ := by rw [← hw_sum, map_add]
        rw [h1, h2]; module
      rw [hL]
      constructor
      · intro h
        have h' := congrArg (· - yf + realB v.2) h
        calc jetMatrix (1 - realR) v.1 =
            ((yf + g2 + g1) + jetMatrix (1 - realR) v.1 - g2 - g1 - realB v.2) - yf + realB v.2 := by module
          _ = (yf + real_r hα + 0) - yf + realB v.2 := h'
          _ = real_r hα + realB v.2 := by module
      · intro h; rw [h]; module
    have h2_eq : (u₁ - jetMatrix realR u₂ - g2 - realB w₂) - (u₂ - jetMatrix realR u₁ - g1 - realB w₁) =
        yf + real_r hα - 0 ↔ jetMatrix ((1 : Matrix (Fin 20) (Fin 20) ℝ) + realR) w.1 = real_r hα + -(realB w.2) := by
      have hL : (u₁ - jetMatrix realR u₂ - g2 - realB w₂) - (u₂ - jetMatrix realR u₁ - g1 - realB w₁) =
          (yf + g2 - g1) + jetMatrix ((1 : Matrix (Fin 20) (Fin 20) ℝ) + realR) w.1 - g2 + g1 + realB w.2 := by
        have h1 : (yf + g2 - g1) + jetMatrix ((1 : Matrix (Fin 20) (Fin 20) ℝ) + realR) w.1 =
            u₁ - u₂ + jetMatrix realR u₁ - jetMatrix realR u₂ := by
          rw [← hcd, ← map_add, ← hu_sub, jetMatrix_one_add_realR, map_sub]; module
        have h2 : realB w.2 = realB w₁ - realB w₂ := by rw [← hw_sub, map_sub]
        rw [h1, h2]; module
      rw [hL]
      constructor
      · intro h
        have h' := congrArg (· - yf - realB w.2) h
        calc jetMatrix (1 + realR) w.1 =
            ((yf + g2 - g1) + jetMatrix (1 + realR) w.1 - g2 + g1 + realB w.2) - yf - realB w.2 := by module
          _ = (yf + real_r hα - 0) - yf - realB w.2 := h'
          _ = real_r hα + -(realB w.2) := by module
      · intro h; rw [h]; module
    exact and_congr h1_eq h2_eq
  -- Algebraic sum/difference equivalence for tail nodes
  have htail_iff :
      (w₁ + (realA_own u₁ + realA_own_c0) +
          (realC_opp u₂ + realC_opp_c0 + (minorantC2 : ℝ) • realC_v + realD w₂) = real_omT hα ∧
       w₂ + (realA_own u₂ + realA_own_c0) +
          (realC_opp u₁ + realC_opp_c0 + (minorantC1 : ℝ) • realC_v + realD w₁) = 0) ↔
      (v.2 = (trueJetBlocks hα true).s + (trueJetBlocks hα true).C v.1 + (trueJetBlocks hα true).D v.2 ∧
       w.2 = (trueJetBlocks hα false).s + (trueJetBlocks hα false).C w.1 + (trueJetBlocks hα false).D w.2) := by
    have hsum_diff (a b c d : TailJets) : (a = c ∧ b = d) ↔ (a + b = c + d ∧ a - b = c - d) := by
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        have ha : (2 : ℝ) • a = (2 : ℝ) • c := by
          calc (2 : ℝ) • a = (a + b) + (a - b) := by module
            _ = (c + d) + (c - d) := by rw [h1, h2]
            _ = (2 : ℝ) • c := by module
        have hb : (2 : ℝ) • b = (2 : ℝ) • d := by
          calc (2 : ℝ) • b = (a + b) - (a - b) := by module
            _ = (c + d) - (c - d) := by rw [h1, h2]
            _ = (2 : ℝ) • d := by module
        exact ⟨smul_right_injective TailJets (by norm_num : (2 : ℝ) ≠ 0) ha,
               smul_right_injective TailJets (by norm_num : (2 : ℝ) ≠ 0) hb⟩
    rw [hsum_diff]
    simp only [trueJetBlocks, real_s, ↓reduceIte, Bool.false_eq_true,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    have hCsum : ((minorantC2 : ℝ) + (minorantC1 : ℝ)) = 0 := by
      unfold minorantC1 minorantC2; push_cast; norm_num
    have hCsub : ((minorantC2 : ℝ) - (minorantC1 : ℝ)) = 12 / 1000 := by
      unfold minorantC1 minorantC2; push_cast; norm_num
    have h1_eq : (w₁ + (realA_own u₁ + realA_own_c0) +
          (realC_opp u₂ + realC_opp_c0 + (minorantC2 : ℝ) • realC_v + realD w₂)) +
        (w₂ + (realA_own u₂ + realA_own_c0) +
          (realC_opp u₁ + realC_opp_c0 + (minorantC1 : ℝ) • realC_v + realD w₁)) = real_omT hα + 0 ↔
        v.2 = real_omT hα - (realA_own (compA1 hα + compA2 hα) + (2 : ℝ) • realA_own_c0 +
          realC_opp (compA1 hα + compA2 hα) + (2 : ℝ) • realC_opp_c0) +
          -(realA_own v.1 + realC_opp v.1) + -(realD v.2) := by
      have hL : (w₁ + (realA_own u₁ + realA_own_c0) +
            (realC_opp u₂ + realC_opp_c0 + (minorantC2 : ℝ) • realC_v + realD w₂)) +
          (w₂ + (realA_own u₂ + realA_own_c0) +
            (realC_opp u₁ + realC_opp_c0 + (minorantC1 : ℝ) • realC_v + realD w₁)) =
          v.2 + realA_own (compA1 hα + compA2 hα) + realA_own v.1 + (2 : ℝ) • realA_own_c0 +
          realC_opp (compA1 hα + compA2 hα) + realC_opp v.1 + (2 : ℝ) • realC_opp_c0 + realD v.2 := by
        have hA : realA_own u₁ + realA_own u₂ = realA_own (compA1 hα + compA2 hα) + realA_own v.1 := by
          rw [← map_add, hu_sum, map_add]
        have hC : realC_opp u₂ + realC_opp u₁ = realC_opp (compA1 hα + compA2 hα) + realC_opp v.1 := by
          rw [add_comm, ← map_add, hu_sum, map_add]
        have hD : realD w₂ + realD w₁ = realD v.2 := by
          rw [add_comm, ← map_add, hw_sum]
        have hCv : (minorantC2 : ℝ) • realC_v + (minorantC1 : ℝ) • realC_v = 0 := by
          rw [← add_smul, hCsum, zero_smul]
        calc _ = (w₁ + w₂) + (realA_own u₁ + realA_own u₂) + (2 : ℝ) • realA_own_c0 +
              (realC_opp u₂ + realC_opp u₁) + (2 : ℝ) • realC_opp_c0 +
              ((minorantC2 : ℝ) • realC_v + (minorantC1 : ℝ) • realC_v) + (realD w₂ + realD w₁) := by module
          _ = _ := by rw [hw_sum, hA, hC, hCv, hD]; module
      rw [hL]
      constructor
      · intro h
        have h' := congrArg (· - (realA_own (compA1 hα + compA2 hα) + realA_own v.1 + (2 : ℝ) • realA_own_c0 +
          realC_opp (compA1 hα + compA2 hα) + realC_opp v.1 + (2 : ℝ) • realC_opp_c0 + realD v.2)) h
        calc v.2 = (v.2 + realA_own (compA1 hα + compA2 hα) + realA_own v.1 + (2 : ℝ) • realA_own_c0 +
              realC_opp (compA1 hα + compA2 hα) + realC_opp v.1 + (2 : ℝ) • realC_opp_c0 + realD v.2) -
            (realA_own (compA1 hα + compA2 hα) + realA_own v.1 + (2 : ℝ) • realA_own_c0 +
              realC_opp (compA1 hα + compA2 hα) + realC_opp v.1 + (2 : ℝ) • realC_opp_c0 + realD v.2) := by module
          _ = (real_omT hα + 0) - (realA_own (compA1 hα + compA2 hα) + realA_own v.1 + (2 : ℝ) • realA_own_c0 +
              realC_opp (compA1 hα + compA2 hα) + realC_opp v.1 + (2 : ℝ) • realC_opp_c0 + realD v.2) := h'
          _ = _ := by module
      · intro h
        have h' := congrArg (· + (realA_own (compA1 hα + compA2 hα) + realA_own v.1 + (2 : ℝ) • realA_own_c0 +
          realC_opp (compA1 hα + compA2 hα) + realC_opp v.1 + (2 : ℝ) • realC_opp_c0 + realD v.2)) h
        calc v.2 + realA_own (compA1 hα + compA2 hα) + realA_own v.1 + (2 : ℝ) • realA_own_c0 +
              realC_opp (compA1 hα + compA2 hα) + realC_opp v.1 + (2 : ℝ) • realC_opp_c0 + realD v.2 =
            v.2 + (realA_own (compA1 hα + compA2 hα) + realA_own v.1 + (2 : ℝ) • realA_own_c0 +
              realC_opp (compA1 hα + compA2 hα) + realC_opp v.1 + (2 : ℝ) • realC_opp_c0 + realD v.2) := by module
          _ = _ := h'
          _ = real_omT hα + 0 := by module
    have h2_eq : (w₁ + (realA_own u₁ + realA_own_c0) +
          (realC_opp u₂ + realC_opp_c0 + (minorantC2 : ℝ) • realC_v + realD w₂)) -
        (w₂ + (realA_own u₂ + realA_own_c0) +
          (realC_opp u₁ + realC_opp_c0 + (minorantC1 : ℝ) • realC_v + realD w₁)) = real_omT hα - 0 ↔
        w.2 = real_omT hα - (realA_own (compA1 hα - compA2 hα) - realC_opp (compA1 hα - compA2 hα) +
          ((12 : ℝ) / 1000) • realC_v) + -(realA_own w.1 - realC_opp w.1) + realD w.2 := by
      have hL : (w₁ + (realA_own u₁ + realA_own_c0) +
            (realC_opp u₂ + realC_opp_c0 + (minorantC2 : ℝ) • realC_v + realD w₂)) -
          (w₂ + (realA_own u₂ + realA_own_c0) +
            (realC_opp u₁ + realC_opp_c0 + (minorantC1 : ℝ) • realC_v + realD w₁)) =
          w.2 + realA_own (compA1 hα - compA2 hα) + realA_own w.1 -
          realC_opp (compA1 hα - compA2 hα) - realC_opp w.1 + ((12 : ℝ) / 1000) • realC_v - realD w.2 := by
        have hA : realA_own u₁ - realA_own u₂ = realA_own (compA1 hα - compA2 hα) + realA_own w.1 := by
          rw [← map_sub, hu_sub, map_add]
        have hC : realC_opp u₂ - realC_opp u₁ = -(realC_opp (compA1 hα - compA2 hα) + realC_opp w.1) := by
          rw [← map_sub, ← neg_sub u₁ u₂, map_neg, hu_sub, map_add]
        have hD : realD w₂ - realD w₁ = -(realD w.2) := by
          rw [← map_sub, ← neg_sub w₁ w₂, map_neg, hw_sub]
        have hCv : (minorantC2 : ℝ) • realC_v - (minorantC1 : ℝ) • realC_v = ((12 : ℝ) / 1000) • realC_v := by
          rw [← sub_smul, hCsub]
        calc _ = (w₁ - w₂) + (realA_own u₁ - realA_own u₂) + (realC_opp u₂ - realC_opp u₁) +
              ((minorantC2 : ℝ) • realC_v - (minorantC1 : ℝ) • realC_v) + (realD w₂ - realD w₁) := by module
          _ = _ := by rw [hw_sub, hA, hC, hCv, hD]; module
      rw [hL]
      constructor
      · intro h
        have h' := congrArg (· - (realA_own (compA1 hα - compA2 hα) + realA_own w.1 -
          realC_opp (compA1 hα - compA2 hα) - realC_opp w.1 + ((12 : ℝ) / 1000) • realC_v - realD w.2)) h
        calc w.2 = (w.2 + realA_own (compA1 hα - compA2 hα) + realA_own w.1 -
              realC_opp (compA1 hα - compA2 hα) - realC_opp w.1 + ((12 : ℝ) / 1000) • realC_v - realD w.2) -
            (realA_own (compA1 hα - compA2 hα) + realA_own w.1 -
              realC_opp (compA1 hα - compA2 hα) - realC_opp w.1 + ((12 : ℝ) / 1000) • realC_v - realD w.2) := by module
          _ = (real_omT hα - 0) - (realA_own (compA1 hα - compA2 hα) + realA_own w.1 -
              realC_opp (compA1 hα - compA2 hα) - realC_opp w.1 + ((12 : ℝ) / 1000) • realC_v - realD w.2) := h'
          _ = _ := by module
      · intro h
        have h' := congrArg (· + (realA_own (compA1 hα - compA2 hα) + realA_own w.1 -
          realC_opp (compA1 hα - compA2 hα) - realC_opp w.1 + ((12 : ℝ) / 1000) • realC_v - realD w.2)) h
        calc w.2 + realA_own (compA1 hα - compA2 hα) + realA_own w.1 -
              realC_opp (compA1 hα - compA2 hα) - realC_opp w.1 + ((12 : ℝ) / 1000) • realC_v - realD w.2 =
            w.2 + (realA_own (compA1 hα - compA2 hα) + realA_own w.1 -
              realC_opp (compA1 hα - compA2 hα) - realC_opp w.1 + ((12 : ℝ) / 1000) • realC_v - realD w.2) := by module
          _ = _ := h'
          _ = real_omT hα - 0 := by module
    exact and_congr h1_eq h2_eq
  rw [hfin_iff, htail_iff]
  unfold JetBlocks.Equations
  tauto

end Hyperu.Minorant

