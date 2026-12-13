module

public import Hyperu.Minorant.JetMatrix
public import Hyperu.Minorant.Ansatz
public import Hyperu.Minorant.ExactPair
public import Hyperu.Minorant.FiniteJets
public import Hyperu.Minorant.Schur
public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section

/-!
# Schur complement bounds for the node system.

Numeric margins from Lemma~\ref{lem:cert} and Proposition~\ref{prop:infinite}.
The resolvent ceilings `16.16` and `3.89` imply `N_+ < 17` and `N_- < 5`.
-/

open scoped BigOperators

namespace Hyperu.Minorant

lemma resolventNeumannPlus : (1616 : ℝ) / 100 < (17 : ℝ) := by norm_num

lemma resolventNeumannMinus : (389 : ℝ) / 100 < (5 : ℝ) := by norm_num

noncomputable def schurDelta : ℝ := 3 / 10 ^ 8

noncomputable def schurBeta : ℝ := 3 / 10 ^ 10

noncomputable def schurB : ℝ := 340

theorem schur_plus_margin :
    schurDelta + schurB * schurBeta * (17 : ℝ) < (2 : ℝ) / 10 ^ 6 := by
  unfold schurDelta schurBeta schurB
  norm_num

theorem schur_plus_lt_one :
    schurDelta + schurB * schurBeta * (17 : ℝ) < 1 := by
  have h := schur_plus_margin
  linarith [show (0 : ℝ) < 1 - (2 : ℝ) / 10 ^ 6 from by norm_num]

theorem schur_minus_margin :
    schurDelta + schurB * schurBeta * (5 : ℝ) < (2 : ℝ) / 10 ^ 6 := by
  unfold schurDelta schurBeta schurB
  norm_num

theorem schur_minus_lt_one :
    schurDelta + schurB * schurBeta * (5 : ℝ) < 1 := by
  have h := schur_minus_margin
  linarith [show (0 : ℝ) < 1 - (2 : ℝ) / 10 ^ 6 from by norm_num]

/-- Schur complement margin for the `ε = +` branch (`N_+ < 17`). -/
theorem schur_plus_neumann : schurDelta + schurB * schurBeta * (17 : ℝ) < 1 :=
  schur_plus_lt_one

/-- Schur complement margin for the `ε = -` branch (`N_- < 5`). -/
theorem schur_minus_neumann : schurDelta + schurB * schurBeta * (5 : ℝ) < 1 :=
  schur_minus_lt_one

/-- Certified tail coefficient bound from \eqref{eq:appB-inferr}. -/
theorem interp_w_bound_cert : (3 : ℝ) / 10 ^ 9 < (10 : ℝ)⁻¹ ^ 5 := by norm_num

/-- Certified finite-node error from \eqref{eq:appB-inferr}. -/
theorem interp_u_bound_cert : (10 : ℝ) / 10 ^ 5 < (10 : ℝ)⁻¹ ^ 3 := by norm_num

open scoped lp ENNReal

abbrev FiniteJets := ℓ¹(minorantNodes × Bool, ℝ)
abbrev TailJets := ℓ¹(minorantTail × Bool, ℝ)

/-- Data in one signed system for the residual about `(Aᵢ e, 0)`.
The signs have already been included in the three off-diagonal/tail maps. -/
structure JetBlocks where
  L : FiniteJets →L[ℝ] FiniteJets
  B : TailJets →L[ℝ] FiniteJets
  C : FiniteJets →L[ℝ] TailJets
  D : TailJets →L[ℝ] TailJets
  r : FiniteJets
  s : TailJets

def JetBlocks.Equations (K : JetBlocks) (v : FiniteJets × TailJets) : Prop :=
  v.1 = K.L (K.r + K.B v.2) ∧ v.2 = K.s + K.C v.1 + K.D v.2

noncomputable def branchN (plus : Bool) : ℝ := if plus then 17 else 5
noncomputable def finiteResidual : ℝ := 82 / 10 ^ 9
noncomputable def tailResidual (plus : Bool) : ℝ :=
  1 / 10 ^ 26 + 6 * schurBeta + if plus then 0 else (12 / 1000) * (13 / 10 ^ 8)

/-- The operator bounds to be obtained from the jet and interval enclosures.
In particular these are norms of the real operators, not bounds on printed integers. -/
structure JetBlocks.Bounds (K : JetBlocks) (plus : Bool) : Prop where
  finite_inv : ‖K.L‖ ≤ branchN plus
  finite_tail : ‖K.B‖ ≤ schurB
  tail_finite : ‖K.C‖ ≤ schurBeta
  tail_self : ‖K.D‖ ≤ schurDelta
  finite_rhs : ‖K.r‖ ≤ finiteResidual
  tail_rhs : ‖K.s‖ ≤ tailResidual plus

/-- In the `+` branch the finite matrix is `I - R`; in the `-` branch it is
`I + R`. Membership of its entries in the indicated certificate box supplies
the inverse and its norm bound, not just invertibility of a sampled matrix. -/
def shiftedBox (plus : Bool) :=
  if plus then resolventPack.minusA else resolventPack.plusA

theorem finite_resolvent_of_entries (plus : Bool) {A : Matrix (Fin 20) (Fin 20) ℝ}
    (ha : entryIn (shiftedBox plus) A) :
    ∃ L : FiniteJets →L[ℝ] FiniteJets,
      (jetMatrix A).comp L = 1 ∧ L.comp (jetMatrix A) = 1 ∧ ‖L‖ ≤ branchN plus := by
  cases plus
  · obtain ⟨L,h₁,h₂,h⟩ := jetMatrix_plus_resolvent ha
    exact ⟨L,h₁,h₂,h.le.trans resolventNeumannMinus.le⟩
  · obtain ⟨L,h₁,h₂,h⟩ := jetMatrix_minus_resolvent ha
    exact ⟨L,h₁,h₂,h.le.trans resolventNeumannPlus.le⟩

theorem prop_infinite_of_blocks (K : JetBlocks) (plus : Bool) (h : K.Bounds plus) :
    ∃! v, K.Equations v := by
  have hcontract : ‖K.D‖ + ‖K.C‖ * (‖K.L‖ * ‖K.B‖) < 1 := by
    calc
      ‖K.D‖ + ‖K.C‖ * (‖K.L‖ * ‖K.B‖) ≤ schurDelta + schurBeta * (branchN plus * schurB) := by
        exact add_le_add h.tail_self (mul_le_mul h.tail_finite
          (mul_le_mul h.finite_inv h.finite_tail (norm_nonneg _) ((norm_nonneg _).trans h.finite_inv))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans h.tail_finite))
      _ < 1 := by cases plus <;> norm_num [branchN, schurDelta, schurBeta, schurB]
  simpa only [JetBlocks.Equations] using
    schur_unique K.L K.B K.C K.D hcontract K.r K.s

/-- Solve the signed system before multiplication by the finite inverse. Only
the three coupling bounds are needed for uniqueness (the forcing is arbitrary).
The small bounds on the forcing are needed separately for the error estimates. -/
theorem solve_enclosed_jets (plus : Bool) {A : Matrix (Fin 20) (Fin 20) ℝ}
    (ha : entryIn (shiftedBox plus) A) (B : TailJets →L[ℝ] FiniteJets)
    (C : FiniteJets →L[ℝ] TailJets) (D : TailJets →L[ℝ] TailJets)
    (hb : ‖B‖ ≤ schurB) (hc : ‖C‖ ≤ schurBeta) (hd : ‖D‖ ≤ schurDelta)
    (r : FiniteJets) (s : TailJets) :
    ∃! v : FiniteJets × TailJets,
      jetMatrix A v.1 = r + B v.2 ∧ v.2 = s + C v.1 + D v.2 := by
  obtain ⟨L,hAL,hLA,hL⟩ := finite_resolvent_of_entries plus ha
  have hg : ‖D‖ + ‖C‖ * (‖L‖ * ‖B‖) < 1 := by
    apply lt_of_le_of_lt (add_le_add hd (mul_le_mul hc
      (mul_le_mul hL hb (norm_nonneg _) ((norm_nonneg _).trans hL))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans hc)))
    cases plus <;> norm_num [branchN,schurBeta,schurB,schurDelta]
  have hjet (x y : FiniteJets) : jetMatrix A x = y ↔ x = L y := by
    constructor
    · rintro rfl
      exact (DFunLike.congr_fun hLA x).symm
    · rintro rfl
      exact DFunLike.congr_fun hAL y
  simpa only [hjet] using schur_unique L B C D hg r s

theorem prop_infinite_branch_error (K : JetBlocks) (plus : Bool) (h : K.Bounds plus)
    {v : FiniteJets × TailJets} (hv : K.Equations v) :
    ‖v.1‖ < (if plus then (118 : ℝ) / 10 ^ 7 else 613 / 10 ^ 8) ∧
    ‖v.2‖ < (if plus then (181 : ℝ) / 10 ^ 11 else 337 / 10 ^ 11) := by
  have hg : schurDelta + schurBeta * branchN plus * schurB < 1 := by
    cases plus <;> norm_num [branchN, schurDelta, schurBeta, schurB]
  obtain ⟨hw, hu⟩ := schur_error K.L K.B K.C K.D hv.1 hv.2 h.finite_inv h.finite_tail
    h.tail_finite h.tail_self h.finite_rhs h.tail_rhs hg
  constructor
  · refine hu.trans_lt ?_
    cases plus <;> norm_num [branchN, tailResidual, finiteResidual, schurDelta, schurBeta, schurB]
  · refine hw.trans_lt ?_
    cases plus <;> norm_num [branchN, tailResidual, finiteResidual, schurDelta, schurBeta, schurB]

/-- Returning from signed coordinates bounds both physical coefficient lists. -/
theorem prop_infinite_errors (P M : JetBlocks) (hp : P.Bounds true) (hm : M.Bounds false)
    {v w : FiniteJets × TailJets} (hv : P.Equations v) (hw : M.Equations w) :
    ∀ ε : ℝ, |ε| = 1 →
      ‖(1 / 2 : ℝ) • (v.1 + ε • w.1)‖ < 1 / 10 ^ 5 ∧
      ‖(1 / 2 : ℝ) • (v.2 + ε • w.2)‖ < 3 / 10 ^ 9 := by
  intro ε hε
  have h₁ := prop_infinite_branch_error _ _ hp hv
  have h₂ := prop_infinite_branch_error _ _ hm hw
  simp only [↓reduceIte, Bool.false_eq_true] at h₁ h₂
  have havg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
      ‖(1 / 2 : ℝ) • (x + ε • y)‖ ≤ (‖x‖ + ‖y‖) / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have h' := norm_add_le x (ε • y)
    rw [norm_smul, Real.norm_eq_abs, hε, one_mul] at h'
    linarith
  constructor
  · linarith [havg v.1 w.1, h₁.1, h₂.1]
  · linarith [havg v.2 w.2, h₁.2, h₂.2]

/-- Convert the two Banach-coordinate lists back to the coefficients of (Ui).
The `Bool` index distinguishes values (`false`) from slopes (`true`); it does
not truncate the tail. -/
lemma summable_lp_tail_factor (w : TailJets) (b : Bool) :
    Summable (fun i : minorantTail => |w (i, b)|) := by
  have hw : Summable (fun i => |w i|) := by
    simpa [Real.norm_eq_abs] using w.property.summable (by norm_num : 0 < (1 : ENNReal).toReal)
  exact hw.comp_injective (fun _ _ h => congrArg Prod.fst h)

noncomputable def jetsToNodes (u : FiniteJets) (w : TailJets) : NodeList :=
  ⟨fun i => u (i, false), fun i => u (i, true), fun i => w (i, false), fun i => w (i, true),
    summable_lp_tail_factor w false, summable_lp_tail_factor w true⟩

/-- `a₁` and `a₂` are the two finite comparators `(Aᵢ e)_f`; `v` and `w`
are the signed residuals. -/
noncomputable def restoreNodes (a₁ a₂ : FiniteJets) (v w : FiniteJets × TailJets) :
    CoefficientPair :=
  (jetsToNodes (a₁ + (1/2 : ℝ) • (v.1 + w.1)) ((1/2 : ℝ) • (v.2 + w.2)),
   jetsToNodes (a₂ + (1/2 : ℝ) • (v.1 - w.1)) ((1/2 : ℝ) • (v.2 - w.2)))

/-- Exact interpolation **given the identification with the two signed block
systems**. For the concrete Fourier columns this identification and their real
operator bounds must be proved; no certificate boolean implies them by itself. -/
theorem prop_infinite_of_jet_equations (z : ℝ) (P M : JetBlocks) (a₁ a₂ : FiniteJets)
    (hP : P.Bounds true) (hM : M.Bounds false)
    (jets : ∀ v w, MatchesJets (restoreNodes a₁ a₂ v w) z ↔ P.Equations v ∧ M.Equations w) :
    ∃! q : (FiniteJets × TailJets) × (FiniteJets × TailJets),
      MatchesJets (restoreNodes a₁ a₂ q.1 q.2) z := by
  obtain ⟨v, hv, huv⟩ := prop_infinite_of_blocks P true hP
  obtain ⟨w, hw, huw⟩ := prop_infinite_of_blocks M false hM
  refine ⟨(v,w), (jets v w).mpr ⟨hv,hw⟩, ?_⟩
  rintro ⟨u,t⟩ h
  obtain ⟨hu,ht⟩ := (jets u t).mp h
  exact Prod.ext (huv u hu) (huw t ht)

/-- Recover the two ℓ¹ vectors from *any* admissible pole list, including
lists not originally constructed by `restoreNodes`. -/
noncomputable def nodeVectors (p : NodeList) : FiniteJets × TailJets := by
  let u (i : minorantNodes × Bool) := if i.2 then p.d i.1 else p.c i.1
  let w (i : minorantTail × Bool) := if i.2 then p.b i.1 else p.a i.1
  refine (⟨u, Memℓp.all _⟩, ⟨w, memℓp_gen ?_⟩)
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  apply (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simpa [tsum_fintype, Fintype.sum_bool, w] using p.sum_b.add p.sum_a

@[simp] theorem jetsToNodes_vectors (p : NodeList) :
    jetsToNodes (nodeVectors p).1 (nodeVectors p).2 = p := by cases p; rfl

@[simp] theorem nodeVectors_jetsToNodes (u : FiniteJets) (w : TailJets) :
    nodeVectors (jetsToNodes u w) = (u,w) := by
  apply Prod.ext <;> apply lp.ext <;> funext ⟨i,b⟩ <;> cases b <;> rfl

theorem restoreNodes_surjective (a₁ a₂ : FiniteJets) :
    Function.Surjective (fun q : (FiniteJets × TailJets) × (FiniteJets × TailJets) =>
      restoreNodes a₁ a₂ q.1 q.2) := by
  rintro ⟨p,t⟩
  obtain ⟨u,x,hu⟩ : ∃ u x, jetsToNodes u x = p :=
    ⟨_,_,jetsToNodes_vectors p⟩
  obtain ⟨v,y,hv⟩ : ∃ v y, jetsToNodes v y = t :=
    ⟨_,_,jetsToNodes_vectors t⟩
  refine ⟨(((u-a₁)+(v-a₂), x+y), ((u-a₁)-(v-a₂), x-y)), ?_⟩
  rw [← hu, ← hv]
  apply Prod.ext <;> apply congrArg₂ jetsToNodes <;> module

/-- In the original coefficient lists: exact jets, uniqueness among *all*
summable lists, and the four quantitative estimates. The assumptions are
the identification and estimates for the concrete signed node operators. -/
theorem prop_infinite (z : ℝ) (P M : JetBlocks) (a₁ a₂ : FiniteJets)
    (hP : P.Bounds true) (hM : M.Bounds false)
    (jets : ∀ v w, MatchesJets (restoreNodes a₁ a₂ v w) z ↔ P.Equations v ∧ M.Equations w) :
    ∃ p : CoefficientPair, MatchesJets p z ∧ (∀ t, MatchesJets t z → t = p) ∧
      ‖(nodeVectors p.1).1 - a₁‖ < 1 / 10^5 ∧ ‖(nodeVectors p.1).2‖ < 3 / 10^9 ∧
      ‖(nodeVectors p.2).1 - a₂‖ < 1 / 10^5 ∧ ‖(nodeVectors p.2).2‖ < 3 / 10^9 := by
  obtain ⟨⟨v,w⟩,hj,hu⟩ := prop_infinite_of_jet_equations z P M a₁ a₂ hP hM jets
  obtain ⟨hv,hw⟩ := (jets v w).mp hj
  have h := prop_infinite_errors P M hP hM hv hw
  refine ⟨_,hj,?_,?_⟩
  · intro t ht
    obtain ⟨q,rfl⟩ := restoreNodes_surjective a₁ a₂ t
    rw [hu q ht]
  · simp only [restoreNodes, nodeVectors_jetsToNodes, add_sub_cancel_left]
    simpa [sub_eq_add_neg] using
      And.intro (h 1 (by norm_num)).1 (And.intro (h 1 (by norm_num)).2 (h (-1) (by norm_num)))

end Hyperu.Minorant