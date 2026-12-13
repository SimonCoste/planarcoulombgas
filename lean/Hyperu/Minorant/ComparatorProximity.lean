module

public import Hyperu.Minorant.ProfileLipschitz
public import Hyperu.Minorant.AccuracyBudget
public import Hyperu.Minorant.CellPolynomialDischarge

@[expose] public section

/-!
# Comparator half-budget proximity.

For the zero-residual comparator the jets coincide with the finite approximation
`Ũ` whose degree-20 Taylor polynomials are `certifiedTᵢ`. The Taylor remainder
is enclosed by `trem`. Whenever `trem ≤ nodeBudget / 2` on ordinary cells, the
comparator satisfies `OrdinaryJetProximityHalf`.
-/

open Set
open Hyperu.Minorant.SignCertificate

namespace Hyperu.Minorant

/-- Taylor remainder of the comparator sits under half the node budget.

Note: the numerical check `2·trem.hi ≤ (scaled) nodeBudget` fails on the
certified cell table, so this half-budget split is not the discharge path.
Use `ProfileAccuracy.of_comparator_near_taylor` (full `nodeBudget` for the
jet-to-`q` gap with `q = jet`, Taylor gap in `|q-T| ≤ trem`, closed by
`cell_budget_lt`) instead. -/
def ComparatorTaylorHalf : Prop :=
  ∀ (m : ℕ) Y, (m, Y) ∈ cells → ordinaryCell m Y →
    upper (trem m Y) ≤ nodeBudget (cellStep m Y) / 2

/-- The comparator jets equal the finite approximation whose Taylor polynomials
are the certified ordinary rows. -/
def ComparatorJetEqTaylor {α : ℝ} (hα : 1 ≤ α) : Prop :=
  ∀ (m : ℕ) Y, (m, Y) ∈ cells → ordinaryCell m Y →
    ∀ y, Y.holds y → ∀ t ∈ Icc 0 1, y * t ≠ 0 →
      jetQuot (J1 comparatorPair) m (m + y * t) =
        certifiedT1 (minorantZ α hα) m Y (gaussianParameters hα) t ∧
      jetQuot (J2 comparatorPair) m (m + y * t) =
        certifiedT2 m Y (gaussianParameters hα) t

/-- Exact comparator-Taylor agreement yields half-proximity for free. -/
theorem OrdinaryJetProximityHalf.of_exact {α : ℝ} {hα : 1 ≤ α}
    (hexact : ComparatorJetEqTaylor hα)
    (hnn : ∀ (m : ℕ) Y, (m, Y) ∈ cells → 0 ≤ nodeBudget (cellStep m Y)) :
    OrdinaryJetProximityHalf hα comparatorPair := by
  intro m Y hrow hord y hy t ht hv0
  obtain ⟨h1, h2⟩ := hexact m Y hrow hord y hy t ht hv0
  have hbud : 0 ≤ nodeBudget (cellStep m Y) / 2 :=
    div_nonneg (hnn m Y hrow) (by norm_num)
  constructor
  · rw [h1]; simpa [abs_zero] using hbud
  · rw [h2]; simpa [abs_zero] using hbud

/-- Taylor remainder bound: comparator jets within `trem` of the certified
polynomials. -/
def ComparatorJetNearTaylor {α : ℝ} (hα : 1 ≤ α) : Prop :=
  ∀ (m : ℕ) Y, (m, Y) ∈ cells → ordinaryCell m Y →
    ∀ y, Y.holds y → ∀ t ∈ Icc 0 1, y * t ≠ 0 →
      |jetQuot (J1 comparatorPair) m (m + y * t) -
          certifiedT1 (minorantZ α hα) m Y (gaussianParameters hα) t| ≤
        upper (trem m Y) ∧
      |jetQuot (J2 comparatorPair) m (m + y * t) -
          certifiedT2 m Y (gaussianParameters hα) t| ≤
        upper (trem m Y)

/-- Near-Taylor plus half-budget remainder yields half-proximity. -/
theorem OrdinaryJetProximityHalf.of_near_taylor {α : ℝ} {hα : 1 ≤ α}
    (hnear : ComparatorJetNearTaylor hα)
    (hhalf : ComparatorTaylorHalf) :
    OrdinaryJetProximityHalf hα comparatorPair := by
  intro m Y hrow hord y hy t ht hv0
  obtain ⟨h1, h2⟩ := hnear m Y hrow hord y hy t ht hv0
  have hbud := hhalf m Y hrow hord
  exact ⟨h1.trans hbud, h2.trans hbud⟩

/-- Residual modulus from a uniform Lipschitz constant of jet quotients. -/
def JetQuotientLipschitz {α : ℝ} (_hα : 1 ≤ α) : Prop :=
  ∃ L₁ L₂ : ℝ, 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
    (∀ (v w : FiniteJets × TailJets), schurResidualBound v w →
      ∀ (m : ℕ) Y, (m, Y) ∈ cells → ordinaryCell m Y →
        ∀ y, Y.holds y → ∀ t ∈ Icc 0 1, y * t ≠ 0 →
          |jetQuot (J1 (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)) m
                (m + y * t) -
              jetQuot (J1 comparatorPair) m (m + y * t)| ≤
            L₁ * (1 / 10 ^ 5 + 3 / 10 ^ 9) ∧
          |jetQuot (J2 (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)) m
                (m + y * t) -
              jetQuot (J2 comparatorPair) m (m + y * t)| ≤
            L₂ * (1 / 10 ^ 5 + 3 / 10 ^ 9)) ∧
    (∀ (m : ℕ) Y, (m, Y) ∈ cells → ordinaryCell m Y →
      L₁ * (1 / 10 ^ 5 + 3 / 10 ^ 9) ≤ nodeBudget (cellStep m Y) / 2 ∧
      L₂ * (1 / 10 ^ 5 + 3 / 10 ^ 9) ≤ nodeBudget (cellStep m Y) / 2)

theorem OrdinaryProximityModulus.of_lipschitz {α : ℝ} {hα : 1 ≤ α}
    (hlip : JetQuotientLipschitz hα) :
    OrdinaryProximityModulus hα := by
  obtain ⟨L₁, L₂, _, _, hball, hbud⟩ := hlip
  intro v w hv m Y hrow hord y hy t ht hv0
  obtain ⟨d1, d2⟩ := hball v w hv m Y hrow hord y hy t ht hv0
  obtain ⟨b1, b2⟩ := hbud m Y hrow hord
  exact ⟨d1.trans b1, d2.trans b2⟩

/-- Ordinary ball from comparator near-Taylor, half remainder, and Lipschitz. -/
theorem OrdinaryJetProximityBall.of_near_taylor_lipschitz {α : ℝ} {hα : 1 ≤ α}
    (hnear : ComparatorJetNearTaylor hα)
    (hhalf : ComparatorTaylorHalf)
    (hlip : JetQuotientLipschitz hα) :
    OrdinaryJetProximityBall hα :=
  OrdinaryJetProximityBall.of_modulus
    (OrdinaryJetProximityHalf.of_near_taylor hnear hhalf)
    (OrdinaryProximityModulus.of_lipschitz hlip)

private lemma foldl_encMax_hi_nonneg_list (start : Enclosure) (hs : 0 ≤ start.hi)
    (xs : List Enclosure) :
    0 ≤ (xs.foldl encMax start).hi := by
  induction xs generalizing start with
  | nil => simpa
  | cons _ _ ih => exact ih _ (encMax_hi_nonneg start _ hs)

private lemma mul_hi_nonneg_of_hi' {a b : Enclosure} (ha : 0 ≤ a.hi) (hb : 0 ≤ b.hi) :
    0 ≤ (a.mul b).hi := by
  have hcm : 0 ≤ Enclosure.cornerMax a b := by
    unfold Enclosure.cornerMax
    exact le_trans (mul_nonneg ha hb) (le_trans (le_max_right _ _) (le_max_right _ _))
  exact le_trans (Int.ediv_nonneg hcm scale_pos.le) (Enclosure.floor_le_ceil (n := Enclosure.cornerMax a b) scale_pos)

private lemma valL_hi_nonneg (s0 : Enclosure) : 0 ≤ (valL s0).hi := by
  unfold valL dotMAbs
  have h0 : 0 ≤ (Enclosure.ofInt 0).hi := by simp [Enclosure.ofInt]
  have h1 := foldl_encMax_hi_nonneg_list (Enclosure.ofInt 0) h0 (mAbsCols.map (dotCol ((List.range 16).map fun j => curvRowA s0 j)))
  have h2 := foldl_encMax_hi_nonneg_list (Enclosure.ofInt 0) h0 (mAbsCols.map (dotCol ((List.range 16).map fun j => curvRowB s0 j)))
  exact mul_hi_nonneg_of_hi' (add_nonneg h1 h2) (by decide)

private lemma nodeBudget_cellStep_nonneg {m : ℕ} {Y : Enclosure}
    (_hrow : (m, Y) ∈ cells) :
    0 ≤ nodeBudget (cellStep m Y) := by
  have hstep : cellStep m Y = 0 ∨ cellStep m Y = 1 ∨ cellStep m Y = 2 := by
    unfold cellStep; split_ifs <;> simp
  have hhi : ∀ i : ℕ, i ≤ 2 → 0 ≤ (valL (threshold i)).hi ∧
      0 ≤ (valT (threshold i)).hi := by
    intro i hi
    refine ⟨valL_hi_nonneg _, ?_⟩
    interval_cases i <;> decide +kernel
  rcases hstep with h | h | h
  · have ⟨hL, hT⟩ := hhi 0 (by decide)
    unfold nodeBudget finiteCurv tailCurv upper
    rw [h]
    exact add_nonneg (div_nonneg (div_nonneg (by exact_mod_cast hL)
      (by exact_mod_cast scale_pos.le)) (by positivity))
      (div_nonneg (mul_nonneg (by norm_num)
        (div_nonneg (by exact_mod_cast hT) (by exact_mod_cast scale_pos.le)))
        (by positivity))
  · have ⟨hL, hT⟩ := hhi 1 (by decide)
    unfold nodeBudget finiteCurv tailCurv upper
    rw [h]
    exact add_nonneg (div_nonneg (div_nonneg (by exact_mod_cast hL)
      (by exact_mod_cast scale_pos.le)) (by positivity))
      (div_nonneg (mul_nonneg (by norm_num)
        (div_nonneg (by exact_mod_cast hT) (by exact_mod_cast scale_pos.le)))
        (by positivity))
  · have ⟨hL, hT⟩ := hhi 2 (by decide)
    unfold nodeBudget finiteCurv tailCurv upper
    rw [h]
    exact add_nonneg (div_nonneg (div_nonneg (by exact_mod_cast hL)
      (by exact_mod_cast scale_pos.le)) (by positivity))
      (div_nonneg (mul_nonneg (by norm_num)
        (div_nonneg (by exact_mod_cast hT) (by exact_mod_cast scale_pos.le)))
        (by positivity))

/-- Comparator cell envelope: take the intermediate jet value as `q`, so the
Taylor gap sits entirely in `|q - T| ≤ trem`. -/
theorem CellEnvelopeHypotheses.of_comparator_near_taylor {α : ℝ} {hα : 1 ≤ α}
    (hnear : ComparatorJetNearTaylor hα)
    (hexc : ExceptionalCellResidual hα comparatorPair) :
    CellEnvelopeHypotheses hα comparatorPair := by
  intro m Y hrow y hy t ht hv
  by_cases hord : ordinaryCell m Y
  · obtain ⟨h1, h2⟩ := hnear m Y hrow hord y hy t ht hv
    let T₁ := certifiedT1 (minorantZ α hα) m Y (gaussianParameters hα) t
    let T₂ := certifiedT2 m Y (gaussianParameters hα) t
    let q₁ := jetQuot (J1 comparatorPair) m (m + y * t)
    let q₂ := jetQuot (J2 comparatorPair) m (m + y * t)
    refine ⟨T₁, T₂, q₁, q₂, CellPolynomials.of_ordinary _ _ _ _ _ hord, ?_, ?_, ?_, ?_⟩
    · simpa [q₁, abs_zero] using nodeBudget_cellStep_nonneg hrow
    · simpa [q₂, abs_zero] using nodeBudget_cellStep_nonneg hrow
    · simpa [q₁] using h1
    · simpa [q₂] using h2
  · have hm : m = 1 := by
      have hall : cells.all (fun r =>
          match ordTgt1 r.1 (ySignZ r.2) with
          | none => decide (r.1 = 1)
          | some _ => true) = true := by decide +kernel
      have htable := List.all_eq_true.mp hall (m, Y) hrow
      cases hcase : ordTgt1 m (ySignZ Y) with
      | some _ => exact (hord (by simp [ordinaryCell, hcase])).elim
      | none => simpa [hcase, decide_eq_true_eq] using htable
    subst hm
    simpa using hexc Y hrow hord y hy t ht hv

/-- Profile accuracy for the comparator from near-Taylor, exceptional residual,
and exterior curvature. -/
theorem ProfileAccuracy.of_comparator_near_taylor {α : ℝ} {hα : 1 ≤ α}
    (hnear : ComparatorJetNearTaylor hα)
    (hexc : ExceptionalCellResidual hα comparatorPair)
    (ext : ExteriorCurvature comparatorPair (minorantZ α hα)) :
    ProfileAccuracy hα comparatorPair :=
  ProfileAccuracy.of_cell_and_exterior
    (CellEnvelopeHypotheses.of_comparator_near_taylor hnear hexc) ext

end Hyperu.Minorant
