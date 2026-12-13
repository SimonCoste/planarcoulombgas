module

public import Hyperu.Minorant.CellComparison
public import Hyperu.Minorant.ProfileInterface

@[expose] public section

/-!
# Discharge of certified cell polynomials from enclosure endpoints.

The Bernstein rows of `buildT1T2` enclose power coefficients. Picking the lower
endpoint of each enclosure yields a real coefficient list for which
`CellPolynomials` holds on every ordinary cell. The exceptional cell and the
jet-proximity budgets `|jetQuot (Jᵢ p) - Tᵢ| ≤ nodeBudget` remain as the
analytic residual for profile accuracy.
-/

open scoped BigOperators
open Set Hyperu.Minorant.Enclosure

namespace Hyperu.Minorant
namespace SignCertificate

/-- Lower-endpoint coefficient of one Bernstein power row. -/
noncomputable def pickedRow (row : List Enclosure) : Fin 8 → ℝ :=
  fun j => ((row.getD j.val (ofInt 0)).lo : ℝ) / scale

theorem RowHolds_picked (row : List Enclosure) : RowHolds row (pickedRow row) := by
  intro j
  refine ⟨le_rfl, ?_⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast (row.getD j.val (ofInt 0)).lo_le_hi)
    (by exact_mod_cast scale_pos.le)

/-- Lower-endpoint power coefficients through degree `d`. -/
noncomputable def pickedPowers (rows : List (List Enclosure)) (_d : ℕ) : ℕ → Fin 8 → ℝ :=
  fun r => pickedRow (rows.getD r [])

theorem PowersHold_picked (rows : List (List Enclosure)) (d : ℕ) :
    PowersHold rows d (pickedPowers rows d) :=
  fun _r _hr => RowHolds_picked _

/-- Bernstein evaluation of the picked lower endpoints. -/
noncomputable def pickedPolyValue (rows : List (List Enclosure)) (d : ℕ)
    (e : Parameters) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (d + 1), t ^ r * rowValue e (pickedPowers rows d r)

theorem CellValue_picked (rows : List (List Enclosure)) (d : ℕ)
    (e : Parameters) (t : ℝ) :
    CellValue rows d e t (pickedPolyValue rows d e t) :=
  ⟨pickedPowers rows d, PowersHold_picked rows d, rfl⟩

/-- Side-two polynomial value from the certified `T₂` rows. -/
noncomputable def certifiedT2 (m : ℕ) (Y : Enclosure) (e : Parameters) (t : ℝ) : ℝ :=
  pickedPolyValue (buildT1T2 m Y).2 20 e t

/-- Ordinary side-one: `ordinaryFloor - T₁` equals the patched Bernstein value. -/
noncomputable def certifiedSide1Value (m : ℕ) (Y : Enclosure) (e : Parameters) (t : ℝ) : ℝ :=
  pickedPolyValue (patchNegT1 m (ySignZ Y) (negRows (buildT1T2 m Y).1)) 20 e t

noncomputable def certifiedT1 (z : ℝ) (m : ℕ) (Y : Enclosure) (e : Parameters) (t : ℝ) : ℝ :=
  ordinaryFloor z m - certifiedSide1Value m Y e t

/-- Cells on which the ordinary `CellPolynomials` constructor applies. -/
def ordinaryCell (m : ℕ) (Y : Enclosure) : Prop :=
  (ordTgt1 m (ySignZ Y)).isSome

/-- On every ordinary cell the certified Bernstein rows supply `CellPolynomials`. -/
theorem CellPolynomials.of_ordinary (e : Parameters) (z : ℝ) (m : ℕ) (Y : Enclosure)
    (t : ℝ) (htgt : ordinaryCell m Y) :
    CellPolynomials e z m Y t (certifiedT1 z m Y e t) (certifiedT2 m Y e t) where
  side₂ := by simpa [certifiedT2] using CellValue_picked (buildT1T2 m Y).2 20 e t
  side₁ := by
    dsimp [ordinaryCell] at htgt
    cases hcase : ordTgt1 m (ySignZ Y) with
    | none =>
      simp [hcase, Option.isSome] at htgt
    | some _ =>
      have hval := CellValue_picked
        (patchNegT1 m (ySignZ Y) (negRows (buildT1T2 m Y).1)) 20 e t
      simpa [hcase, certifiedT1, certifiedSide1Value, sub_sub_cancel] using hval

private lemma mul_hi_nonneg_of_hi {a b : Enclosure} (ha : 0 ≤ a.hi) (hb : 0 ≤ b.hi) :
    0 ≤ (a.mul b).hi := by
  have hcm : 0 ≤ cornerMax a b := by
    unfold cornerMax
    exact le_trans (mul_nonneg ha hb) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hdiv : 0 ≤ cornerMax a b / scale := Int.ediv_nonneg hcm scale_pos.le
  exact le_trans hdiv (floor_le_ceil (n := cornerMax a b) scale_pos)

private lemma eMy_hi_nonneg (k yAbs : Enclosure) (m : ℕ) (sAbs : List (List Enclosure)) :
    0 ≤ (eMy k yAbs m sAbs).hi := by
  unfold eMy
  have h0 : 0 ≤ (ofInt 0).hi := by simp [ofInt]
  exact add_nonneg (foldl_encMax_hi_nonneg _ h0 _ _) (foldl_encMax_hi_nonneg _ h0 _ _)

private lemma trem_hi_nonneg (m : ℕ) (y : Enclosure) : 0 ≤ (trem m y).hi := by
  unfold trem
  have h3 : 0 ≤ (ofInt 3).hi := by simp [ofInt, scale]
  have h6 : 0 ≤ (ofRat 6 1000 (by decide)).hi := by decide
  exact add_nonneg
    (mul_hi_nonneg_of_hi h3 (eMy_hi_nonneg _ _ _ _))
    (mul_hi_nonneg_of_hi h6 (eMy_hi_nonneg _ _ _ _))

theorem trem_hi_nonneg_on_cells :
    (cells.all fun r => decide (0 ≤ (trem r.1 r.2).hi)) = true := by
  rw [List.all_eq_true]
  intro r _
  simp [trem_hi_nonneg]

theorem trem_upper_nonneg {m : ℕ} {Y : Enclosure} (hrow : (m, Y) ∈ cells) :
    0 ≤ upper (trem m Y) := by
  have hlist := List.all_eq_true.mp trem_hi_nonneg_on_cells
  have hdec := hlist (m, Y) hrow
  have hhi : 0 ≤ (trem m Y).hi := by simpa [decide_eq_true_eq] using hdec
  exact div_nonneg (by exact_mod_cast hhi) (by exact_mod_cast scale_pos.le)

end SignCertificate

open SignCertificate

/-- Jet-proximity hypothesis relative to the certified ordinary polynomials. -/
def OrdinaryJetProximity {α : ℝ} (hα : 1 ≤ α) (p : CoefficientPair) : Prop :=
  ∀ (m : ℕ) Y, (m, Y) ∈ cells → ordinaryCell m Y →
    ∀ y, Y.holds y → ∀ t ∈ Icc 0 1, y * t ≠ 0 →
      |jetQuot (J1 p) m (m + y * t) -
          certifiedT1 (minorantZ α hα) m Y (gaussianParameters hα) t| ≤
        nodeBudget (cellStep m Y) ∧
      |jetQuot (J2 p) m (m + y * t) -
          certifiedT2 m Y (gaussianParameters hα) t| ≤
        nodeBudget (cellStep m Y)

/-- Cell envelope hypotheses from ordinary proximity plus an exceptional residual. -/
theorem CellEnvelopeHypotheses.of_ordinary_proximity {α : ℝ} {hα : 1 ≤ α}
    {p : CoefficientPair}
    (prox : OrdinaryJetProximity hα p)
    (hexc : ∀ Y, (1, Y) ∈ cells → ¬ ordinaryCell 1 Y →
      ∀ y, Y.holds y → ∀ t ∈ Icc 0 1, y * t ≠ 0 →
        ∃ T₁ T₂ q₁ q₂,
          CellPolynomials (gaussianParameters hα) (minorantZ α hα) 1 Y t T₁ T₂ ∧
            |jetQuot (J1 p) 1 (1 + y * t) - q₁| ≤ nodeBudget (cellStep 1 Y) ∧
            |jetQuot (J2 p) 1 (1 + y * t) - q₂| ≤ nodeBudget (cellStep 1 Y) ∧
            |q₁ - T₁| ≤ upper (trem 1 Y) ∧ |q₂ - T₂| ≤ upper (trem 1 Y)) :
    CellEnvelopeHypotheses hα p := by
  intro m Y hrow y hy t ht hv
  by_cases hord : ordinaryCell m Y
  · obtain ⟨h1, h2⟩ := prox m Y hrow hord y hy t ht hv
    let T₁ := certifiedT1 (minorantZ α hα) m Y (gaussianParameters hα) t
    let T₂ := certifiedT2 m Y (gaussianParameters hα) t
    refine ⟨T₁, T₂, T₁, T₂, CellPolynomials.of_ordinary _ _ _ _ _ hord, h1, h2, ?_, ?_⟩
    · simpa [T₁, sub_self, abs_zero] using trem_upper_nonneg hrow
    · simpa [T₂, sub_self, abs_zero] using trem_upper_nonneg hrow
  · have hm : m = 1 := by
      have hall : cells.all (fun r =>
          match ordTgt1 r.1 (ySignZ r.2) with
          | none => decide (r.1 = 1)
          | some _ => true) = true := by decide +kernel
      have htable := List.all_eq_true.mp hall (m, Y) hrow
      cases hcase : ordTgt1 m (ySignZ Y) with
      | some _ =>
        exact (hord (by simp [ordinaryCell, hcase])).elim
      | none =>
        simpa [hcase, decide_eq_true_eq] using htable
    subst hm
    simpa using hexc Y hrow hord y hy t ht hv

/-- Comparator profile accuracy from ordinary proximity, exceptional residual,
and exterior curvature. -/
theorem ProfileAccuracy.of_ordinary_proximity {α : ℝ} {hα : 1 ≤ α} {p : CoefficientPair}
    (prox : OrdinaryJetProximity hα p)
    (hexc : ∀ Y, (1, Y) ∈ cells → ¬ ordinaryCell 1 Y →
      ∀ y, Y.holds y → ∀ t ∈ Icc 0 1, y * t ≠ 0 →
        ∃ T₁ T₂ q₁ q₂,
          CellPolynomials (gaussianParameters hα) (minorantZ α hα) 1 Y t T₁ T₂ ∧
            |jetQuot (J1 p) 1 (1 + y * t) - q₁| ≤ nodeBudget (cellStep 1 Y) ∧
            |jetQuot (J2 p) 1 (1 + y * t) - q₂| ≤ nodeBudget (cellStep 1 Y) ∧
            |q₁ - T₁| ≤ upper (trem 1 Y) ∧ |q₂ - T₂| ≤ upper (trem 1 Y))
    (ext : ExteriorCurvature p (minorantZ α hα)) :
    ProfileAccuracy hα p :=
  ProfileAccuracy.of_cell_and_exterior
    (CellEnvelopeHypotheses.of_ordinary_proximity prox hexc) ext

namespace SignCertificate

/-- The unique exceptional half-cell is `(1, ofInt 1)`. -/
theorem exceptional_cell_eq {Y : Enclosure}
    (hrow : (1, Y) ∈ cells) (hord : ¬ ordinaryCell 1 Y) : Y = ofInt 1 := by
  have : (1, Y) = (1, ofInt (-1)) ∨ (1, Y) = (1, ofInt 1) ∨
      (1, Y) ∈ cells.tail.tail := by
    simpa [cells, List.mem_cons] using hrow
  rcases this with h | h | h
  · have hY : Y = ofInt (-1) := congrArg Prod.snd h
    subst hY
    have hord' : ordinaryCell 1 (ofInt (-1)) := by
      have hs : ¬ scale < 0 := not_lt.mpr scale_pos.le
      simp [ordinaryCell, ordTgt1, ySignZ, ofInt, hs]
    exact (hord hord').elim
  · exact congrArg Prod.snd h
  · have hall : cells.tail.tail.all (fun r => decide (r.1 ≠ 1)) = true := by decide +kernel
    have hne := List.all_eq_true.mp hall (1, Y) h
    simp at hne

/-- Picked exceptional Bernstein values. -/
noncomputable def exceptionalPicked (e : Parameters) (t : ℝ) (i : ℕ) : ℝ :=
  pickedPolyValue (excPoly i) 22 e t

/-- Endpoint `(A, D)` solving the `i=0` and `i=3` exceptional identities. -/
noncomputable def exceptionalAD (e : Parameters) (t : ℝ) : ℝ × ℝ :=
  let Q := minorantQN 1
  let V0 := exceptionalPicked e t 0
  let V3 := exceptionalPicked e t 3
  let A := if t = 0 then 0 else (V0 - Q) / t
  let den := t ^ 2 + 4 * Z * t + 6 * Z ^ 2
  let D := if den = 0 then 0 else (V3 - Q * (t + 3 * Z)) / den
  (A, D)

/-- Middle-row identities required for the exceptional cell. -/
def ExceptionalMiddleCompat (e : Parameters) (t : ℝ) : Prop :=
  exceptionalRow t (exceptionalAD e t).1 (exceptionalAD e t).2 1 =
      exceptionalPicked e t 1 ∧
    exceptionalRow t (exceptionalAD e t).1 (exceptionalAD e t).2 2 =
      exceptionalPicked e t 2

end SignCertificate

end Hyperu.Minorant
