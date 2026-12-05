import Hyperu.Minorant.UniformGainPsi
import Hyperu.Minorant.CertJet

/-!
# Slot-variation soundness toward `PsiFinite_le_psiFW`.

The certified columns `wColC` / `wColD` enclose the analytic slot variations
`variationC` / `variationD` (with `W_0 = 0`). The remaining half of
`PsiFinite_le_psiFW` is node-weight soundness of `jetRow` against
`endpointSlotWeight`, together with `dotCol` / `encMax` soundness for
`jetEnvSum`.
-/

namespace Hyperu.Minorant
open Enclosure

private lemma wColC_get (j : ℕ) (hj : j < 16) :
    wColC.getD j (ofInt 0) = wSlotC j := by
  unfold wColC
  have : j ∈ List.range 16 := List.mem_range.mpr hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]

private lemma wColD_get (j : ℕ) (hj : j < 16) :
    wColD.getD j (ofInt 0) = wSlotD j := by
  unfold wColD
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]

/-- Certified `wColC` entry encloses the cosine variation (zero at `j = 0`). -/
theorem wColC_holds_variation (j : ℕ) (hj : j < 16) :
    (wColC.getD j (ofInt 0)).holds
      (if j = 0 then (0 : ℝ) else variationC (j : ℤ)) := by
  have hj16 : j ≤ 15 := Nat.le_of_lt_succ hj
  rw [wColC_get j hj]
  by_cases h0 : j = 0
  · subst h0
    simp only [wSlotC, ↓reduceIte]
    simpa using ofInt_holds 0
  · have hj1 : 1 ≤ j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
    simp only [h0, ↓reduceIte]
    exact wSlotC_holds hj1 hj16

/-- Certified `wColD` entry encloses the cotangent variation (zero at `j = 0`). -/
theorem wColD_holds_variation (j : ℕ) (hj : j < 16) :
    (wColD.getD j (ofInt 0)).holds
      (if j = 0 then (0 : ℝ) else variationD (j : ℤ)) := by
  have hj16 : j ≤ 15 := Nat.le_of_lt_succ hj
  rw [wColD_get j hj]
  by_cases h0 : j = 0
  · subst h0
    simp only [wSlotD, ↓reduceIte]
    simpa using ofInt_holds 0
  · have hj1 : 1 ≤ j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
    simp only [h0, ↓reduceIte]
    exact wSlotD_holds hj1 hj16

/-- On `Icc 1 15`, the certified cosine column matches `variationC`. -/
theorem wColC_holds_Icc {j : ℤ} (hj : j ∈ Finset.Icc (1 : ℤ) 15) :
    (wColC.getD j.toNat (ofInt 0)).holds (variationC j) := by
  have ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  have hjnn : 0 ≤ j := le_trans (by norm_num : (0 : ℤ) ≤ 1) hj1
  have hjnat : j.toNat < 16 := Nat.lt_succ_of_le (Int.toNat_le.mpr hj2)
  have hne : j.toNat ≠ 0 := by
    intro h0
    have : (j.toNat : ℤ) = 0 := by simp [h0]
    have hj0 : j = 0 := by simpa [Int.toNat_of_nonneg hjnn] using this
    exact (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) hj1)) hj0
  have h := wColC_holds_variation j.toNat hjnat
  have : (if j.toNat = 0 then (0 : ℝ) else variationC (j.toNat : ℤ)) = variationC j := by
    simp [hne, Int.toNat_of_nonneg hjnn]
  exact this ▸ h

/-- On `Icc 1 15`, the certified cotangent column matches `variationD`. -/
theorem wColD_holds_Icc {j : ℤ} (hj : j ∈ Finset.Icc (1 : ℤ) 15) :
    (wColD.getD j.toNat (ofInt 0)).holds (variationD j) := by
  have ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  have hjnn : 0 ≤ j := le_trans (by norm_num : (0 : ℤ) ≤ 1) hj1
  have hjnat : j.toNat < 16 := Nat.lt_succ_of_le (Int.toNat_le.mpr hj2)
  have hne : j.toNat ≠ 0 := by
    intro h0
    have : (j.toNat : ℤ) = 0 := by simp [h0]
    have hj0 : j = 0 := by simpa [Int.toNat_of_nonneg hjnn] using this
    exact (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) hj1)) hj0
  have h := wColD_holds_variation j.toNat hjnat
  have : (if j.toNat = 0 then (0 : ℝ) else variationD (j.toNat : ℤ)) = variationD j := by
    simp [hne, Int.toNat_of_nonneg hjnn]
  exact this ▸ h

/-! ### Constant and `encMax` enclosures for `jetEnvSum`. -/

theorem bConst_holds : bConst.holds (minorantB : ℝ) := by
  unfold bConst minorantB
  simpa using ofRat_holds 4 3 (by decide)

theorem hSmall_holds : hSmall.holds (minorantH : ℝ) := by
  unfold hSmall minorantH
  simpa using ofRat_holds 17 50 (by decide)

theorem hLarge_holds : hLarge.holds (minorantHH : ℝ) := by
  unfold hLarge minorantHH
  simpa using ofRat_holds 27 50 (by decide)

theorem tFreq_holds (j : ℕ) : (tFreq j).holds (minorantAtom (j : ℤ)) := by
  unfold tFreq minorantAtom
  simpa using ofRat_holds (j : ℤ) 18 (by decide)

/-- Square-root enclosure when the interval is certified nonnegative. -/
theorem encSqrt_holds_of_lo {I : Enclosure} {x : ℝ} (hlo : 0 ≤ I.lo)
    (hx : I.holds x) : (encSqrt I).holds (Real.sqrt x) := by
  unfold encSqrt
  simp only [hlo, ↓reduceDIte]
  exact sqrt_holds hlo hx

/-- `encMax` returns an enclosure whose upper endpoint dominates both inputs. -/
theorem encMax_hi_le (a b : Enclosure) :
    a.hi ≤ (encMax a b).hi ∧ b.hi ≤ (encMax a b).hi := by
  unfold encMax
  split_ifs with h
  · exact ⟨le_rfl, le_of_lt h⟩
  · exact ⟨le_of_not_gt h, le_rfl⟩

/-- Upper-endpoint form of `encMax` soundness (enough for Ψ ceilings). -/
theorem encMax_holds_upper {a b : Enclosure} {x y : ℝ}
    (hx : a.holds x) (hy : b.holds y) :
    max x y ≤ ((encMax a b).hi : ℝ) / scale := by
  have ⟨ha, hb⟩ := encMax_hi_le a b
  have hs : 0 ≤ (scale : ℝ) := by exact_mod_cast scale_pos.le
  refine max_le ?_ ?_
  · exact hx.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast ha) hs)
  · exact hy.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hb) hs)

/-- One `encMax` step never decreases the running upper endpoint. -/
theorem encMax_foldl_mono (seed : Enclosure) (xs : List Enclosure) :
    seed.hi ≤ (xs.foldl encMax seed).hi := by
  induction xs generalizing seed with
  | nil => exact le_rfl
  | cons x ys ih =>
    exact (encMax_hi_le seed x).1.trans (ih (encMax seed x))

/-- Folding `encMax` over a list of enclosed values dominates each of them. -/
theorem encMax_foldl_hi_le (seed : Enclosure) (xs : List Enclosure) (I : Enclosure)
    (hI : I ∈ xs) : I.hi ≤ (xs.foldl encMax seed).hi := by
  induction xs generalizing seed with
  | nil => simp at hI
  | cons x ys ih =>
    cases (List.mem_cons.mp hI) with
    | inl hEq =>
      subst hEq
      exact (encMax_hi_le seed I).2.trans (encMax_foldl_mono (encMax seed I) ys)
    | inr hMem =>
      exact ih (encMax seed x) hMem

/-- `dotCol` is a fold of products over the sixteen slots. -/
theorem dotCol_eq_sum (row col : List Enclosure) :
    dotCol row col =
      (List.range 16).foldl (fun acc j =>
        acc.add ((row.getD j (ofInt 0)).mul (col.getD j (ofInt 0)))) (ofInt 0) :=
  rfl

/-- Analytic obligation: each non-periodic `jetRow` encloses the atom-level
node sum of `jetEnvelope` at `(h, H)`. -/
def JetRowAtomHolds : Prop :=
  ∀ j : ℕ, j < 16 →
    (jetRow piTight coeffList fNodes hSmall hLarge j false).holds
      (∑ n ∈ minorantNodes,
        jetEnvelope (minorantH : ℝ) (minorantHH : ℝ) (n : ℝ) (minorantAtom (j : ℤ))
          (nodeQD n).1 (nodeQD n).2)

/-- From dotted-column holds, `psiFW` dominates `atomBGain`. -/
theorem AtomPsi_le_psiFW_of_dot_holds
    (hdotC :
      (dotCol ((List.range 16).map fun j =>
          jetRow piTight coeffList fNodes hSmall hLarge j false) wColC).holds
        (∑ j ∈ Finset.Icc (1 : ℤ) 15, summedAtomWeight j * variationC j))
    (hdotD :
      (dotCol ((List.range 16).map fun j =>
          jetRow piTight coeffList fNodes hSmall hLarge j false) wColD).holds
        (∑ j ∈ Finset.Icc (1 : ℤ) 15, summedAtomWeight j * variationD j)) :
    AtomPsi_le_psiFW := by
  unfold AtomPsi_le_psiFW atomBGain spectralBracket
  set A :=
    dotCol ((List.range 16).map fun j =>
      jetRow piTight coeffList fNodes hSmall hLarge j false) wColC
  set B :=
    dotCol ((List.range 16).map fun j =>
      jetRow piTight coeffList fNodes hSmall hLarge j false) wColD
  have hpsi : psiFW = encMax (encMax (ofInt 0) A) B := by
    unfold psiFW jetEnvSum wCols A B
    simp [List.foldl]
  rw [hpsi]
  have ⟨hA', hB'⟩ := encMax_hi_le (encMax (ofInt 0) A) B
  have hA0 := (encMax_hi_le (ofInt 0) A).2
  have hs : 0 ≤ (scale : ℝ) := by exact_mod_cast scale_pos.le
  refine max_le ?_ ?_
  · exact hdotC.2.trans (div_le_div_of_nonneg_right (hA0.trans hA') hs)
  · exact hdotD.2.trans (div_le_div_of_nonneg_right hB' hs)

end Hyperu.Minorant
