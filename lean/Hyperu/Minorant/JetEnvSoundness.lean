import Hyperu.Minorant.UniformGainPsi
import Hyperu.Minorant.CertJet
import Hyperu.Minorant.CertColumnSoundness
import Hyperu.Minorant.TransEval
import Hyperu.Minorant.CertQDSoundness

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


/-- Folding indexed `add` over `List.range N` encloses the Finset sum. -/
theorem foldl_range_add_holds (N : ℕ) (f : ℕ → Enclosure) (a : ℕ → ℝ)
    (h : ∀ j, j < N → (f j).holds (a j)) :
    ((List.range N).foldl (fun acc j => acc.add (f j)) (ofInt 0)).holds
      (∑ j ∈ Finset.range N, a j) := by
  induction N with
  | zero => simpa using ofInt_holds 0
  | succ N ih =>
    have hN : (f N).holds (a N) := h N (Nat.lt_succ_self _)
    have ih' : ((List.range N).foldl (fun acc j => acc.add (f j)) (ofInt 0)).holds
        (∑ j ∈ Finset.range N, a j) :=
      ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    simpa [List.range_succ, List.foldl_append, Finset.sum_range_succ, add_comm] using
      add_holds ih' hN

/-- Analytic obligation: each non-periodic `jetRow` encloses the atom-level
node sum of `jetEnvelope` at `(h, H)`. -/
def JetRowAtomHolds : Prop :=
  ∀ j : ℕ, j < 16 →
    (jetRow piTight coeffList fNodes hSmall hLarge j false).holds
      (∑ n ∈ minorantNodes,
        jetEnvelope (minorantH : ℝ) (minorantHH : ℝ) (n : ℝ) (minorantAtom (j : ℤ))
          (↑(fourierQN n) : ℂ) (↑(fourierDN n) : ℂ))

/-- Atom weight as a function of the slot index (zero contribution unused at `j = 0`). -/
noncomputable def atomSlotSum (j : ℕ) : ℝ :=
  ∑ n ∈ minorantNodes,
    jetEnvelope (minorantH : ℝ) (minorantHH : ℝ) (n : ℝ) (minorantAtom (j : ℤ))
      (↑(fourierQN n) : ℂ) (↑(fourierDN n) : ℂ)

theorem JetRowAtomHolds.slot (hrow : JetRowAtomHolds) (j : ℕ) (hj : j < 16) :
    (jetRow piTight coeffList fNodes hSmall hLarge j false).holds (atomSlotSum j) :=
  hrow j hj

private lemma Icc_int_eq_image :
    Finset.Icc (1 : ℤ) 15 = (Finset.Icc (1 : ℕ) 15).image (fun n : ℕ => (n : ℤ)) := by
  ext j
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · intro ⟨hj1, hj2⟩
    refine ⟨j.toNat, ⟨?_, ?_⟩, ?_⟩
    · -- `1 ≤ j` implies `1 ≤ j.toNat`
      have : (1 : ℤ) ≤ j.toNat := by
        simpa [Int.toNat_of_nonneg (le_trans (by norm_num : (0 : ℤ) ≤ 1) hj1)] using hj1
      exact_mod_cast this
    · exact Int.toNat_le.mpr hj2
    · exact Int.toNat_of_nonneg (le_trans (by norm_num : (0 : ℤ) ≤ 1) hj1)
  · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
    exact ⟨by exact_mod_cast hn1, by exact_mod_cast hn2⟩

private lemma atomSlotSum_eq_weight {j : ℕ} (hj : j ∈ Finset.Icc 1 15) :
    atomSlotSum j = summedAtomWeight (j : ℤ) := by
  have hjZ : (j : ℤ) ∈ Finset.Icc (1 : ℤ) 15 :=
    Finset.mem_Icc.mpr ⟨by exact_mod_cast (Finset.mem_Icc.mp hj).1,
      by exact_mod_cast (Finset.mem_Icc.mp hj).2⟩
  exact (summedAtomWeight_eq_mem_sum hjZ).symm

private lemma spectral_sumC_eq :
    (∑ j ∈ Finset.Icc (1 : ℤ) 15, summedAtomWeight j * variationC j) =
      ∑ j ∈ Finset.range 16,
        (if j = 0 then (0 : ℝ) else atomSlotSum j) *
          (if j = 0 then (0 : ℝ) else variationC (j : ℤ)) := by
  classical
  have hset : Finset.range 16 = insert (0 : ℕ) (Finset.Icc 1 15) := by
    ext k; simp [Finset.mem_range, Finset.mem_Icc]; omega
  let term : ℕ → ℝ := fun j =>
    (if j = 0 then (0 : ℝ) else atomSlotSum j) *
      (if j = 0 then (0 : ℝ) else variationC (j : ℤ))
  have hrhs : ∑ j ∈ Finset.range 16, term j =
      ∑ j ∈ Finset.Icc (1 : ℕ) 15, atomSlotSum j * variationC (j : ℤ) := by
    rw [hset, Finset.sum_insert (by decide : (0 : ℕ) ∉ Finset.Icc 1 15)]
    have h0 : term 0 = 0 := by simp [term]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : j ≠ 0 := ne_of_gt (Nat.succ_le_iff.mp (Finset.mem_Icc.mp hj).1)
    simp [term, hj0]
  have hinj : ∀ a ∈ Finset.Icc (1 : ℕ) 15, ∀ b ∈ Finset.Icc (1 : ℕ) 15,
      (a : ℤ) = (b : ℤ) → a = b := fun _ _ _ _ h => Nat.cast_injective h
  have hlhs :
      ∑ j ∈ Finset.Icc (1 : ℤ) 15, summedAtomWeight j * variationC j =
        ∑ n ∈ Finset.Icc (1 : ℕ) 15, summedAtomWeight (n : ℤ) * variationC (n : ℤ) := by
    rw [Icc_int_eq_image]
    simpa using
      (Finset.sum_image (f := fun n : ℕ => (n : ℤ))
        (g := fun j : ℤ => summedAtomWeight j * variationC j) hinj).symm
  have hmid :
      ∑ n ∈ Finset.Icc (1 : ℕ) 15, summedAtomWeight (n : ℤ) * variationC (n : ℤ) =
        ∑ n ∈ Finset.Icc (1 : ℕ) 15, atomSlotSum n * variationC (n : ℤ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [atomSlotSum_eq_weight hn]
  rw [hlhs, hmid, ← hrhs]

private lemma spectral_sumD_eq :
    (∑ j ∈ Finset.Icc (1 : ℤ) 15, summedAtomWeight j * variationD j) =
      ∑ j ∈ Finset.range 16,
        (if j = 0 then (0 : ℝ) else atomSlotSum j) *
          (if j = 0 then (0 : ℝ) else variationD (j : ℤ)) := by
  classical
  have hset : Finset.range 16 = insert (0 : ℕ) (Finset.Icc 1 15) := by
    ext k; simp [Finset.mem_range, Finset.mem_Icc]; omega
  let term : ℕ → ℝ := fun j =>
    (if j = 0 then (0 : ℝ) else atomSlotSum j) *
      (if j = 0 then (0 : ℝ) else variationD (j : ℤ))
  have hrhs : ∑ j ∈ Finset.range 16, term j =
      ∑ j ∈ Finset.Icc (1 : ℕ) 15, atomSlotSum j * variationD (j : ℤ) := by
    rw [hset, Finset.sum_insert (by decide : (0 : ℕ) ∉ Finset.Icc 1 15)]
    have h0 : term 0 = 0 := by simp [term]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : j ≠ 0 := ne_of_gt (Nat.succ_le_iff.mp (Finset.mem_Icc.mp hj).1)
    simp [term, hj0]
  have hinj : ∀ a ∈ Finset.Icc (1 : ℕ) 15, ∀ b ∈ Finset.Icc (1 : ℕ) 15,
      (a : ℤ) = (b : ℤ) → a = b := fun _ _ _ _ h => Nat.cast_injective h
  have hlhs :
      ∑ j ∈ Finset.Icc (1 : ℤ) 15, summedAtomWeight j * variationD j =
        ∑ n ∈ Finset.Icc (1 : ℕ) 15, summedAtomWeight (n : ℤ) * variationD (n : ℤ) := by
    rw [Icc_int_eq_image]
    simpa using
      (Finset.sum_image (f := fun n : ℕ => (n : ℤ))
        (g := fun j : ℤ => summedAtomWeight j * variationD j) hinj).symm
  have hmid :
      ∑ n ∈ Finset.Icc (1 : ℕ) 15, summedAtomWeight (n : ℤ) * variationD (n : ℤ) =
        ∑ n ∈ Finset.Icc (1 : ℕ) 15, atomSlotSum n * variationD (n : ℤ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [atomSlotSum_eq_weight hn]
  rw [hlhs, hmid, ← hrhs]

/-- Cosine dotted column from `JetRowAtomHolds`. -/
theorem atom_dotColC_holds (hrow : JetRowAtomHolds) :
    (dotCol ((List.range 16).map fun j =>
        jetRow piTight coeffList fNodes hSmall hLarge j false) wColC).holds
      (∑ j ∈ Finset.Icc (1 : ℤ) 15, summedAtomWeight j * variationC j) := by
  rw [dotCol_eq_sum, spectral_sumC_eq]
  refine foldl_range_add_holds 16
    (fun j =>
      (((List.range 16).map fun i =>
          jetRow piTight coeffList fNodes hSmall hLarge i false).getD j (ofInt 0)).mul
        (wColC.getD j (ofInt 0)))
    (fun j =>
      (if j = 0 then (0 : ℝ) else atomSlotSum j) *
        (if j = 0 then (0 : ℝ) else variationC (j : ℤ)))
    ?_
  intro j hj
  have hR : ((List.range 16).map fun i =>
      jetRow piTight coeffList fNodes hSmall hLarge i false).getD j (ofInt 0) =
      jetRow piTight coeffList fNodes hSmall hLarge j false := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  have hrowj := hrow j hj
  have hW := wColC_holds_variation j hj
  rw [hR]
  by_cases h0 : j = 0
  · subst h0
    simpa using mul_holds hrowj hW
  · simp only [h0, ↓reduceIte] at hW ⊢
    simpa [atomSlotSum, h0] using mul_holds hrowj hW

/-- Cotangent dotted column from `JetRowAtomHolds`. -/
theorem atom_dotColD_holds (hrow : JetRowAtomHolds) :
    (dotCol ((List.range 16).map fun j =>
        jetRow piTight coeffList fNodes hSmall hLarge j false) wColD).holds
      (∑ j ∈ Finset.Icc (1 : ℤ) 15, summedAtomWeight j * variationD j) := by
  rw [dotCol_eq_sum, spectral_sumD_eq]
  refine foldl_range_add_holds 16
    (fun j =>
      (((List.range 16).map fun i =>
          jetRow piTight coeffList fNodes hSmall hLarge i false).getD j (ofInt 0)).mul
        (wColD.getD j (ofInt 0)))
    (fun j =>
      (if j = 0 then (0 : ℝ) else atomSlotSum j) *
        (if j = 0 then (0 : ℝ) else variationD (j : ℤ)))
    ?_
  intro j hj
  have hR : ((List.range 16).map fun i =>
      jetRow piTight coeffList fNodes hSmall hLarge i false).getD j (ofInt 0) =
      jetRow piTight coeffList fNodes hSmall hLarge j false := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  have hrowj := hrow j hj
  have hW := wColD_holds_variation j hj
  rw [hR]
  by_cases h0 : j = 0
  · subst h0
    simpa using mul_holds hrowj hW
  · simp only [h0, ↓reduceIte] at hW ⊢
    simpa [atomSlotSum, h0] using mul_holds hrowj hW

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
  unfold AtomPsi_le_psiFW atomBGain densityBGain spectralBracket
  let A :=
    dotCol ((List.range 16).map fun j =>
      jetRow piTight coeffList fNodes hSmall hLarge j false) wColC
  let B :=
    dotCol ((List.range 16).map fun j =>
      jetRow piTight coeffList fNodes hSmall hLarge j false) wColD
  have hpsi : psiFW = encMax (encMax (ofInt 0) A) B := by
    unfold psiFW jetEnvSum wCols A B
    simp [List.foldl]
  rw [hpsi]
  have hAB := encMax_hi_le (encMax (ofInt 0) A) B
  have hA0 := (encMax_hi_le (ofInt 0) A).2
  have hs : 0 ≤ (scale : ℝ) := by exact_mod_cast scale_pos.le
  refine max_le ?_ ?_
  · exact hdotC.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast (hA0.trans hAB.1)) hs)
  · exact hdotD.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hAB.2) hs)

/-- `JetRowAtomHolds` discharges `AtomPsi_le_psiFW`. -/
theorem AtomPsi_le_psiFW_of_row (hrow : JetRowAtomHolds) : AtomPsi_le_psiFW :=
  AtomPsi_le_psiFW_of_dot_holds (atom_dotColC_holds hrow) (atom_dotColD_holds hrow)

/-! ### Toward `JetRowAtomHolds`: `envParams` vs wave quantities. -/

/-- The certified `X_k` radicand matches `waveX`. -/
theorem envParams_X_holds (k t : Enclosure) {κ τ : ℝ}
    (hk : k.holds κ) (ht : t.holds τ)
    (hden : 0 < (k.mul k |>.add (t.mul t)).lo) :
    (divOr bConst (k.mul k |>.add (t.mul t))).holds (waveX κ τ) := by
  unfold waveX divOr
  have hdenom := add_holds (mul_holds hk hk) (mul_holds ht ht)
  have hb := bConst_holds
  simp only [hden, ↓reduceDIte]
  simpa [pow_two] using div_holds (Or.inl hden) hb hdenom

/-- Square-root factor `ℓ_k = √X_k`. -/
theorem envParams_ell_holds (k t : Enclosure) {κ τ : ℝ}
    (hk : k.holds κ) (ht : t.holds τ)
    (hden : 0 < (k.mul k |>.add (t.mul t)).lo)
    (hXlo : 0 ≤ (divOr bConst (k.mul k |>.add (t.mul t))).lo) :
    (encSqrt (divOr bConst (k.mul k |>.add (t.mul t)))).holds
      (Real.sqrt (waveX κ τ)) :=
  encSqrt_holds_of_lo hXlo (envParams_X_holds k t hk ht hden)

/-- Damping rate `E_{b,k,v} = π(k X_k - v)`. -/
theorem envParams_Eb_holds (k v t : Enclosure) {κ ν τ : ℝ}
    (hk : k.holds κ) (hv : v.holds ν) (ht : t.holds τ)
    (hden : 0 < (k.mul k |>.add (t.mul t)).lo) :
    (piTight.mul
        ((divOr bConst (k.mul k |>.add (t.mul t))).mul k |>.sub v)).holds
      (waveE κ ν τ) := by
  unfold waveE
  have hX := envParams_X_holds k t hk ht hden
  have hπ := piTight_holds
  have hprod := mul_holds hX hk
  have hsub := sub_holds hprod hv
  simpa [mul_comm] using mul_holds hπ hsub

/-- Curvature factor `d_{b,k,v} = π √(v² + (B - 2kv) X_k)`. -/
theorem envParams_db_holds (k v t : Enclosure) {κ ν τ : ℝ}
    (hk : k.holds κ) (hv : v.holds ν) (ht : t.holds τ)
    (hden : 0 < (k.mul k |>.add (t.mul t)).lo)
    (hinner :
      0 ≤ ((v.mul v).add
        ((bConst.sub (((ofInt 2).mul k).mul v)).mul
          (divOr bConst (k.mul k |>.add (t.mul t))))).lo) :
    (piTight.mul (encSqrt ((v.mul v).add
        ((bConst.sub (((ofInt 2).mul k).mul v)).mul
          (divOr bConst (k.mul k |>.add (t.mul t))))))).holds
      (waveDamp κ ν τ) := by
  unfold waveDamp
  have hX := envParams_X_holds k t hk ht hden
  have h2 := ofInt_holds (2 : ℤ)
  have hb := bConst_holds
  have hkv := mul_holds (mul_holds h2 hk) hv
  have hBkv := sub_holds hb hkv
  have hrad := add_holds (mul_holds hv hv) (mul_holds hBkv hX)
  have hsqrt := encSqrt_holds_of_lo hinner hrad
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm, sub_eq_add_neg, add_comm,
    add_left_comm, Int.cast_ofNat] using mul_holds piTight_holds hsqrt

/-- Negated exponential factor used by `jetNodeAcc` (either sign of the damping). -/
theorem expNeg_holds {I : Enclosure} {x : ℝ}
    (hx : I.holds x)
    (hhi : I.neg.hi.natAbs ≤ scale.natAbs * 2 ^ 8)
    (hlo : I.neg.lo.natAbs ≤ scale.natAbs * 2 ^ 8) :
    (expNeg I).holds (Real.exp (-x)) := by
  unfold expNeg
  exact expEnc_holds (neg_holds hx) hhi hlo

/-- One atom jet-envelope term with Fourier `Q,D`. -/
noncomputable def atomJetTerm (n j : ℕ) : ℝ :=
  jetEnvelope (minorantH : ℝ) (minorantHH : ℝ) (n : ℝ) (minorantAtom (j : ℤ))
    (↑(fourierQN (n % 36)) : ℂ) (↑(fourierDN (n % 36)) : ℂ)

/-- `envParams` square-root factor for the atom `(h,H)` row. -/
theorem envParams_ell_hH (j : ℕ)
    (hden : 0 < (hSmall.mul hSmall |>.add ((tFreq j).mul (tFreq j))).lo)
    (hXlo : 0 ≤ (divOr bConst (hSmall.mul hSmall |>.add ((tFreq j).mul (tFreq j)))).lo) :
    (encSqrt (divOr bConst (hSmall.mul hSmall |>.add ((tFreq j).mul (tFreq j))))).holds
      (Real.sqrt (waveX (minorantH : ℝ) (minorantAtom (j : ℤ)))) :=
  envParams_ell_holds hSmall (tFreq j) hSmall_holds (tFreq_holds j) hden hXlo

/-- `qAt` at a residue encloses a positive real `fourierQN`. -/
theorem fourierQN_pos_of_mem (n : ℕ) (hn : n ∈ nodesI) :
    0 < fourierQN n := by
  have hq := qAt_holds_pi n
  have hlo := qAt_lo_ge_one_of_mem n hn
  have : (0 : ℝ) < ((qAt piTight coeffList n).lo : ℝ) / scale :=
    div_pos (by exact_mod_cast lt_of_lt_of_le (by decide : (0 : ℤ) < 1) hlo)
      (by exact_mod_cast scale_pos)
  exact lt_of_lt_of_le this hq.1

/-- Complex-norm form of a positive Fourier `Q_n`. -/
theorem fourierQN_norm (n : ℕ) (hn : n ∈ nodesI) :
    ‖(↑(fourierQN n) : ℂ)‖ = fourierQN n := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fourierQN_pos_of_mem n hn)]

/-- Complex-norm form of Fourier `D_n`. -/
theorem fourierDN_norm (n : ℕ) :
    ‖(↑(fourierDN n) : ℂ)‖ = |fourierDN n| := by
  rw [Complex.norm_real, Real.norm_eq_abs]

/-! ### `jetNodeAcc` / `jetRow` soundness toward `JetRowAtomHolds` -/

/-- Denominator positivity for the atom `(h,H)` radicand at every slot. -/
theorem atom_denom_lo_pos (j : ℕ) (hj : j < 16) :
    0 < (hSmall.mul hSmall |>.add ((tFreq j).mul (tFreq j))).lo := by
  revert j hj; native_decide

/-- Nonnegative radicand `X_k` enclosure at every slot. -/
theorem atom_X_lo_nonneg (j : ℕ) (hj : j < 16) :
    0 ≤ (divOr bConst (hSmall.mul hSmall |>.add ((tFreq j).mul (tFreq j)))).lo := by
  revert j hj; native_decide

/-- Curvature radicand nonnegative for atom `(h,H)`. -/
theorem atom_db_inner_nonneg (j : ℕ) (hj : j < 16) :
    0 ≤ ((hLarge.mul hLarge).add
      ((bConst.sub (((ofInt 2).mul hSmall).mul hLarge)).mul
        (divOr bConst (hSmall.mul hSmall |>.add ((tFreq j).mul (tFreq j)))))).lo := by
  revert j hj; native_decide

/-- Size certificate: negated damping `-(E_b · n)` fits the `expEnc` budget. -/
theorem atom_Eb_n_neg_size (j n : ℕ) (hj : j < 16) (hn : n ∈ fNodes) :
    let Eb := (envParams hSmall hLarge (tFreq j)).2.2.2.2
    let I := Eb.mul (ofInt (n : ℤ))
    I.neg.hi.natAbs ≤ scale.natAbs * 2 ^ 8 ∧
      I.neg.lo.natAbs ≤ scale.natAbs * 2 ^ 8 := by
  have h := show (List.range 16).all (fun j =>
      fNodes.all (fun n =>
        let Eb := (envParams hSmall hLarge (tFreq j)).2.2.2.2
        let I := Eb.mul (ofInt (n : ℤ))
        decide (I.neg.hi.natAbs ≤ scale.natAbs * 2 ^ 8 ∧
          I.neg.lo.natAbs ≤ scale.natAbs * 2 ^ 8))) = true by native_decide
  have hj' : j ∈ List.range 16 := List.mem_range.mpr hj
  have hall := (List.all_eq_true.mp h) j hj'
  have hn' := (List.all_eq_true.mp hall) n hn
  simpa [decide_eq_true_eq] using hn'

/-- `fNodes` sit among the certificate residues. -/
theorem fNodes_mem_nodesI {n : ℕ} (hn : n ∈ fNodes) : n ∈ nodesI := by
  revert n hn; native_decide

/-- Finite nodes are below `36`, so reduction is trivial. -/
theorem fNodes_lt_36 {n : ℕ} (hn : n ∈ fNodes) : n < 36 := by
  revert n hn; native_decide

theorem fNodes_mod_36 {n : ℕ} (hn : n ∈ fNodes) : n % 36 = n :=
  Nat.mod_eq_of_lt (fNodes_lt_36 hn)

/-- `envParams` damping rate at atom `(h,H)`. -/
theorem envParams_Eb_hH (j : ℕ) (hj : j < 16) :
    ((envParams hSmall hLarge (tFreq j)).2.2.2.2).holds
      (waveE (minorantH : ℝ) (minorantHH : ℝ) (minorantAtom (j : ℤ))) := by
  have hden := atom_denom_lo_pos j hj
  simpa [envParams] using
    envParams_Eb_holds hSmall hLarge (tFreq j) hSmall_holds hLarge_holds (tFreq_holds j) hden

/-- `envParams` curvature at atom `(h,H)`. -/
theorem envParams_db_hH (j : ℕ) (hj : j < 16) :
    ((envParams hSmall hLarge (tFreq j)).2.2.1).holds
      (waveDamp (minorantH : ℝ) (minorantHH : ℝ) (minorantAtom (j : ℤ))) := by
  have hden := atom_denom_lo_pos j hj
  have hinner := atom_db_inner_nonneg j hj
  simpa [envParams] using
    envParams_db_holds hSmall hLarge (tFreq j) hSmall_holds hLarge_holds (tFreq_holds j)
      hden hinner

/-- `envParams` square-root factor, concrete atom row. -/
theorem envParams_ell_hH' (j : ℕ) (hj : j < 16) :
    ((envParams hSmall hLarge (tFreq j)).1).holds
      (Real.sqrt (waveX (minorantH : ℝ) (minorantAtom (j : ℤ)))) := by
  have hden := atom_denom_lo_pos j hj
  have hXlo := atom_X_lo_nonneg j hj
  simpa [envParams] using envParams_ell_hH j hden hXlo

/-- Damping times node index. -/
theorem envParams_Eb_mul_n (j n : ℕ) (hj : j < 16) :
    (((envParams hSmall hLarge (tFreq j)).2.2.2.2).mul (ofInt (n : ℤ))).holds
      (waveE (minorantH : ℝ) (minorantHH : ℝ) (minorantAtom (j : ℤ)) * (n : ℝ)) :=
  mul_holds (envParams_Eb_hH j hj) (ofInt_holds (n : ℤ))

/-- Exponential damping factor in `jetNodeAcc`. -/
theorem jetNode_expNeg_holds (j n : ℕ) (hj : j < 16) (hn : n ∈ fNodes) :
    (expNeg (((envParams hSmall hLarge (tFreq j)).2.2.2.2).mul (ofInt (n : ℤ)))).holds
      (Real.exp (-(waveE (minorantH : ℝ) (minorantHH : ℝ) (minorantAtom (j : ℤ)) * (n : ℝ)))) := by
  have hx := envParams_Eb_mul_n j n hj
  obtain ⟨hhi, hlo⟩ := atom_Eb_n_neg_size j n hj hn
  exact expNeg_holds hx hhi hlo

/-- Absolute value of `dAt` encloses `|fourierDN|`. -/
theorem dAt_abs_holds_fourier (n : ℕ) (hn : n ∈ nodesI) :
    ((dAt piTight coeffList n).abs).holds (|fourierDN n|) :=
  abs_holds (dAt_holds_fourier n hn)

/-- Factor `1 + |D| + d_b` of the atom jet term. -/
theorem jetNode_fac_holds (j n : ℕ) (hj : j < 16) (hn : n ∈ fNodes) :
    let db := (envParams hSmall hLarge (tFreq j)).2.2.1
    let d := dAt piTight coeffList (n % 36)
    let fac := (ofInt 1).add (d.abs.add db)
    fac.holds (1 + |fourierDN (n % 36)| +
      waveDamp (minorantH : ℝ) (minorantHH : ℝ) (minorantAtom (j : ℤ))) := by
  have hnm : n % 36 = n := fNodes_mod_36 hn
  have hnI : n ∈ nodesI := fNodes_mem_nodesI hn
  have h1 := ofInt_holds (1 : ℤ)
  have hd := dAt_abs_holds_fourier n (by simpa [hnm] using hnI)
  have hdb := envParams_db_hH j hj
  have hadd := add_holds hd (by simpa using hdb)
  simpa [hnm, add_assoc, add_left_comm, add_comm] using add_holds h1 hadd

private theorem divOr_holds_of_pos {I J : Enclosure} {x y : ℝ}
    (hJ : 0 < J.lo) (hx : I.holds x) (hy : J.holds y) :
    (divOr I J).holds (x / y) := by
  unfold divOr
  simp only [hJ, ↓reduceDIte]
  exact div_holds (Or.inl hJ) hx hy

/-- One `jetNodeAcc` summand encloses the corresponding `atomJetTerm`. -/
theorem jetNode_term_holds (j n : ℕ) (hj : j < 16) (hn : n ∈ fNodes) :
    let (ell, _, db, _, Eb) := envParams hSmall hLarge (tFreq j)
    let nm := n % 36
    let q := qAt piTight coeffList nm
    let d := dAt piTight coeffList nm
    let fac := (ofInt 1).add ((d.abs).add db)
    let num := (fac.mul ell).mul (expNeg (Eb.mul (ofInt (n : ℤ))))
    (divOr num q).holds (atomJetTerm n j) := by
  have hnm : n % 36 = n := fNodes_mod_36 hn
  have hnI : n ∈ nodesI := fNodes_mem_nodesI hn
  have hell := envParams_ell_hH' j hj
  have hfac := jetNode_fac_holds j n hj hn
  have hexp := jetNode_expNeg_holds j n hj hn
  have hnum := mul_holds (mul_holds hfac hell) hexp
  have hq := qAt_holds_pi n
  have hq' : (qAt piTight coeffList (n % 36)).holds (fourierQN (n % 36)) := by
    simpa [hnm] using hq
  have hQpos := qAt_lo_ge_one_of_mem n hnI
  have hQlo : 0 < (qAt piTight coeffList (n % 36)).lo := by
    simpa [hnm] using (lt_of_lt_of_le (by decide : (0 : ℤ) < 1) hQpos)
  have hdiv := divOr_holds_of_pos hQlo hnum hq'
  -- Match `atomJetTerm` / `jetEnvelope` algebraically.
  have hform : atomJetTerm n j =
      (1 + |fourierDN (n % 36)| +
          waveDamp (minorantH : ℝ) (minorantHH : ℝ) (minorantAtom (j : ℤ))) *
        Real.sqrt (waveX (minorantH : ℝ) (minorantAtom (j : ℤ))) *
          Real.exp (-(waveE (minorantH : ℝ) (minorantHH : ℝ) (minorantAtom (j : ℤ)) * (n : ℝ))) /
            fourierQN (n % 36) := by
    unfold atomJetTerm jetEnvelope
    have hQn : ‖(↑(fourierQN (n % 36)) : ℂ)‖ = fourierQN (n % 36) := by
      simpa [hnm] using fourierQN_norm n (by simpa [hnm] using hnI)
    have hDn : ‖(↑(fourierDN (n % 36)) : ℂ)‖ = |fourierDN (n % 36)| := fourierDN_norm _
    rw [hQn, hDn, div_eq_mul_inv]
    ring
  -- `holds` for `x/y` is the goal shape of `divOr`
  simpa [hform, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hnm] using hdiv

private theorem fNodes_toFinset : fNodes.toFinset = minorantNodes := by native_decide

private theorem fNodes_nodup : fNodes.Nodup := by native_decide

/-- Folding `jetNodeAcc` from an accumulator that already holds `s`. -/
theorem jetNodeAcc_foldl_from (j : ℕ) (hj : j < 16) :
    ∀ (ns : List ℕ) (acc : Enclosure) (s : ℝ),
      ns.Nodup → (∀ n ∈ ns, n ∈ fNodes) → acc.holds s →
        (ns.foldl (fun a n => jetNodeAcc piTight coeffList hSmall hLarge j n a) acc).holds
          (s + ∑ n ∈ ns.toFinset, atomJetTerm n j)
  | [], acc, s, _, _, hacc => by
      simpa [List.foldl, List.toFinset_nil, Finset.sum_empty, add_zero] using hacc
  | n :: ns, acc, s, hnodup, hmem, hacc => by
      have hn : n ∈ fNodes := hmem n (by simp)
      have hns : ∀ m ∈ ns, m ∈ fNodes := fun m hm => hmem m (by simp [hm])
      have hnodup' : ns.Nodup := (List.nodup_cons.mp hnodup).2
      have hnotin : n ∉ ns := (List.nodup_cons.mp hnodup).1
      have hterm := jetNode_term_holds j n hj hn
      -- Unfold one `jetNodeAcc` step into `acc.add (divOr ...)`.
      have hstep :
          jetNodeAcc piTight coeffList hSmall hLarge j n acc =
            acc.add
              (let (ell, _, db, _, Eb) := envParams hSmall hLarge (tFreq j)
                let nm := n % 36
                let q := qAt piTight coeffList nm
                let d := dAt piTight coeffList nm
                let fac := (ofInt 1).add ((d.abs).add db)
                let num := (fac.mul ell).mul (expNeg (Eb.mul (ofInt (n : ℤ))))
                divOr num q) := rfl
      have hacc' : (jetNodeAcc piTight coeffList hSmall hLarge j n acc).holds
          (s + atomJetTerm n j) := by
        rw [hstep]
        exact add_holds hacc hterm
      have ih := jetNodeAcc_foldl_from j hj ns
        (jetNodeAcc piTight coeffList hSmall hLarge j n acc)
        (s + atomJetTerm n j) hnodup' hns hacc'
      -- `List.foldl` on `n :: ns` continues from the updated accumulator.
      change (ns.foldl (fun a m => jetNodeAcc piTight coeffList hSmall hLarge j m a)
          (jetNodeAcc piTight coeffList hSmall hLarge j n acc)).holds
        (s + ∑ m ∈ (n :: ns).toFinset, atomJetTerm m j)
      have heq :
          s + ∑ m ∈ (n :: ns).toFinset, atomJetTerm m j =
            (s + atomJetTerm n j) + ∑ m ∈ ns.toFinset, atomJetTerm m j := by
        rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hnotin)]
        ring
      rw [heq]
      exact ih

/-- Folding `jetNodeAcc` accumulates the atom jet sum over `fNodes`. -/
theorem jetNodeAcc_foldl_holds (j : ℕ) (hj : j < 16) :
    (fNodes.foldl (fun acc n => jetNodeAcc piTight coeffList hSmall hLarge j n acc)
        (ofInt 0)).holds
      (∑ n ∈ minorantNodes,
        jetEnvelope (minorantH : ℝ) (minorantHH : ℝ) (n : ℝ) (minorantAtom (j : ℤ))
          (↑(fourierQN n) : ℂ) (↑(fourierDN n) : ℂ)) := by
  have h0 : (ofInt 0).holds (0 : ℝ) := by simpa using ofInt_holds (0 : ℤ)
  have hfold := jetNodeAcc_foldl_from j hj fNodes (ofInt 0) 0 fNodes_nodup
    (fun n hn => hn) h0
  simp only [zero_add, fNodes_toFinset] at hfold
  have hterm : ∀ n ∈ minorantNodes, atomJetTerm n j =
      jetEnvelope (minorantH : ℝ) (minorantHH : ℝ) (n : ℝ) (minorantAtom (j : ℤ))
        (↑(fourierQN n) : ℂ) (↑(fourierDN n) : ℂ) := by
    intro n hn
    have hnF : n ∈ fNodes := by
      have : n ∈ fNodes.toFinset := by simpa [fNodes_toFinset] using hn
      exact List.mem_toFinset.mp this
    unfold atomJetTerm
    simp [fNodes_mod_36 hnF]
  have hsum :
      (∑ n ∈ minorantNodes,
        jetEnvelope (minorantH : ℝ) (minorantHH : ℝ) (n : ℝ) (minorantAtom (j : ℤ))
          (↑(fourierQN n) : ℂ) (↑(fourierDN n) : ℂ)) =
        ∑ n ∈ minorantNodes, atomJetTerm n j :=
    Finset.sum_congr rfl fun n hn => (hterm n hn).symm
  rwa [hsum]

/-- Non-periodic `jetRow` at atom `(h,H)` encloses the nodal jet sum. -/
theorem jetRow_atom_holds (j : ℕ) (hj : j < 16) :
    (jetRow piTight coeffList fNodes hSmall hLarge j false).holds
      (∑ n ∈ minorantNodes,
        jetEnvelope (minorantH : ℝ) (minorantHH : ℝ) (n : ℝ) (minorantAtom (j : ℤ))
          (↑(fourierQN n) : ℂ) (↑(fourierDN n) : ℂ)) := by
  unfold jetRow
  simpa using jetNodeAcc_foldl_holds j hj

/-- Unconditional atom-row soundness. -/
theorem JetRowAtomHolds.proved : JetRowAtomHolds :=
  fun j hj => jetRow_atom_holds j hj

/-- Unconditional `AtomPsi_le_psiFW` / `PsiFinite_le_psiFW`. -/
theorem AtomPsi_le_psiFW.proved : AtomPsi_le_psiFW :=
  AtomPsi_le_psiFW_of_row JetRowAtomHolds.proved

theorem PsiFinite_le_psiFW.proved : PsiFinite_le_psiFW :=
  PsiFinite_le_psiFW_of_atom AtomPsi_le_psiFW.proved

end Hyperu.Minorant
