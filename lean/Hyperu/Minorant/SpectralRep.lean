module

public import Hyperu.Minorant.ExactPair
public import Hyperu.Minorant.WaveTaylor
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Exact spectral and Fourier representations of the ansatz inputs.

Proves the exact folded spectral expansions of `finiteProfileColumn`, `minorantP`,
and `slotProfile`, and computes `𝓕 (nodeInput p C) (radiusPoint s)` explicitly as
a finite sum of transformed waves plus fifteen continuous slot integrals.
-/

open Complex MeasureTheory Set
open scoped FourierTransform BigOperators intervalIntegral ComplexConjugate

namespace Hyperu.Minorant

/-! ### 1. Conjugate symmetry and folding on `[-15, 15]` -/

lemma fold_re_sum (a : ℤ → ℂ) (hsym : ∀ j : ℤ, a (-j) = star (a j)) (s : ℝ) :
    (∑ j ∈ Finset.Icc (-15 : ℤ) 15, a j * cexp (I * Real.pi * minorantAtom j * s)).re =
      (∑ j ∈ Finset.range 16,
        foldWeight (j : ℤ) * a (j : ℤ) * cexp (I * Real.pi * minorantAtom (j : ℤ) * s)).re := by
  let f : ℤ → ℂ := fun j => a j * cexp (I * Real.pi * minorantAtom j * s)
  have hf_neg (j : ℤ) : (f (-j)).re = (f j).re := by
    unfold f minorantAtom
    rw [hsym j]
    have hcexp : cexp (I * Real.pi * ((-j : ℤ) : ℝ) / 18 * s) =
        star (cexp (I * Real.pi * (j : ℝ) / 18 * s)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat, Int.cast_neg]
      push_cast
      ring
    have harg' : I * (Real.pi : ℂ) * (((-j : ℤ) : ℝ) / 18 : ℝ) * (s : ℂ) =
        I * (Real.pi : ℂ) * ((-j : ℤ) : ℝ) / 18 * (s : ℂ) := by push_cast; ring
    have harg'' : I * (Real.pi : ℂ) * (((j : ℤ) : ℝ) / 18 : ℝ) * (s : ℂ) =
        I * (Real.pi : ℂ) * (j : ℝ) / 18 * (s : ℂ) := by push_cast; ring
    rw [harg', harg'', hcexp, ← star_mul]
    simp [mul_comm]
  have hsplit : Finset.Icc (-15 : ℤ) 15 =
      insert 0 (((Finset.Icc (1 : ℕ) 15).image (fun j : ℕ => (j : ℤ))) ∪
        ((Finset.Icc (1 : ℕ) 15).image (fun j : ℕ => -(j : ℤ)))) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_trichotomy j 0 with h | rfl | h
      · exact Or.inr (Or.inr ⟨(-j).toNat, ⟨by omega, by omega⟩, by omega⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨j.toNat, ⟨by omega, by omega⟩, by omega⟩)
    · rintro (rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.Icc (1 : ℕ) 15).image (fun j : ℕ => (j : ℤ)))
      ((Finset.Icc (1 : ℕ) 15).image (fun j : ℕ => -(j : ℤ))) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_Icc]
    rintro j ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
    omega
  have h0not : (0 : ℤ) ∉ ((Finset.Icc (1 : ℕ) 15).image (fun j : ℕ => (j : ℤ))) ∪
      ((Finset.Icc (1 : ℕ) 15).image (fun j : ℕ => -(j : ℤ))) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩) <;> omega
  have hrange : Finset.range 16 = insert (0 : ℕ) (Finset.Icc (1 : ℕ) 15) := by decide
  rw [Complex.re_sum, Complex.re_sum]
  change ∑ j ∈ Finset.Icc (-15 : ℤ) 15, (f j).re = _
  rw [hsplit, Finset.sum_insert h0not, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h => by omega),
    Finset.sum_image (fun a _ b _ h => by omega)]
  simp_rw [hf_neg]
  rw [hrange, Finset.sum_insert (by decide : (0 : ℕ) ∉ Finset.Icc (1 : ℕ) 15)]
  have h0 : (foldWeight (((0 : ℕ) : ℤ)) * a ((0 : ℕ) : ℤ) *
      cexp (I * Real.pi * minorantAtom ((0 : ℕ) : ℤ) * s)).re = (f 0).re := by
    simp [foldWeight, f]
  rw [h0]
  have hpos : ∑ x ∈ Finset.Icc (1 : ℕ) 15,
      (foldWeight (x : ℤ) * a (x : ℤ) * cexp (I * Real.pi * minorantAtom (x : ℤ) * s)).re =
      ∑ x ∈ Finset.Icc (1 : ℕ) 15, (f (x : ℤ)).re + ∑ x ∈ Finset.Icc (1 : ℕ) 15, (f (x : ℤ)).re := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx0 : x ≠ 0 := by
      have := (Finset.mem_Icc.mp hx).1
      omega
    have hfw : foldWeight (x : ℤ) = (2 : ℂ) := by simp [foldWeight, hx0]
    rw [hfw]
    change ((2 : ℂ) * a (x : ℤ) * cexp (I * Real.pi * minorantAtom (x : ℤ) * s)).re =
      (f (x : ℤ)).re + (f (x : ℤ)).re
    rw [mul_assoc, show ((2 : ℂ) * f (x : ℤ)).re = 2 * (f (x : ℤ)).re by simp [Complex.mul_re]]
    ring
  rw [hpos]

lemma minorantP_folded_spectral (s : ℝ) :
    minorantP s =
      (∑ j ∈ Finset.range 16,
        foldWeight (j : ℤ) * minorantPCoeff (j : ℤ) *
          cexp (I * Real.pi * minorantAtom (j : ℤ) * s)).re := by
  have hP := congrArg Complex.re (minorantP_fourier s)
  simp only [Complex.ofReal_re] at hP
  rw [hP]
  have htrig : trigEval (foldCoeff residueList) s =
      ∑ j ∈ Finset.Icc (-15 : ℤ) 15,
        minorantPCoeff j * cexp (I * Real.pi * minorantAtom j * s) := by
    unfold trigEval
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold minorantPCoeff freqChar minorantAtom
    congr 2
    push_cast
    ring
  rw [htrig]
  exact fold_re_sum minorantPCoeff minorantPCoeff_conj s

/-! ### 2. Exact spectral expansion of `finiteProfileColumn` -/

private lemma columnCoeff_conj (n : ℝ) (ℓ : ℤ) :
    columnCoeff n (-ℓ) = star (columnCoeff n ℓ) := by
  unfold columnCoeff
  rw [minorantPCoeff_conj, star_mul']
  have hphase : cexp (I * Real.pi * ((-ℓ : ℤ) : ℝ) / 18 * n) =
      star (cexp (I * Real.pi * (ℓ : ℝ) / 18 * n)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat, Int.cast_neg]
    push_cast
    ring
  rw [hphase, mul_comm]

private lemma columnCoeff_supp (n : ℝ) (ℓ : ℤ) (h : ℓ ∉ Set.Icc (-15 : ℤ) 15) :
    columnCoeff n ℓ = 0 := by
  unfold columnCoeff
  have hgt : 15 < ℓ.natAbs := by
    simp only [Set.mem_Icc, not_and, not_le] at h
    omega
  rw [minorantPCoeff_supported ℓ hgt, zero_mul]

private lemma weightedTail_le_neg15 {n : ℕ} (hn : n ∈ shellResidues) {j : ℤ} (hj : j ≤ -15) :
    weightedTail (columnCoeff n) j = 0 := by
  unfold weightedTail
  have hsub : Finset.Icc (-15 : ℤ) 15 ⊆ Finset.Icc (j + 1) 15 ∨ j = -15 := by
    by_cases h15 : j = -15
    · exact Or.inr h15
    · left
      intro ℓ hℓ
      simp only [Finset.mem_Icc] at hℓ ⊢
      omega
  have hsum : ∑ ℓ ∈ Finset.Icc (j + 1) 15, ((ℓ - j : ℤ) : ℂ) * columnCoeff n ℓ =
      ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, ((ℓ - j : ℤ) : ℂ) * columnCoeff n ℓ := by
    rcases hsub with hsub | rfl
    · refine (Finset.sum_subset hsub ?_).symm
      intro ℓ hℓ hnot
      rw [columnCoeff_supp n ℓ (by simpa [Set.mem_Icc, Finset.mem_Icc] using hnot), mul_zero]
    · have h1 : Finset.Icc (-15 : ℤ) 15 = insert (-15 : ℤ) (Finset.Icc (-15 + 1 : ℤ) 15) := by
        decide
      rw [h1, Finset.sum_insert (by decide)]
      simp
  rw [hsum]
  have hexp : ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, ((ℓ - j : ℤ) : ℂ) * columnCoeff n ℓ =
      (∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, (ℓ : ℂ) * columnCoeff n ℓ) -
        (j : ℂ) * ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff n ℓ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    push_cast
    ring
  rw [hexp, column_moment_zero hn, column_sum_zero hn, mul_zero, sub_zero]

private lemma weightedTail_ge_15 (n : ℝ) {j : ℤ} (hj : 15 ≤ j) :
    weightedTail (columnCoeff n) j = 0 := by
  unfold weightedTail
  rw [Finset.Icc_eq_empty_of_lt (by omega : (15 : ℤ) < j + 1), Finset.sum_empty]

private lemma cscMass_conj {n : ℕ} (hn : n ∈ shellResidues) (j : ℤ) :
    cscMass (columnCoeff n) (-j) = star (cscMass (columnCoeff n) j) := by
  unfold cscMass
  rw [Complex.star_def, map_mul, show (starRingEnd ℂ) (-4 : ℂ) = (-4 : ℂ) by
    simp only [map_neg, map_ofNat]]
  congr 1
  rw [← Complex.star_def, star_sum]
  have h1 : ∑ ℓ ∈ Finset.Icc (j + 1) 15, star (((ℓ - j : ℤ) : ℂ) * columnCoeff n ℓ) =
      ∑ k ∈ Finset.Icc (-15 : ℤ) (-j - 1), ((-k - j : ℤ) : ℂ) * columnCoeff n k := by
    refine Finset.sum_nbij (fun ℓ => -ℓ) ?_ ?_ ?_ ?_
    · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ ⊢; omega
    · intro a _ b _ h; exact neg_inj.mp h
    · intro k hk
      simp only [Finset.mem_Icc, Set.mem_image, Finset.mem_coe] at hk ⊢
      exact ⟨-k, by omega, by omega⟩
    · intro ℓ _
      rw [star_mul', ← columnCoeff_conj n ℓ, mul_comm]
      simp [Int.cast_sub, mul_comm]
  rw [h1]
  have hfull : ∑ k ∈ Finset.Icc (-15 : ℤ) 15, ((k + j : ℤ) : ℂ) * columnCoeff n k = 0 := by
    have hexp : ∑ k ∈ Finset.Icc (-15 : ℤ) 15, ((k + j : ℤ) : ℂ) * columnCoeff n k =
        (∑ k ∈ Finset.Icc (-15 : ℤ) 15, (k : ℂ) * columnCoeff n k) +
          (j : ℂ) * ∑ k ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff n k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hexp, column_moment_zero hn, column_sum_zero hn, mul_zero, add_zero]
  by_cases hj : 15 < |j|
  · rcases lt_abs.mp hj with hjpos | hjneg
    · have hA : ∑ ℓ ∈ Finset.Icc (-j + 1) 15, ((ℓ - -j : ℤ) : ℂ) * columnCoeff n ℓ = 0 := by
        simpa only [weightedTail] using weightedTail_le_neg15 hn (by omega : -j ≤ -15)
      have hB : ∑ k ∈ Finset.Icc (-15 : ℤ) (-j - 1), ((-k - j : ℤ) : ℂ) * columnCoeff n k = 0 := by
        rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
      rw [hA, hB]
    · have hA : ∑ ℓ ∈ Finset.Icc (-j + 1) 15, ((ℓ - -j : ℤ) : ℂ) * columnCoeff n ℓ = 0 := by
        simpa only [weightedTail] using weightedTail_ge_15 n (by omega : 15 ≤ -j)
      have hB : ∑ k ∈ Finset.Icc (-15 : ℤ) (-j - 1), ((-k - j : ℤ) : ℂ) * columnCoeff n k = 0 := by
        have hsub : Finset.Icc (-15 : ℤ) 15 ⊆ Finset.Icc (-15 : ℤ) (-j - 1) := by
          intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        rw [← Finset.sum_subset hsub (fun k _ hk => by
          rw [columnCoeff_supp n k (by simpa [Set.mem_Icc, Finset.mem_Icc] using hk), mul_zero])]
        have : ∑ k ∈ Finset.Icc (-15 : ℤ) 15, ((-k - j : ℤ) : ℂ) * columnCoeff n k =
            -(∑ k ∈ Finset.Icc (-15 : ℤ) 15, ((k + j : ℤ) : ℂ) * columnCoeff n k) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          push_cast; ring
        rw [this, hfull, neg_zero]
      rw [hA, hB]
  · have hjle : -15 ≤ j ∧ j ≤ 15 := abs_le.mp (not_lt.mp hj)
    have hpart : Finset.Icc (-15 : ℤ) 15 =
        (Finset.Icc (-15 : ℤ) (-j - 1)) ∪ (insert (-j) (Finset.Icc (-j + 1) 15)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
    have hdisj : Disjoint (Finset.Icc (-15 : ℤ) (-j - 1))
        (insert (-j) (Finset.Icc (-j + 1) 15)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_insert] at hk1 hk2
      omega
    have hnot : (-j : ℤ) ∉ Finset.Icc (-j + 1) 15 := by simp [Finset.mem_Icc]
    rw [hpart, Finset.sum_union hdisj, Finset.sum_insert hnot] at hfull
    have hmid : ((-j + j : ℤ) : ℂ) * columnCoeff n (-j) = 0 := by simp
    rw [hmid, zero_add] at hfull
    have hneg : ∑ k ∈ Finset.Icc (-15 : ℤ) (-j - 1), ((-k - j : ℤ) : ℂ) * columnCoeff n k =
        -(∑ k ∈ Finset.Icc (-15 : ℤ) (-j - 1), ((k + j : ℤ) : ℂ) * columnCoeff n k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hneg]
    have hsub_eq : ∑ ℓ ∈ Finset.Icc (-j + 1) 15, ((ℓ - -j : ℤ) : ℂ) * columnCoeff n ℓ =
        ∑ ℓ ∈ Finset.Icc (-j + 1) 15, ((ℓ + j : ℤ) : ℂ) * columnCoeff n ℓ := by
      refine Finset.sum_congr rfl fun ℓ _ => by congr 2; ring
    rw [hsub_eq]
    linear_combination hfull

private lemma cotMass_conj {n : ℕ} (hn : n ∈ shellResidues) (j : ℤ) :
    cotMass (columnCoeff n) (-j) = star (cotMass (columnCoeff n) j) := by
  unfold cotMass
  rw [star_mul', show star (I : ℂ) = -I by simp [Complex.star_def],
    star_add, ← columnCoeff_conj n j,
    star_mul', show star (2 : ℂ) = (2 : ℂ) by simp, star_sum]
  have h1 : ∑ ℓ ∈ Finset.Icc (j + 1) 15, star (columnCoeff n ℓ) =
      ∑ k ∈ Finset.Icc (-15 : ℤ) (-j - 1), columnCoeff n k := by
    refine Finset.sum_nbij (fun ℓ => -ℓ) ?_ ?_ ?_ ?_
    · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ ⊢; omega
    · intro a _ b _ h; exact neg_inj.mp h
    · intro k hk
      simp only [Finset.mem_Icc, Set.mem_image, Finset.mem_coe] at hk ⊢
      exact ⟨-k, by omega, by omega⟩
    · intro ℓ _
      exact (columnCoeff_conj n ℓ).symm
  rw [h1]
  have hfull := column_sum_zero hn
  by_cases hj : 15 < |j|
  · rcases lt_abs.mp hj with hjpos | hjneg
    · have hzero : columnCoeff n (-j) = 0 :=
        columnCoeff_supp n (-j) (by simp only [Set.mem_Icc, not_and, not_le]; omega)
      have hA : ∑ ℓ ∈ Finset.Icc (-j + 1) 15, columnCoeff n ℓ = 0 := by
        have hsub : Finset.Icc (-15 : ℤ) 15 ⊆ Finset.Icc (-j + 1) 15 := by
          intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        rw [← Finset.sum_subset hsub (fun k _ hk =>
          columnCoeff_supp n k (by simpa [Set.mem_Icc, Finset.mem_Icc] using hk)), hfull]
      have hB : ∑ k ∈ Finset.Icc (-15 : ℤ) (-j - 1), columnCoeff n k = 0 := by
        rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
      simp [hzero, hA, hB]
    · have hzero : columnCoeff n (-j) = 0 :=
        columnCoeff_supp n (-j) (by simp only [Set.mem_Icc, not_and, not_le]; omega)
      have hA : ∑ ℓ ∈ Finset.Icc (-j + 1) 15, columnCoeff n ℓ = 0 := by
        rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
      have hB : ∑ k ∈ Finset.Icc (-15 : ℤ) (-j - 1), columnCoeff n k = 0 := by
        have hsub : Finset.Icc (-15 : ℤ) 15 ⊆ Finset.Icc (-15 : ℤ) (-j - 1) := by
          intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        rw [← Finset.sum_subset hsub (fun k _ hk =>
          columnCoeff_supp n k (by simpa [Set.mem_Icc, Finset.mem_Icc] using hk)), hfull]
      simp [hzero, hA, hB]
  · have hjle : -15 ≤ j ∧ j ≤ 15 := abs_le.mp (not_lt.mp hj)
    have hpart : Finset.Icc (-15 : ℤ) 15 =
        (Finset.Icc (-15 : ℤ) (-j - 1)) ∪ (insert (-j) (Finset.Icc (-j + 1) 15)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
    have hdisj : Disjoint (Finset.Icc (-15 : ℤ) (-j - 1))
        (insert (-j) (Finset.Icc (-j + 1) 15)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_insert] at hk1 hk2
      omega
    have hnot : (-j : ℤ) ∉ Finset.Icc (-j + 1) 15 := by simp [Finset.mem_Icc]
    rw [hpart, Finset.sum_union hdisj, Finset.sum_insert hnot] at hfull
    linear_combination (2 * I) * hfull

private lemma cscMass_poly_identity {n : ℕ} (hn : n ∈ shellResidues) (Y : ℂ) (hY : Y ≠ 0) :
    (Y - 1) ^ 2 * ∑ j ∈ Finset.Icc (-15 : ℤ) 15, cscMass (columnCoeff n) j * Y ^ j =
      -4 * Y * ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff n ℓ * Y ^ ℓ := by
  let a := columnCoeff n
  let w := weightedTail a
  have hsupp : ∀ ℓ : ℤ, 15 < ℓ → a ℓ = 0 := fun ℓ hℓ =>
    columnCoeff_supp n ℓ (by simp [Set.mem_Icc]; omega)
  have h0m16 : w (-16) = 0 := weightedTail_le_neg15 hn (by omega)
  have h0m15 : w (-15) = 0 := weightedTail_le_neg15 hn (by omega)
  have h0p15 : w 15 = 0 := weightedTail_ge_15 n (by omega)
  have h0p16 : w 16 = 0 := weightedTail_ge_15 n (by omega)
  have h1 : ∑ j ∈ Finset.Icc (-15 : ℤ) 15, cscMass a j * Y ^ j =
      -4 * ∑ j ∈ Finset.Icc (-15 : ℤ) 15, w j * Y ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cscMass_eq_weightedTail]; ring
  rw [h1]
  have hmain : (Y - 1) ^ 2 * ∑ j ∈ Finset.Icc (-15 : ℤ) 15, w j * Y ^ j =
      Y * ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, a ℓ * Y ^ ℓ := by
    have hexp : (Y - 1) ^ 2 * ∑ j ∈ Finset.Icc (-15 : ℤ) 15, w j * Y ^ j =
        (∑ j ∈ Finset.Icc (-15 : ℤ) 15, w j * Y ^ (j + 2)) -
        2 * (∑ j ∈ Finset.Icc (-15 : ℤ) 15, w j * Y ^ (j + 1)) +
        (∑ j ∈ Finset.Icc (-15 : ℤ) 15, w j * Y ^ j) := by
      have hsq : (Y - 1) ^ 2 = Y ^ 2 - 2 * Y + 1 := by ring
      rw [hsq, add_mul, sub_mul, one_mul, mul_assoc, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [zpow_add₀ hY, show Y ^ (2 : ℤ) = Y ^ 2 by norm_cast]; ring
        · congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [zpow_add₀ hY, zpow_one]; ring
    rw [hexp]
    have hS2 : ∑ j ∈ Finset.Icc (-15 : ℤ) 15, w j * Y ^ (j + 2) =
        ∑ k ∈ Finset.Icc (-14 : ℤ) 16, w (k - 2) * Y ^ k := by
      have hre : ∑ j ∈ Finset.Icc (-15 : ℤ) 15, w j * Y ^ (j + 2) =
          ∑ k ∈ Finset.Icc (-13 : ℤ) 17, w (k - 2) * Y ^ k := by
        refine Finset.sum_nbij (fun j => j + 2) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro a _ b _ h; dsimp at h; omega
        · intro k hk; simp only [Finset.mem_Icc, Set.mem_image, Finset.mem_coe] at hk ⊢
          exact ⟨k - 2, by omega, by omega⟩
        · intro j _; simp
      rw [hre]
      have h17 : Finset.Icc (-13 : ℤ) 17 = insert 17 (Finset.Icc (-13 : ℤ) 16) := by decide
      have h14 : Finset.Icc (-14 : ℤ) 16 = insert (-14) (Finset.Icc (-13 : ℤ) 16) := by decide
      rw [h17, Finset.sum_insert (by decide), h14, Finset.sum_insert (by decide)]
      norm_num [h0m16, h0p15]
    have hS1 : ∑ j ∈ Finset.Icc (-15 : ℤ) 15, w j * Y ^ (j + 1) =
        ∑ k ∈ Finset.Icc (-14 : ℤ) 16, w (k - 1) * Y ^ k := by
      refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a _ b _ h; dsimp at h; omega
      · intro k hk; simp only [Finset.mem_Icc, Set.mem_image, Finset.mem_coe] at hk ⊢
        exact ⟨k - 1, by omega, by omega⟩
      · intro j _; simp
    have hS0 : ∑ j ∈ Finset.Icc (-15 : ℤ) 15, w j * Y ^ j =
        ∑ k ∈ Finset.Icc (-14 : ℤ) 16, w k * Y ^ k := by
      have hL : Finset.Icc (-15 : ℤ) 15 = insert (-15) (Finset.Icc (-14 : ℤ) 15) := by decide
      have hR : Finset.Icc (-14 : ℤ) 16 = insert 16 (Finset.Icc (-14 : ℤ) 15) := by decide
      rw [hL, Finset.sum_insert (by decide), hR, Finset.sum_insert (by decide)]
      simp [h0m15, h0p16]
    rw [hS2, hS1, hS0, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hcomb : ∑ k ∈ Finset.Icc (-14 : ℤ) 16,
        (w (k - 2) * Y ^ k - 2 * (w (k - 1) * Y ^ k) + w k * Y ^ k) =
        ∑ k ∈ Finset.Icc (-14 : ℤ) 16, a (k - 1) * Y ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdiff := weightedTail_secondDiff a hsupp k
      change w k - 2 * w (k - 1) + w (k - 2) = a (k - 1) at hdiff
      linear_combination hdiff * Y ^ k
    rw [hcomb, Finset.mul_sum]
    refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro a _ b _ h; dsimp at h; omega
    · intro ℓ hℓ; simp only [Finset.mem_Icc, Set.mem_image, Finset.mem_coe] at hℓ ⊢
      exact ⟨ℓ + 1, by omega, by omega⟩
    · intro k _
      rw [show k = (k - 1) + 1 by ring, zpow_add₀ hY, zpow_one]
      ring
  linear_combination (-4 : ℂ) * hmain

private lemma cotMass_poly_identity {n : ℕ} (hn : n ∈ shellResidues) (Y : ℂ) (hY : Y ≠ 0) :
    (Y - 1) * ∑ j ∈ Finset.Icc (-15 : ℤ) 15, cotMass (columnCoeff n) j * Y ^ j =
      I * (Y + 1) * ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff n ℓ * Y ^ ℓ := by
  let a := columnCoeff n
  have hfull : ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, a ℓ = 0 := column_sum_zero hn
  have hstep (k : ℤ) (hk : k ∈ Finset.Icc (-14 : ℤ) 15) :
      cotMass a (k - 1) - cotMass a k = I * (a (k - 1) + a k) := by
    unfold cotMass
    have hsplit : Finset.Icc ((k - 1) + 1) 15 = insert k (Finset.Icc (k + 1) 15) := by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert] at hk ⊢; omega
    have hnot : k ∉ Finset.Icc (k + 1) 15 := by simp [Finset.mem_Icc]
    rw [hsplit, Finset.sum_insert hnot]
    ring
  have hm15 : cotMass a (-15) = -I * a (-15) := by
    unfold cotMass
    have h1 : Finset.Icc (-15 : ℤ) 15 = insert (-15) (Finset.Icc (-15 + 1 : ℤ) 15) := by decide
    rw [h1, Finset.sum_insert (by decide)] at hfull
    linear_combination (2 * I) * hfull
  have hp15 : cotMass a 15 = I * a 15 := by
    unfold cotMass
    rw [Finset.Icc_eq_empty_of_lt (by omega : (15 : ℤ) < 15 + 1), Finset.sum_empty]
    ring
  have hexp : (Y - 1) * ∑ j ∈ Finset.Icc (-15 : ℤ) 15, cotMass a j * Y ^ j =
      (∑ j ∈ Finset.Icc (-15 : ℤ) 15, cotMass a j * Y ^ (j + 1)) -
        ∑ j ∈ Finset.Icc (-15 : ℤ) 15, cotMass a j * Y ^ j := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zpow_add₀ hY, zpow_one]; ring
  rw [hexp]
  have hS1 : ∑ j ∈ Finset.Icc (-15 : ℤ) 15, cotMass a j * Y ^ (j + 1) =
      cotMass a 15 * Y ^ (16 : ℤ) +
        ∑ k ∈ Finset.Icc (-14 : ℤ) 15, cotMass a (k - 1) * Y ^ k := by
    have hre : ∑ j ∈ Finset.Icc (-15 : ℤ) 15, cotMass a j * Y ^ (j + 1) =
        ∑ k ∈ Finset.Icc (-14 : ℤ) 16, cotMass a (k - 1) * Y ^ k := by
      refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a _ b _ h; dsimp at h; omega
      · intro k hk; simp only [Finset.mem_Icc, Set.mem_image, Finset.mem_coe] at hk ⊢
        exact ⟨k - 1, by omega, by omega⟩
      · intro j _; simp
    rw [hre]
    have h16 : Finset.Icc (-14 : ℤ) 16 = insert 16 (Finset.Icc (-14 : ℤ) 15) := by decide
    rw [h16, Finset.sum_insert (by decide)]
    norm_num
  have hS0 : ∑ j ∈ Finset.Icc (-15 : ℤ) 15, cotMass a j * Y ^ j =
      cotMass a (-15) * Y ^ (-15 : ℤ) +
        ∑ k ∈ Finset.Icc (-14 : ℤ) 15, cotMass a k * Y ^ k := by
    have h15 : Finset.Icc (-15 : ℤ) 15 = insert (-15) (Finset.Icc (-14 : ℤ) 15) := by decide
    rw [h15, Finset.sum_insert (by decide)]
  rw [hS1, hS0]
  have hdiff : (cotMass a 15 * Y ^ (16 : ℤ) +
        ∑ k ∈ Finset.Icc (-14 : ℤ) 15, cotMass a (k - 1) * Y ^ k) -
      (cotMass a (-15) * Y ^ (-15 : ℤ) +
        ∑ k ∈ Finset.Icc (-14 : ℤ) 15, cotMass a k * Y ^ k) =
      I * a 15 * Y ^ (16 : ℤ) + I * a (-15) * Y ^ (-15 : ℤ) +
        ∑ k ∈ Finset.Icc (-14 : ℤ) 15, I * (a (k - 1) + a k) * Y ^ k := by
    have hsub : (∑ k ∈ Finset.Icc (-14 : ℤ) 15, cotMass a (k - 1) * Y ^ k) -
        (∑ k ∈ Finset.Icc (-14 : ℤ) 15, cotMass a k * Y ^ k) =
        ∑ k ∈ Finset.Icc (-14 : ℤ) 15, I * (a (k - 1) + a k) * Y ^ k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← sub_mul, hstep k hk]
    rw [hp15, hm15]
    linear_combination hsub
  rw [hdiff]
  have hR : I * (Y + 1) * ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, a ℓ * Y ^ ℓ =
      (∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, I * a ℓ * Y ^ (ℓ + 1)) +
        ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, I * a ℓ * Y ^ ℓ := by
    rw [mul_add, mul_one, add_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [zpow_add₀ hY, zpow_one]; ring
    · refine Finset.sum_congr rfl fun ℓ _ => by ring
  rw [hR]
  have hR1 : ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, I * a ℓ * Y ^ (ℓ + 1) =
      I * a 15 * Y ^ (16 : ℤ) + ∑ k ∈ Finset.Icc (-14 : ℤ) 15, I * a (k - 1) * Y ^ k := by
    have hre : ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, I * a ℓ * Y ^ (ℓ + 1) =
        ∑ k ∈ Finset.Icc (-14 : ℤ) 16, I * a (k - 1) * Y ^ k := by
      refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a _ b _ h; dsimp at h; omega
      · intro k hk; simp only [Finset.mem_Icc, Set.mem_image, Finset.mem_coe] at hk ⊢
        exact ⟨k - 1, by omega, by omega⟩
      · intro j _; simp
    rw [hre]
    have h16 : Finset.Icc (-14 : ℤ) 16 = insert 16 (Finset.Icc (-14 : ℤ) 15) := by decide
    rw [h16, Finset.sum_insert (by decide)]
    norm_num
  have hR0 : ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, I * a ℓ * Y ^ ℓ =
      I * a (-15) * Y ^ (-15 : ℤ) + ∑ k ∈ Finset.Icc (-14 : ℤ) 15, I * a k * Y ^ k := by
    have h15 : Finset.Icc (-15 : ℤ) 15 = insert (-15) (Finset.Icc (-14 : ℤ) 15) := by decide
    rw [h15, Finset.sum_insert (by decide)]
  rw [hR1, hR0]
  have hsum_add : ∑ k ∈ Finset.Icc (-14 : ℤ) 15, I * (a (k - 1) + a k) * Y ^ k =
      (∑ k ∈ Finset.Icc (-14 : ℤ) 15, I * a (k - 1) * Y ^ k) +
        ∑ k ∈ Finset.Icc (-14 : ℤ) 15, I * a k * Y ^ k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum_add]
  ring

private lemma dense_sin_ne_zero (n : ℕ) :
    Dense {s : ℝ | Real.sin (minorantKappa * (s - n)) ≠ 0} := by
  rw [Metric.dense_iff]
  intro s r hr
  by_cases hs : Real.sin (minorantKappa * (s - n)) ≠ 0
  · exact ⟨s, Metric.mem_ball_self hr, hs⟩
  · push_neg at hs
    let δ := min (r / 2) 1
    have hδpos : 0 < δ := lt_min (half_pos hr) one_pos
    have hδlt : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hδle : δ ≤ 1 := min_le_right _ _
    refine ⟨s + δ, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδpos]
      exact hδlt
    · show Real.sin (minorantKappa * (s + δ - n)) ≠ 0
      have harg : minorantKappa * (s + δ - n) = minorantKappa * (s - n) + minorantKappa * δ := by
        ring
      rw [harg, Real.sin_add, hs, zero_mul, zero_add]
      have hcos : Real.cos (minorantKappa * (s - n)) ≠ 0 := by
        intro hc
        have := Real.sin_sq_add_cos_sq (minorantKappa * (s - n))
        rw [hs, hc] at this
        norm_num at this
      have hsin : Real.sin (minorantKappa * δ) ≠ 0 := by
        refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
        · exact mul_pos (div_pos Real.pi_pos (by norm_num)) hδpos
        · unfold minorantKappa
          nlinarith [Real.pi_pos, hδle]
      exact mul_ne_zero hcos hsin

theorem finiteProfileColumn_spectral {n : ℕ} (hn : n ∈ shellResidues) (c d s : ℝ) :
    finiteProfileColumn n c d s =
      (∑ j ∈ Finset.range 16,
        ((c : ℂ) * columnCsc (j : ℤ) n + (d : ℂ) * columnCot (j : ℤ) n) *
          cexp (I * Real.pi * minorantAtom (j : ℤ) * s)).re := by
  have hcontL : Continuous (finiteProfileColumn n c d) := by
    unfold finiteProfileColumn sineFactor
    fun_prop
  have hcontR : Continuous fun s : ℝ =>
      (∑ j ∈ Finset.range 16,
        ((c : ℂ) * columnCsc (j : ℤ) n + (d : ℂ) * columnCot (j : ℤ) n) *
          cexp (I * Real.pi * minorantAtom (j : ℤ) * s)).re := by
    fun_prop
  refine congrFun (hcontL.ext_on (dense_sin_ne_zero n) hcontR ?_) s
  intro t ht
  change Real.sin (minorantKappa * (t - n)) ≠ 0 at ht
  rw [finiteProfileColumn_off_pole hn c d t ht]
  let θ : ℂ := ((minorantKappa * (t - n) : ℝ) : ℂ)
  have hsinθ : Complex.sin θ ≠ 0 := by
    rw [show Complex.sin θ = (Real.sin (minorantKappa * (t - n)) : ℂ) from (Complex.ofReal_sin _).symm]
    exact Complex.ofReal_ne_zero.mpr ht
  let Y : ℂ := waveY θ
  have hY0 : Y ≠ 0 := waveY_ne_zero θ
  have hY1 : Y - 1 ≠ 0 := sub_ne_zero.mpr (waveY_ne_one hsinθ)
  have hYj (j : ℤ) : Y ^ j = cexp (I * Real.pi * minorantAtom j * (t - n)) := by
    unfold Y waveY θ minorantKappa minorantAtom
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hP : (minorantP t : ℂ) = ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff n ℓ * Y ^ ℓ := by
    rw [minorantP_fourier t]
    unfold trigEval
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hYj ℓ]
    unfold columnCoeff minorantPCoeff freqChar minorantAtom
    rw [mul_assoc (foldCoeff residueList ℓ), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hcsc : (minorantP t : ℂ) / (Complex.sin θ) ^ 2 =
      ∑ j ∈ Finset.Icc (-15 : ℤ) 15, cscMass (columnCoeff n) j * Y ^ j := by
    have h1 := cscMass_poly_identity hn Y hY0
    have h2 := cscSq_of_waveY hsinθ
    rw [← hP] at h1
    have hden2 : (Y - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hY1
    have h3 : ∑ j ∈ Finset.Icc (-15 : ℤ) 15, cscMass (columnCoeff n) j * Y ^ j =
        (-4 * Y / (Y - 1) ^ 2) * (minorantP t : ℂ) := by
      apply mul_left_cancel₀ hden2
      rw [h1]
      field_simp [hden2]
    rw [h3, ← h2]
    ring
  have hcot : (minorantP t : ℂ) * Complex.cos θ / Complex.sin θ =
      ∑ j ∈ Finset.Icc (-15 : ℤ) 15, cotMass (columnCoeff n) j * Y ^ j := by
    have h1 := cotMass_poly_identity hn Y hY0
    have h2 := cot_of_waveY hsinθ
    rw [← hP] at h1
    have h3 : ∑ j ∈ Finset.Icc (-15 : ℤ) 15, cotMass (columnCoeff n) j * Y ^ j =
        (I * (Y + 1) / (Y - 1)) * (minorantP t : ℂ) := by
      apply mul_left_cancel₀ hY1
      rw [h1]
      field_simp [hY1]
    rw [h3, ← h2, Complex.cot]
    ring
  let a : ℤ → ℂ := fun j =>
    (c : ℂ) * (minorantKappa : ℂ) ^ 2 *
        (cexp (-I * Real.pi * (j : ℝ) / 18 * n) * cscMass (columnCoeff n) j) +
      (d : ℂ) * (minorantKappa : ℂ) *
        (cexp (-I * Real.pi * (j : ℝ) / 18 * n) * cotMass (columnCoeff n) j)
  have hfullC : ((c * minorantKappa ^ 2 * minorantP t / Real.sin (minorantKappa * (t - n)) ^ 2 +
      d * minorantKappa * minorantP t * Real.cos (minorantKappa * (t - n)) /
        Real.sin (minorantKappa * (t - n)) : ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc (-15 : ℤ) 15, a j * cexp (I * Real.pi * minorantAtom j * t) := by
    have hθ_eq : (minorantKappa : ℂ) * ((t : ℂ) - (n : ℂ)) = θ := by
      unfold θ; push_cast; ring
    push_cast
    rw [hθ_eq]
    have hL : (c : ℂ) * (minorantKappa : ℂ) ^ 2 * (minorantP t : ℂ) / Complex.sin θ ^ 2 +
        (d : ℂ) * (minorantKappa : ℂ) * (minorantP t : ℂ) * Complex.cos θ / Complex.sin θ =
        (c : ℂ) * (minorantKappa : ℂ) ^ 2 * ((minorantP t : ℂ) / Complex.sin θ ^ 2) +
        (d : ℂ) * (minorantKappa : ℂ) * ((minorantP t : ℂ) * Complex.cos θ / Complex.sin θ) := by
      ring
    rw [hL, hcsc, hcot, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hYj j]
    have hph : cexp (-I * Real.pi * (j : ℝ) / 18 * n) * cexp (I * Real.pi * minorantAtom j * t) =
        cexp (I * Real.pi * minorantAtom j * (t - n)) := by
      rw [← Complex.exp_add]
      congr 1
      unfold minorantAtom
      push_cast
      ring
    unfold a
    linear_combination ((c : ℂ) * (minorantKappa : ℂ) ^ 2 * cscMass (columnCoeff n) j +
      (d : ℂ) * (minorantKappa : ℂ) * cotMass (columnCoeff n) j) * hph.symm
  have hre := congrArg Complex.re hfullC
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  have hsym : ∀ j : ℤ, a (-j) = star (a j) := by
    intro j
    unfold a
    have hph : cexp (-I * Real.pi * ((-j : ℤ) : ℝ) / 18 * n) =
        star (cexp (-I * Real.pi * (j : ℝ) / 18 * n)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
        map_natCast, Int.cast_neg]
      push_cast
      ring
    rw [hph, cscMass_conj hn j, cotMass_conj hn j]
    simp only [star_add, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]
  rw [fold_re_sum a hsym t]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [columnCsc_eq_mass, columnCot_eq_mass]
  unfold a
  push_cast
  ring

/-! ### 3. Exact Fourier transform of `profileWave` on elementary waves and slots -/

private lemma waveLambda_neg (k t : ℝ) : waveLambda k (-t) = star (waveLambda k t) := by
  unfold waveLambda
  simp [Complex.star_def, Complex.conj_I, Complex.conj_ofReal]

private lemma waveZeta_neg_mul_I (k v t : ℝ) :
    I * Real.pi * waveZeta k v (-t) = star (I * Real.pi * waveZeta k v t) := by
  unfold waveZeta waveX
  simp [Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem fourier_profileWave_exp {k : ℝ} (hk : 0 < k) (a : ℂ) (t v s : ℝ) (hs : 0 ≤ s) :
    Real.exp (Real.pi * v * s) *
      (𝓕 (profileWave k hk (fun r => (a * cexp (I * Real.pi * t * r)).re)) (radiusPoint s)).re =
      (a * waveLambda k t * cexp (I * Real.pi * waveZeta k v t * s)).re := by
  have hp : (fun r : ℝ => (a * cexp (I * Real.pi * t * r)).re).HasTemperateGrowth := by
    have h1 : (fun r : ℝ => cexp (I * Real.pi * t * r)).HasTemperateGrowth := by
      have hcomp : (fun r : ℝ => cexp (I * Real.pi * t * r)) =
          (fun r : ℝ => cexp ((r : ℂ) * I)) ∘ (fun r : ℝ => Real.pi * t * r) := by
        funext r; simp only [Function.comp_apply]; congr 1; push_cast; ring
      rw [hcomp]
      exact Complex.hasTemperateGrowth_exp_mul_I.comp
        ((Function.HasTemperateGrowth.const (Real.pi * t)).mul Function.HasTemperateGrowth.id)
    exact Complex.hasTemperateGrowth_re.comp ((Function.HasTemperateGrowth.const a).mul h1)
  have hpw : profileWave k hk (fun r => (a * cexp (I * Real.pi * t * r)).re) =
      ((1 / 2 : ℂ) • (a • waveSchwartz k t hk + star a • waveSchwartz k (-t) hk)) := by
    ext x
    rw [profileWave_apply hk hp x]
    simp only [SchwartzMap.smul_apply, SchwartzMap.add_apply, waveSchwartz_apply, smul_eq_mul,
      gaussC, waveParam]
    have hre : ((a * cexp (I * Real.pi * t * minorantS x)).re : ℂ) =
        (a * cexp (I * Real.pi * t * minorantS x) +
          star (a * cexp (I * Real.pi * t * minorantS x))) / 2 := by
      simpa [Complex.star_def] using Complex.re_eq_add_conj (a * cexp (I * Real.pi * t * minorantS x))
    rw [Complex.ofReal_mul, hre, Complex.ofReal_exp]
    have hconj : star (a * cexp (I * Real.pi * t * minorantS x)) =
        star a * cexp (-I * Real.pi * t * minorantS x) := by
      rw [Complex.star_def, map_mul, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj]
    have h1 : cexp (I * Real.pi * t * minorantS x) *
        cexp ((-(Real.pi * k) * minorantS x : ℝ) : ℂ) =
        cexp (-(Real.pi : ℂ) * (triB * (k - I * t)) * ‖x‖ ^ 2) := by
      rw [← Complex.exp_add]
      congr 1
      unfold minorantS
      push_cast
      ring
    have h2 : cexp (-I * Real.pi * t * minorantS x) *
        cexp ((-(Real.pi * k) * minorantS x : ℝ) : ℂ) =
        cexp (-(Real.pi : ℂ) * (triB * (k - I * (-t : ℝ))) * ‖x‖ ^ 2) := by
      rw [← Complex.exp_add]
      congr 1
      unfold minorantS
      push_cast
      ring
    linear_combination (1 / 2 : ℂ) * a * h1 + (1 / 2 : ℂ) * star a * h2
  rw [hpw]
  have hF : 𝓕 ((1 / 2 : ℂ) • (a • waveSchwartz k t hk + star a • waveSchwartz k (-t) hk))
      (radiusPoint s) =
      (1 / 2 : ℂ) * (a * 𝓕 (gaussC (waveParam k t)) (radiusPoint s) +
        star a * 𝓕 (gaussC (waveParam k (-t))) (radiusPoint s)) := by
    rw [FourierSMul.fourier_smul, FourierAdd.fourier_add, FourierSMul.fourier_smul,
      FourierSMul.fourier_smul]
    simp only [smul_apply, add_apply, smul_eq_mul, SchwartzMap.fourier_coe]
    have hfun (τ : ℝ) : (waveSchwartz k τ hk : Plane → ℂ) = gaussC (waveParam k τ) := by
      ext y; exact waveSchwartz_apply k τ hk y
    rw [hfun t, hfun (-t)]
  rw [hF, fourier_wave hk, fourier_wave hk]
  have hwave (τ : ℝ) :
      (waveParam k τ)⁻¹ * gaussC (waveParam k τ)⁻¹ (radiusPoint s) =
        waveLambda k τ * (Real.exp (-(Real.pi * v) * s) : ℂ) *
          cexp (I * Real.pi * waveZeta k v τ * s) := by
    rw [gaussC, damping_exponent hk v (radiusPoint s), ← waveLambda_eq hk]
    have hrad : (triB : ℂ) * ‖radiusPoint s‖ ^ 2 = (s : ℂ) := by
      exact_mod_cast minorantS_radiusPoint hs
    rw [hrad, Complex.exp_add, Complex.ofReal_exp]
    push_cast
    ring
  rw [hwave t, hwave (-t)]
  set z := a * waveLambda k t * cexp (I * Real.pi * waveZeta k v t * s)
  have hconj2 : star a * (waveLambda k (-t) * (Real.exp (-(Real.pi * v) * s) : ℂ) *
        cexp (I * Real.pi * waveZeta k v (-t) * s)) =
      (Real.exp (-(Real.pi * v) * s) : ℂ) * star z := by
    rw [waveLambda_neg, waveZeta_neg_mul_I]
    have hexp : cexp (star (I * Real.pi * waveZeta k v t) * (s : ℂ)) =
        star (cexp (I * Real.pi * waveZeta k v t * (s : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.star_def, Complex.conj_ofReal]
    rw [hexp]
    simp only [z, star_mul']
    ring
  have h1' : a * (waveLambda k t * (Real.exp (-(Real.pi * v) * s) : ℂ) *
        cexp (I * Real.pi * waveZeta k v t * s)) =
      (Real.exp (-(Real.pi * v) * s) : ℂ) * z := by
    simp only [z]; ring
  rw [h1', hconj2]
  have hsum : (1 / 2 : ℂ) * ((Real.exp (-(Real.pi * v) * s) : ℂ) * z +
      (Real.exp (-(Real.pi * v) * s) : ℂ) * star z) =
      (Real.exp (-(Real.pi * v) * s) : ℂ) * ((z.re : ℂ)) := by
    have hre := Complex.re_eq_add_conj z
    simp only [Complex.star_def]
    linear_combination -(Real.exp (-(Real.pi * v) * s) : ℂ) * hre
  rw [hsum, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc, ← Real.exp_add]
  have hzero : Real.pi * v * s + -(Real.pi * v) * s = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul]

lemma profileWave_add {k : ℝ} (hk : 0 < k) {f g : ℝ → ℝ}
    (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) :
    profileWave k hk (fun s => f s + g s) = profileWave k hk f + profileWave k hk g := by
  ext x
  have hfg : (fun s => f s + g s).HasTemperateGrowth := hf.add hg
  rw [add_apply, profileWave_apply hk hfg, profileWave_apply hk hf, profileWave_apply hk hg]
  push_cast
  ring

lemma profileWave_sum {ι : Type*} {k : ℝ} (hk : 0 < k) (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, (f i).HasTemperateGrowth) :
    profileWave k hk (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, profileWave k hk (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext x
    simp only [Finset.sum_empty]
    rw [profileWave_apply hk (Function.HasTemperateGrowth.const 0)]
    simp
  | @insert a S ha ih =>
    have hfa : (f a).HasTemperateGrowth := hf a (Finset.mem_insert_self a S)
    have hfS : (fun s => ∑ i ∈ S, f i s).HasTemperateGrowth :=
      Function.HasTemperateGrowth.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [profileWave_add hk hfa hfS, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma exp_re_temperate (a : ℂ) (t : ℝ) :
    (fun r : ℝ => (a * cexp (I * Real.pi * t * r)).re).HasTemperateGrowth := by
  have h1 : (fun r : ℝ => cexp (I * Real.pi * t * r)).HasTemperateGrowth := by
    have hcomp : (fun r : ℝ => cexp (I * Real.pi * t * r)) =
        (fun r : ℝ => cexp ((r : ℂ) * I)) ∘ (fun r : ℝ => Real.pi * t * r) := by
      funext r; simp only [Function.comp_apply]; congr 1; push_cast; ring
    rw [hcomp]
    exact Complex.hasTemperateGrowth_exp_mul_I.comp
      ((Function.HasTemperateGrowth.const (Real.pi * t)).mul Function.HasTemperateGrowth.id)
  exact Complex.hasTemperateGrowth_re.comp ((Function.HasTemperateGrowth.const a).mul h1)

private lemma fourier_finset_sum {ι : Type*} (S : Finset ι) (f : ι → SchwartzMap Plane ℂ) :
    𝓕 (∑ i ∈ S, f i) = ∑ i ∈ S, 𝓕 (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext x
    simp [SchwartzMap.fourier_coe]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FourierAdd.fourier_add, ih]

theorem fourier_profileWave_finiteProfileColumn {n : ℕ} (hn : n ∈ shellResidues)
    (c d v s : ℝ) (hs : 0 ≤ s) :
    Real.exp (Real.pi * v * s) *
      (𝓕 (profileWave minorantHH (by norm_num [minorantHH]) (finiteProfileColumn n c d))
        (radiusPoint s)).re =
      (∑ j ∈ Finset.range 16,
        ((c : ℂ) * columnCsc (j : ℤ) n + (d : ℂ) * columnCot (j : ℤ) n) *
          waveLambda minorantHH (minorantAtom (j : ℤ)) *
          cexp (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ)) * s)).re := by
  have hk : (0 : ℝ) < minorantHH := by norm_num [minorantHH]
  have hfun : finiteProfileColumn n c d = fun (r : ℝ) =>
      ∑ j ∈ Finset.range 16,
        (((c : ℂ) * columnCsc (j : ℤ) n + (d : ℂ) * columnCot (j : ℤ) n) *
          cexp (I * Real.pi * minorantAtom (j : ℤ) * r)).re := by
    funext r
    rw [finiteProfileColumn_spectral hn c d r, Complex.re_sum]
  rw [hfun, profileWave_sum hk _ _ (fun j _ => exp_re_temperate _ _), fourier_finset_sum]
  simp only [SchwartzMap.sum_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact fourier_profileWave_exp hk _ _ v s hs

theorem fourier_profileWave_minorantP (C v s : ℝ) (hs : 0 ≤ s) :
    Real.exp (Real.pi * v * s) *
      (𝓕 (profileWave minorantH (by norm_num [minorantH]) (fun r => C * minorantP r))
        (radiusPoint s)).re =
      (∑ j ∈ Finset.range 16,
        ((C : ℂ) * foldWeight (j : ℤ) * minorantPCoeff (j : ℤ)) *
          waveLambda minorantH (minorantAtom (j : ℤ)) *
          cexp (I * Real.pi * waveZeta minorantH v (minorantAtom (j : ℤ)) * s)).re := by
  have hk : (0 : ℝ) < minorantH := by norm_num [minorantH]
  have hfun : (fun r : ℝ => C * minorantP r) = fun (r : ℝ) =>
      ∑ j ∈ Finset.range 16,
        (((C : ℂ) * foldWeight (j : ℤ) * minorantPCoeff (j : ℤ)) *
          cexp (I * Real.pi * minorantAtom (j : ℤ) * r)).re := by
    funext r
    rw [minorantP_folded_spectral r, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : C * (foldWeight (j : ℤ) * minorantPCoeff (j : ℤ) *
        cexp (I * Real.pi * minorantAtom (j : ℤ) * r)).re =
        ((C : ℂ) * (foldWeight (j : ℤ) * minorantPCoeff (j : ℤ) *
          cexp (I * Real.pi * minorantAtom (j : ℤ) * r))).re := by
      simp [Complex.mul_re]
    rw [hmul]
    congr 1
    ring
  rw [hfun, profileWave_sum hk _ _ (fun j _ => exp_re_temperate _ _), fourier_finset_sum]
  simp only [SchwartzMap.sum_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact fourier_profileWave_exp hk _ _ v s hs

/-! ### 4. Slot profile as an interval integral and its Fourier transform via Fubini -/

lemma slotProfile_eq_integral (p : NodeList) (j : ℤ) (s : ℝ) :
    slotProfile p j s =
      (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity p j t * cexp (I * Real.pi * t * s)).re := by
  have hab : minorantAtom (j - 1) ≤ minorantAtom j := by
    unfold minorantAtom; push_cast; linarith
  unfold slotProfile
  rw [Real.fourier_eq']
  have hind : ∫ t : ℝ, cexp (↑(-2 * Real.pi * inner ℝ t (-s / 2)) * I) •
      (Icc (minorantAtom (j - 1)) (minorantAtom j)).indicator (slotDensity p j) t =
      ∫ t in Icc (minorantAtom (j - 1)) (minorantAtom j),
        slotDensity p j t * cexp (I * Real.pi * t * s) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Icc (minorantAtom (j - 1)) (minorantAtom j)
    · simp only [Set.indicator_of_mem ht, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [mul_comm]
      congr 2
      push_cast
      ring
    · simp [Set.indicator_of_notMem ht]
  rw [hind, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

lemma fourier_profileWave_slotProfile (p : NodeList) (j : ℤ) (v s : ℝ) (hs : 0 ≤ s) :
    Real.exp (Real.pi * v * s) *
      (𝓕 (profileWave minorantH (by norm_num [minorantH]) (slotProfile p j))
        (radiusPoint s)).re =
      (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity p j t * waveLambda minorantH t *
          cexp (I * Real.pi * waveZeta minorantH v t * s)).re := by
  have hk : (0 : ℝ) < minorantH := by norm_num [minorantH]
  have hab : minorantAtom (j - 1) ≤ minorantAtom j := by
    unfold minorantAtom; push_cast; linarith
  let a := minorantAtom (j - 1)
  let b := minorantAtom j
  let g := slotDensity p j
  have hg : Continuous g := slotDensity_continuous p j
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  have hpt (x : Plane) :
      profileWave minorantH hk (slotProfile p j) x =
        ∫ t in Icc a b,
          (1 / 2 : ℂ) * (g t * gaussC (waveParam minorantH t) x +
            star (g t) * gaussC (waveParam minorantH (-t)) x) := by
    rw [profileWave_apply hk (slotProfile_temperate p j) x, slotProfile_eq_integral p j (minorantS x)]
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hint : IntegrableOn (fun t => g t * cexp (I * Real.pi * t * minorantS x)) (Icc a b) :=
      (hg.mul (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc
    have hre : ((∫ t in Icc a b, g t * cexp (I * Real.pi * t * minorantS x)).re : ℂ) =
        ∫ t in Icc a b, ((g t * cexp (I * Real.pi * t * minorantS x)).re : ℂ) := by
      have h1 := Complex.reCLM.integral_comp_comm hint
      have h2 := Complex.ofRealCLM.integral_comp_comm (Complex.reCLM.integrable_comp hint)
      exact (h2.trans (congrArg Complex.ofRealCLM h1)).symm
    rw [Complex.ofReal_mul, hre, ← MeasureTheory.integral_mul_const]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    have hre_pt : ((g t * cexp (I * Real.pi * t * minorantS x)).re : ℂ) =
        (g t * cexp (I * Real.pi * t * minorantS x) +
          star (g t) * cexp (-I * Real.pi * t * minorantS x)) / 2 := by
      have h0 := Complex.re_eq_add_conj (g t * cexp (I * Real.pi * t * minorantS x))
      have hconj : (starRingEnd ℂ) (g t * cexp (I * Real.pi * t * minorantS x)) =
          star (g t) * cexp (-I * Real.pi * t * minorantS x) := by
        rw [map_mul, ← Complex.exp_conj]
        congr 1
        congr 1
        simp [Complex.conj_I, Complex.conj_ofReal]
      rw [hconj] at h0
      exact h0
    rw [hre_pt, Complex.ofReal_exp]
    simp only [gaussC, waveParam]
    have h1 : cexp (I * Real.pi * t * minorantS x) *
        cexp ((-(Real.pi * (minorantH : ℝ)) * minorantS x : ℝ) : ℂ) =
        cexp (-(Real.pi : ℂ) * (triB * ((minorantH : ℝ) - I * t)) * ‖x‖ ^ 2) := by
      rw [← Complex.exp_add]; congr 1; unfold minorantS; push_cast; ring
    have h2 : cexp (-I * Real.pi * t * minorantS x) *
        cexp ((-(Real.pi * (minorantH : ℝ)) * minorantS x : ℝ) : ℂ) =
        cexp (-(Real.pi : ℂ) * (triB * ((minorantH : ℝ) - I * (-t : ℝ))) * ‖x‖ ^ 2) := by
      rw [← Complex.exp_add]; congr 1; unfold minorantS; push_cast; ring
    linear_combination (1 / 2 : ℂ) * g t * h1 + (1 / 2 : ℂ) * star (g t) * h2
  simp_rw [hpt]
  let ξ := radiusPoint s
  let χ : Plane → ℂ := fun x => cexp (↑(-2 * Real.pi * inner ℝ x ξ) * I)
  have hχ_norm (x : Plane) : ‖χ x‖ = 1 := by
    unfold χ; rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hchar_in (x : Plane) :
      χ x • ∫ t in Icc a b, (1 / 2 : ℂ) * (g t * gaussC (waveParam minorantH t) x +
          star (g t) * gaussC (waveParam minorantH (-t)) x) =
      ∫ t in Icc a b,
        χ x * ((1 / 2 : ℂ) * (g t * gaussC (waveParam minorantH t) x +
            star (g t) * gaussC (waveParam minorantH (-t)) x)) := by
    simpa [smul_eq_mul] using
      (MeasureTheory.integral_const_mul (χ x) (fun t =>
        (1 / 2 : ℂ) * (g t * gaussC (waveParam minorantH t) x +
          star (g t) * gaussC (waveParam minorantH (-t)) x))).symm
  have hrew0 : (∫ x : Plane, cexp (↑(-2 * Real.pi * inner ℝ x ξ) * I) •
        ∫ t in Icc a b, (1 / 2 : ℂ) * (g t * gaussC (waveParam minorantH t) x +
          star (g t) * gaussC (waveParam minorantH (-t)) x)) =
      ∫ x : Plane, ∫ t in Icc a b,
        χ x * ((1 / 2 : ℂ) * (g t * gaussC (waveParam minorantH t) x +
          star (g t) * gaussC (waveParam minorantH (-t)) x)) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => hchar_in x)
  rw [hrew0]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (g a)) (hM a ⟨le_rfl, hab⟩)
  have hprod_int : Integrable (Function.uncurry fun (x : Plane) (t : ℝ) =>
      χ x * ((1 / 2 : ℂ) * (g t * gaussC (waveParam minorantH t) x +
          star (g t) * gaussC (waveParam minorantH (-t)) x)))
      (volume.prod (volume.restrict (Icc a b))) := by
    have hcont : Continuous (Function.uncurry fun (x : Plane) (t : ℝ) =>
        χ x * ((1 / 2 : ℂ) * (g t * gaussC (waveParam minorantH t) x +
            star (g t) * gaussC (waveParam minorantH (-t)) x))) := by
      unfold Function.uncurry χ gaussC waveParam
      fun_prop
    have hgauss_int : Integrable (fun x : Plane => M * Real.exp (-(Real.pi * triB * minorantH) * ‖x‖ ^ 2)) volume := by
      have h0 : Integrable (gaussCSchwartz (triB * minorantH) (mul_pos triB_pos hk)) volume :=
        (gaussCSchwartz (triB * minorantH) (mul_pos triB_pos hk)).integrable
      refine (h0.norm.const_mul M).congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [gaussCSchwartz_apply, gaussC_ofReal, Complex.norm_real, Real.norm_eq_abs]
      unfold gauss
      rw [abs_of_pos (Real.exp_pos _)]
      congr 2
      ring
    have hdom : Integrable (fun p : Plane × ℝ => M * Real.exp (-(Real.pi * triB * minorantH) * ‖p.1‖ ^ 2))
        (volume.prod (volume.restrict (Icc a b))) := by
      have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
        ⟨by simp [Real.volume_Icc]⟩
      exact hgauss_int.comp_fst (volume.restrict (Icc a b))
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p : Plane × ℝ ∂(volume.prod (volume.restrict (Icc a b))), p.2 ∈ Icc a b :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hmem] with ⟨x, t⟩ ht
    change ‖χ x * ((1 / 2 : ℂ) * (g t * gaussC (waveParam minorantH t) x +
        star (g t) * gaussC (waveParam minorantH (-t)) x))‖ ≤ _
    rw [norm_mul, hχ_norm x, one_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have hgn (τ : ℝ) : ‖gaussC (waveParam minorantH τ) x‖ =
        Real.exp (-(Real.pi * triB * minorantH) * ‖x‖ ^ 2) := by
      unfold gaussC waveParam
      rw [Complex.norm_exp]
      congr 1
      simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, pow_two, Complex.neg_re, Complex.neg_im, Complex.mul_im,
        Complex.sub_im]
      ring
    have htri := norm_add_le (g t * gaussC (waveParam minorantH t) x)
      (star (g t) * gaussC (waveParam minorantH (-t)) x)
    rw [norm_mul, norm_mul, norm_star, hgn t, hgn (-t)] at htri
    have hgt : ‖g t‖ ≤ M := hM t ht
    nlinarith [Real.exp_pos (-(Real.pi * triB * minorantH) * ‖x‖ ^ 2)]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have hinner (t : ℝ) :
      ∫ x : Plane, χ x * ((1 / 2 : ℂ) * (g t * gaussC (waveParam minorantH t) x +
            star (g t) * gaussC (waveParam minorantH (-t)) x)) =
      (Real.exp (-(Real.pi * v) * s) : ℂ) *
        ((g t * waveLambda minorantH t * cexp (I * Real.pi * waveZeta minorantH v t * s)).re : ℂ) := by
    have hint_g (τ : ℝ) : Integrable (fun x : Plane => χ x * gaussC (waveParam minorantH τ) x) volume := by
      have h1 : Integrable (fun x : Plane => gaussC (waveParam minorantH τ) x) volume := by
        have hws : Integrable (waveSchwartz minorantH τ hk) volume :=
          (waveSchwartz minorantH τ hk).integrable
        exact hws.congr (Filter.Eventually.of_forall fun x => waveSchwartz_apply minorantH τ hk x)
      refine h1.norm.mono' ?_ ?_
      · exact ((by unfold χ; fun_prop : Continuous χ).mul
          (by unfold gaussC; fun_prop)).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x => by rw [norm_mul, hχ_norm x, one_mul]
    have hint1 : Integrable (fun x : Plane => g t * (χ x * gaussC (waveParam minorantH t) x)) volume :=
      (hint_g t).const_mul (g t)
    have hint2 : Integrable (fun x : Plane => star (g t) * (χ x * gaussC (waveParam minorantH (-t)) x)) volume :=
      (hint_g (-t)).const_mul (star (g t))
    have hrew : (fun x : Plane => χ x * ((1 / 2 : ℂ) * (g t * gaussC (waveParam minorantH t) x +
            star (g t) * gaussC (waveParam minorantH (-t)) x))) =
        fun x => (1 / 2 : ℂ) *
          (g t * (χ x * gaussC (waveParam minorantH t) x) +
           star (g t) * (χ x * gaussC (waveParam minorantH (-t)) x)) := by
      funext x; ring
    rw [hrew, MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint1 hint2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hF (τ : ℝ) : ∫ x : Plane, χ x * gaussC (waveParam minorantH τ) x =
        𝓕 (gaussC (waveParam minorantH τ)) ξ := by
      rw [Real.fourier_eq']
      rfl
    rw [hF t, hF (-t), fourier_wave hk, fourier_wave hk]
    have hwave (τ : ℝ) :
        (waveParam minorantH τ)⁻¹ * gaussC (waveParam minorantH τ)⁻¹ ξ =
          waveLambda minorantH τ * (Real.exp (-(Real.pi * v) * s) : ℂ) *
            cexp (I * Real.pi * waveZeta minorantH v τ * s) := by
      rw [gaussC, damping_exponent hk v ξ, ← waveLambda_eq hk]
      have hrad : (triB : ℂ) * ‖ξ‖ ^ 2 = (s : ℂ) := by
        exact_mod_cast minorantS_radiusPoint hs
      rw [hrad, Complex.exp_add, Complex.ofReal_exp]
      push_cast; ring
    rw [hwave t, hwave (-t)]
    set z := g t * waveLambda minorantH t * cexp (I * Real.pi * waveZeta minorantH v t * s)
    have hconj2 : star (g t) * (waveLambda minorantH (-t) * (Real.exp (-(Real.pi * v) * s) : ℂ) *
          cexp (I * Real.pi * waveZeta minorantH v (-t) * s)) =
        (Real.exp (-(Real.pi * v) * s) : ℂ) * star z := by
      rw [waveLambda_neg, waveZeta_neg_mul_I]
      have hexp : cexp (star (I * Real.pi * waveZeta minorantH v t) * (s : ℂ)) =
          star (cexp (I * Real.pi * waveZeta minorantH v t * (s : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
      rw [hexp]; simp only [z, star_mul']; ring
    have h1' : g t * (waveLambda minorantH t * (Real.exp (-(Real.pi * v) * s) : ℂ) *
          cexp (I * Real.pi * waveZeta minorantH v t * s)) =
        (Real.exp (-(Real.pi * v) * s) : ℂ) * z := by
      simp only [z]; ring
    rw [h1', hconj2]
    have hre := Complex.re_eq_add_conj z
    simp only [Complex.star_def]
    linear_combination -(Real.exp (-(Real.pi * v) * s) : ℂ) * hre
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul]
  have hint_z : IntegrableOn (fun t => g t * waveLambda minorantH t *
      cexp (I * Real.pi * waveZeta minorantH v t * s)) (Icc a b) := by
    have hcont_w : Continuous fun t : ℝ =>
        g t * waveLambda minorantH t * cexp (I * Real.pi * waveZeta minorantH v t * s) := by
      have hden : ∀ t : ℝ, ((minorantH : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := fun t h => by
        have h' : (minorantH : ℝ) ^ 2 + t ^ 2 = 0 := by exact_mod_cast h
        nlinarith [sq_pos_of_ne_zero hk.ne', sq_nonneg t]
      have hdenR : ∀ t : ℝ, (minorantH : ℝ) ^ 2 + t ^ 2 ≠ 0 := fun t => by
        nlinarith [sq_pos_of_ne_zero hk.ne', sq_nonneg t]
      have hX : Continuous (waveX minorantH) := by
        unfold waveX; exact continuous_const.div (by fun_prop) hdenR
      have hL : Continuous (waveLambda minorantH) := by
        unfold waveLambda
        exact (continuous_const.add (continuous_const.mul continuous_ofReal)).div
          (continuous_const.mul (continuous_const.add (continuous_ofReal.pow 2)))
          (fun t => mul_ne_zero (by exact_mod_cast triB_ne_zero) (hden t))
      have hZ : Continuous (waveZeta minorantH v) := by
        unfold waveZeta
        exact ((continuous_ofReal.neg).mul (continuous_ofReal.comp hX)).add
          (continuous_const.mul ((continuous_const.mul (continuous_ofReal.comp hX)).sub continuous_const))
      exact (hg.mul hL).mul (Complex.continuous_exp.comp ((continuous_const.mul hZ).mul continuous_const))
    exact hcont_w.continuousOn.integrableOn_compact isCompact_Icc
  have hpull : (∫ t in Icc a b,
      ((g t * waveLambda minorantH t * cexp (I * Real.pi * waveZeta minorantH v t * s)).re : ℂ)) =
      ((∫ t in Icc a b,
        g t * waveLambda minorantH t * cexp (I * Real.pi * waveZeta minorantH v t * s)).re : ℂ) := by
    have h1 := Complex.reCLM.integral_comp_comm hint_z
    have h2 := Complex.ofRealCLM.integral_comp_comm (Complex.reCLM.integrable_comp hint_z)
    exact h2.trans (congrArg Complex.ofRealCLM h1)
  rw [hpull, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc, ← Real.exp_add]
  have hzero : Real.pi * v * s + -(Real.pi * v) * s = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-! ### 5. Full spectral formula for `𝓕 (nodeInput p C)` -/

theorem fourier_nodeInput_spectral (p : NodeList) (C v s : ℝ) (hs : 0 ≤ s) :
    Real.exp (Real.pi * v * s) * (𝓕 (nodeInput p C) (radiusPoint s)).re =
      (∑ j ∈ Finset.range 16,
        ((minorantC0 : ℂ) * columnCsc (j : ℤ) 0) *
          waveLambda minorantHH (minorantAtom (j : ℤ)) *
          cexp (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ)) * s)).re +
      ∑ n : minorantNodes,
        (∑ j ∈ Finset.range 16,
          ((p.c n : ℂ) * columnCsc (j : ℤ) n + (p.d n : ℂ) * columnCot (j : ℤ) n) *
            waveLambda minorantHH (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ)) * s)).re +
      (∑ j ∈ Finset.range 16,
        ((C : ℂ) * foldWeight (j : ℤ) * minorantPCoeff (j : ℤ)) *
          waveLambda minorantH (minorantAtom (j : ℤ)) *
          cexp (I * Real.pi * waveZeta minorantH v (minorantAtom (j : ℤ)) * s)).re +
      ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        (∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity p j t * waveLambda minorantH t *
            cexp (I * Real.pi * waveZeta minorantH v t * s)).re := by
  have hkH : (0 : ℝ) < minorantHH := by norm_num [minorantHH]
  have hkh : (0 : ℝ) < minorantH := by norm_num [minorantH]
  have hP_temp : (fun s : ℝ => C * minorantP s).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const C).mul (sineProduct_temperate shellResidues)
  unfold nodeInput finiteProfile tailProfile
  rw [profileWave_add hkH (finiteProfileColumn_temperate _ _ _)
        (Function.HasTemperateGrowth.sum fun n _ => finiteProfileColumn_temperate _ _ _),
      profileWave_sum hkH _ _ (fun n _ => finiteProfileColumn_temperate _ _ _),
      profileWave_add hkh hP_temp
        (Function.HasTemperateGrowth.sum fun j _ => slotProfile_temperate p j),
      profileWave_sum hkh _ _ (fun j _ => slotProfile_temperate p j)]
  rw [FourierAdd.fourier_add, FourierAdd.fourier_add, FourierAdd.fourier_add,
      fourier_finset_sum, fourier_finset_sum]
  simp only [add_apply, sum_apply, Complex.add_re, Complex.re_sum,
    mul_add, Finset.mul_sum]
  have h0 := fourier_profileWave_finiteProfileColumn (n := 0) (by decide) minorantC0 0 v s hs
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Nat.cast_zero, Complex.re_sum] at h0
  rw [h0]
  have hP := fourier_profileWave_minorantP C v s hs
  simp only [Complex.re_sum] at hP
  rw [hP]
  have hfin : ∑ n : minorantNodes, Real.exp (Real.pi * v * s) *
      (𝓕 (profileWave minorantHH hkH (finiteProfileColumn n.val (p.c n) (p.d n))) (radiusPoint s)).re =
      ∑ n : minorantNodes,
        (∑ j ∈ Finset.range 16,
          ((p.c n : ℂ) * columnCsc (j : ℤ) n.val + (p.d n : ℂ) * columnCot (j : ℤ) n.val) *
            waveLambda minorantHH (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ)) * s)).re :=
    Finset.sum_congr rfl fun n _ =>
      fourier_profileWave_finiteProfileColumn (minorantNodes_subset n.property) (p.c n) (p.d n) v s hs
  have hslot : ∑ j ∈ Finset.Icc (1 : ℤ) 15, Real.exp (Real.pi * v * s) *
      (𝓕 (profileWave minorantH hkh (slotProfile p j)) (radiusPoint s)).re =
      ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        (∫ t in minorantAtom (j - 1)..minorantAtom j,
          slotDensity p j t * waveLambda minorantH t *
            cexp (I * Real.pi * waveZeta minorantH v t * s)).re :=
    Finset.sum_congr rfl fun j _ => fourier_profileWave_slotProfile p j v s hs
  simp only [Complex.re_sum] at hfin ⊢
  rw [hfin, hslot]
  simp only [Complex.ofReal_ratCast]
  ac_rfl

end Hyperu.Minorant
