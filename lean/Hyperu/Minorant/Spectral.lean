module

public import Hyperu.Minorant.Ansatz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

@[expose] public section

/-!
# Spectral columns.

Cotangent and cosecant as rational functions of `Y = exp(2 i θ)`.
-/

open Complex

namespace Hyperu.Minorant

/-- `Y = exp(2 i θ)`. -/
noncomputable def waveY (θ : ℂ) : ℂ := exp (2 * I * θ)

lemma waveY_eq_sq (θ : ℂ) : waveY θ = exp (θ * I) ^ 2 := by
  unfold waveY
  rw [pow_two, ← exp_add]
  congr 1
  ring

lemma waveY_ne_zero (θ : ℂ) : waveY θ ≠ 0 := exp_ne_zero _

/-- `sin θ = (E⁻¹ - E) * i / 2`, with `E = exp(θ i)`. -/
lemma sin_of_exp (θ : ℂ) :
    sin θ = ((exp (θ * I))⁻¹ - exp (θ * I)) * I / 2 := by
  rw [Complex.sin, ← exp_neg]
  congr 1
  ring_nf

/-- `csc² θ = -4 Y / (Y - 1)²`. -/
lemma cscSq_of_waveY {θ : ℂ} (hθ : sin θ ≠ 0) :
    (sin θ)⁻¹ ^ 2 = -4 * waveY θ / (waveY θ - 1) ^ 2 := by
  set E : ℂ := exp (θ * I)
  have hE : E ≠ 0 := exp_ne_zero _
  have hY : waveY θ = E ^ 2 := waveY_eq_sq θ
  rw [sin_of_exp, hY]
  have hden : (E⁻¹ - E) * I / 2 ≠ 0 := by simpa [sin_of_exp] using hθ
  field_simp [hE, hden]
  simp only [show exp (θ * I) = E from rfl, I_sq]
  ring

/-- `cos θ = (E + E⁻¹) / 2`. -/
lemma cos_of_exp (θ : ℂ) :
    cos θ = (exp (θ * I) + (exp (θ * I))⁻¹) / 2 := by
  rw [Complex.cos, ← exp_neg]
  congr 1
  ring_nf

/-- `cot θ = i (Y + 1) / (Y - 1)` wherever `sin θ ≠ 0`. -/
lemma cot_of_waveY {θ : ℂ} (hθ : sin θ ≠ 0) :
    cot θ = I * (waveY θ + 1) / (waveY θ - 1) := by
  set E : ℂ := exp (θ * I)
  have hE : E ≠ 0 := exp_ne_zero _
  have hY : waveY θ = E ^ 2 := waveY_eq_sq θ
  rw [cot, cos_of_exp, sin_of_exp, hY]
  have hden : (E⁻¹ - E) * I / 2 ≠ 0 := by simpa [sin_of_exp] using hθ
  field_simp [hE, hden]
  simp only [show exp (θ * I) = E from rfl, I_sq]
  rw [show (1 : ℂ) - E ^ 2 = -(-1 + E ^ 2) by ring, div_neg]
  rw [show E ^ 2 - 1 = -1 + E ^ 2 by ring]
  ring

lemma waveY_ne_one {θ : ℂ} (hθ : sin θ ≠ 0) : waveY θ ≠ 1 := by
  intro h
  set E : ℂ := exp (θ * I)
  have hE2 : E ^ 2 = 1 := by rw [← waveY_eq_sq, h]
  have hfac : (E - 1) * (E + 1) = 0 := by
    have : (E - 1) * (E + 1) = E ^ 2 - 1 := by ring
    rw [this, hE2, sub_self]
  rcases mul_eq_zero.mp hfac with hE | hE
  · apply hθ
    rw [sin_of_exp]
    have hE1 : E = 1 := by linear_combination hE
    simp [show exp (θ * I) = E from rfl, hE1]
  · apply hθ
    rw [sin_of_exp]
    have hE1 : E = -1 := by linear_combination hE
    simp [show exp (θ * I) = E from rfl, hE1]

/-- `cot θ = i (1 + 2 ∑_{r ≥ 1} Y^{-r})` when `‖Y⁻¹‖ < 1`. -/
lemma cot_laurent {θ : ℂ} (hθ : sin θ ≠ 0) (hZ : ‖(waveY θ)⁻¹‖ < 1) :
    cot θ = I * (1 + 2 * ∑' r : ℕ, (waveY θ)⁻¹ ^ (r + 1)) := by
  set Y : ℂ := waveY θ
  set Z : ℂ := Y⁻¹
  have hY : Y ≠ 0 := waveY_ne_zero θ
  have hY1 : Y ≠ 1 := waveY_ne_one hθ
  rw [cot_of_waveY hθ]
  simp only [show waveY θ = Y from rfl]
  have hYZ : Y * Z = 1 := mul_inv_cancel₀ hY
  have hdiv : (Y + 1) / (Y - 1) = (1 + Z) / (1 - Z) := by
    have hnum : Y * (1 + Z) = Y + 1 := by rw [mul_add, hYZ]; ring
    have hden : Y * (1 - Z) = Y - 1 := by rw [mul_sub, hYZ]; ring
    rw [← hnum, ← hden]
    field_simp [hY]
  have hgeom : ∑' n : ℕ, Z ^ n = (1 - Z)⁻¹ := tsum_geometric_of_norm_lt_one hZ
  have hshift : ∑' n : ℕ, Z ^ n = 1 + ∑' r : ℕ, Z ^ (r + 1) := by
    simpa using (summable_geometric_of_norm_lt_one hZ).tsum_eq_zero_add
  have htail : ∑' r : ℕ, Z ^ (r + 1) = (1 - Z)⁻¹ - 1 := by
    rw [← hgeom, hshift]
    ring
  have hZ1 : (1 : ℂ) - Z ≠ 0 := by
    intro h
    have hZeq : Z = 1 := (sub_eq_zero.mp h).symm
    rw [hZeq] at hZ
    simp at hZ
  have hinv : (1 - Z)⁻¹ = 1 + Z * (1 - Z)⁻¹ := by
    apply mul_left_cancel₀ hZ1
    rw [mul_inv_cancel₀ hZ1, mul_add, mul_one, mul_left_comm (1 - Z) Z, mul_inv_cancel₀ hZ1, mul_one]
    ring
  have hsub : (1 - Z)⁻¹ - 1 = Z * (1 - Z)⁻¹ := by
    nth_rw 1 [hinv]
    exact add_sub_cancel_left 1 _
  have hrest : (1 - Z) * (2 * (Z * (1 - Z)⁻¹)) = 2 * Z := by
    calc
      (1 - Z) * (2 * (Z * (1 - Z)⁻¹))
          = 2 * ((1 - Z) * (Z * (1 - Z)⁻¹)) := by ring
      _ = 2 * (Z * ((1 - Z) * (1 - Z)⁻¹)) := by rw [mul_left_comm (1 - Z) Z]
      _ = 2 * Z := by rw [mul_inv_cancel₀ hZ1, mul_one]
  have hrat : (1 + Z) / (1 - Z) = 1 + 2 * ((1 - Z)⁻¹ - 1) := by
    rw [hsub, div_eq_mul_inv]
    apply mul_left_cancel₀ hZ1
    rw [mul_left_comm (1 - Z) (1 + Z), mul_inv_cancel₀ hZ1, mul_one, mul_add, mul_one, hrest]
    ring
  have hden : Y - 1 ≠ 0 := sub_ne_zero.mpr hY1
  apply (div_eq_iff hden).2
  have hnum : Y + 1 = (1 + Z) / (1 - Z) * (Y - 1) := by
    rw [← hdiv, div_mul_cancel₀ _ hden]
  rw [hnum, hrat, htail, mul_assoc]

/-- `csc² θ = -4 ∑_{r ≥ 1} r Y^{-r}` when `‖Y⁻¹‖ < 1`. -/
lemma cscSq_laurent {θ : ℂ} (hθ : sin θ ≠ 0) (hZ : ‖(waveY θ)⁻¹‖ < 1) :
    (sin θ)⁻¹ ^ 2 = -4 * ∑' r : ℕ, (r : ℂ) * (waveY θ)⁻¹ ^ r := by
  set Y : ℂ := waveY θ
  set Z : ℂ := Y⁻¹
  have hY : Y ≠ 0 := waveY_ne_zero θ
  have hY1 : Y ≠ 1 := waveY_ne_one hθ
  rw [cscSq_of_waveY hθ]
  simp only [show waveY θ = Y from rfl]
  have hsum : ∑' r : ℕ, (r : ℂ) * Z ^ r = Z / (1 - Z) ^ 2 := by
    simpa [nsmul_eq_mul] using tsum_coe_mul_geometric_of_norm_lt_one (r := Z) hZ
  have hYZ : Y * Z = 1 := mul_inv_cancel₀ hY
  have hden : (Y - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hY1)
  have hZ1 : (1 : ℂ) - Z ≠ 0 := by
    intro h
    have hZeq : Z = 1 := (sub_eq_zero.mp h).symm
    rw [hZeq] at hZ
    simp at hZ
  have hquot : Y / (Y - 1) ^ 2 = Z / (1 - Z) ^ 2 := by
    apply (div_eq_div_iff hden (pow_ne_zero 2 hZ1)).2
    have hleft : (Y - 1) ^ 2 = Y ^ 2 * (1 - Z) ^ 2 := by
      calc
        (Y - 1) ^ 2 = (Y * (1 - Z)) ^ 2 := by
          congr 1
          rw [mul_sub, hYZ, mul_one]
        _ = Y ^ 2 * (1 - Z) ^ 2 := by ring
    rw [hleft]
    calc
      Y * (1 - Z) ^ 2 = (Y * Z) * (Y * (1 - Z) ^ 2) := by rw [hYZ, one_mul]
      _ = Z * (Y ^ 2 * (1 - Z) ^ 2) := by ring
  have hassoc : -4 * Y / (Y - 1) ^ 2 = -4 * (Y / (Y - 1) ^ 2) := by ring
  rw [hassoc, hquot, ← hsum]

/-- Spacing `κ = π/36`. -/
noncomputable def minorantKappa : ℝ := Real.pi / 36

/-- The 36-periodic sine-square product over the shell residues. -/
noncomputable def minorantP (s : ℝ) : ℝ :=
  ∏ a ∈ shellResidues, (2 * Real.sin (minorantKappa * (s - a))) ^ 2

/-- Coefficient of `Y^j` in `csc² θ · ∑ a_ℓ Y^ℓ`, as a finite sum. -/
noncomputable def cscMass (a : ℤ → ℂ) (j : ℤ) : ℂ :=
  -4 * ∑ ℓ ∈ Finset.Icc (j + 1) 15, ((ℓ - j : ℤ) : ℂ) * a ℓ

/-- The arithmetico-geometric factor is a finite sum once `a` lives on `[-15, 15]`. -/
lemma cscCauchy (a : ℤ → ℂ) (j : ℤ)
    (hsupp : ∀ ℓ : ℤ, ℓ ∉ Set.Icc (-15 : ℤ) 15 → a ℓ = 0) :
    ∑' r : ℕ, (r : ℂ) * a (j + (r : ℤ)) =
      ∑ ℓ ∈ Finset.Icc (j + 1) 15, ((ℓ - j : ℤ) : ℂ) * a ℓ := by
  classical
  let N : ℕ := (15 - j).toNat
  have hvanish : ∀ r : ℕ, r ∉ Finset.Icc 1 N → (r : ℂ) * a (j + (r : ℤ)) = 0 := by
    intro r hr
    by_cases hr0 : r = 0
    · rw [hr0]
      simp
    · have hr1 : 1 ≤ r := by omega
      have hrgt : N < r := by
        simp only [Finset.mem_Icc, not_and, not_le] at hr
        exact hr hr1
      have hbig : (15 : ℤ) < j + (r : ℤ) := by
        by_cases hnn : 0 ≤ 15 - j
        · have hN : (N : ℤ) = 15 - j := Int.toNat_of_nonneg hnn
          omega
        · have hN0 : N = 0 := Int.toNat_of_nonpos (le_of_not_ge hnn)
          omega
      have hout : j + (r : ℤ) ∉ Set.Icc (-15 : ℤ) 15 := by
        intro hmem
        exact not_lt_of_ge hmem.2 hbig
      simp [hsupp _ hout]
  rw [tsum_eq_sum hvanish]
  refine Finset.sum_nbij' (fun r : ℕ => j + (r : ℤ)) (fun ℓ : ℤ => (ℓ - j).toNat)
      ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_Icc] at hr ⊢
    have hnn : 0 ≤ 15 - j := by omega
    have hN : (N : ℤ) = 15 - j := Int.toNat_of_nonneg hnn
    omega
  · intro ℓ hℓ
    simp only [Finset.mem_Icc] at hℓ ⊢
    have hnn : 0 ≤ 15 - j := by omega
    have hN : (N : ℤ) = 15 - j := Int.toNat_of_nonneg hnn
    have hℓn : 0 ≤ ℓ - j := by omega
    have : ((ℓ - j).toNat : ℤ) = ℓ - j := Int.toNat_of_nonneg hℓn
    omega
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    have hnn : 0 ≤ (r : ℤ) := by omega
    simp [Int.toNat_of_nonneg hnn]
  · intro ℓ hℓ
    simp only [Finset.mem_Icc] at hℓ
    have hℓn : 0 ≤ ℓ - j := by omega
    simp [Int.toNat_of_nonneg hℓn]
  · intro r hr
    have hrz : (r : ℤ) = j + (r : ℤ) - j := by ring
    rw [← hrz, Int.cast_natCast]

lemma cscMass_eq (a : ℤ → ℂ) (j : ℤ)
    (hsupp : ∀ ℓ : ℤ, ℓ ∉ Set.Icc (-15 : ℤ) 15 → a ℓ = 0) :
    cscMass a j = -4 * ∑' r : ℕ, (r : ℂ) * a (j + (r : ℤ)) := by
  rw [cscMass, cscCauchy a j hsupp]

/-- Coefficient of `Y^j` in `cot θ · ∑ a_ℓ Y^ℓ`. -/
noncomputable def cotMass (a : ℤ → ℂ) (j : ℤ) : ℂ :=
  I * (a j + 2 * ∑ ℓ ∈ Finset.Icc (j + 1) 15, a ℓ)

/-- The geometric tail is a finite sum once `a` lives on `[-15, 15]`. -/
lemma cotCauchy (a : ℤ → ℂ) (j : ℤ)
    (hsupp : ∀ ℓ : ℤ, ℓ ∉ Set.Icc (-15 : ℤ) 15 → a ℓ = 0) :
    a j + 2 * ∑' r : ℕ, a (j + ((r + 1 : ℕ) : ℤ)) =
      a j + 2 * ∑ ℓ ∈ Finset.Icc (j + 1) 15, a ℓ := by
  classical
  let N : ℕ := (15 - j).toNat
  have hvanish : ∀ r : ℕ, r ∉ Finset.range N → a (j + ((r + 1 : ℕ) : ℤ)) = 0 := by
    intro r hr
    have hrgt : N ≤ r := by
      simpa [Finset.mem_range] using hr
    have hbig : (15 : ℤ) < j + ((r + 1 : ℕ) : ℤ) := by
      by_cases hnn : 0 ≤ 15 - j
      · have hN : (N : ℤ) = 15 - j := Int.toNat_of_nonneg hnn
        omega
      · have hN0 : N = 0 := Int.toNat_of_nonpos (le_of_not_ge hnn)
        omega
    have hout : j + ((r + 1 : ℕ) : ℤ) ∉ Set.Icc (-15 : ℤ) 15 := by
      intro hmem
      exact not_lt_of_ge hmem.2 hbig
    exact hsupp _ hout
  rw [tsum_eq_sum hvanish]
  have hsum : ∑ r ∈ Finset.range N, a (j + ((r + 1 : ℕ) : ℤ)) =
      ∑ ℓ ∈ Finset.Icc (j + 1) 15, a ℓ := by
    refine Finset.sum_nbij' (fun r : ℕ => j + ((r + 1 : ℕ) : ℤ))
        (fun ℓ : ℤ => (ℓ - j - 1).toNat) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢
      have hnn : 0 ≤ 15 - j := by omega
      have hN : (N : ℤ) = 15 - j := Int.toNat_of_nonneg hnn
      omega
    · intro ℓ hℓ
      simp only [Finset.mem_Icc, Finset.mem_range] at hℓ ⊢
      have hnn : 0 ≤ 15 - j := by omega
      have hN : (N : ℤ) = 15 - j := Int.toNat_of_nonneg hnn
      have hℓn : 0 ≤ ℓ - j - 1 := by omega
      have : ((ℓ - j - 1).toNat : ℤ) = ℓ - j - 1 := Int.toNat_of_nonneg hℓn
      omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      have hnn : 0 ≤ (r : ℤ) := by omega
      simp [Int.toNat_of_nonneg hnn]
    · intro ℓ hℓ
      simp only [Finset.mem_Icc] at hℓ
      have hℓn : 0 ≤ ℓ - j - 1 := by omega
      rw [Nat.cast_add, Int.toNat_of_nonneg hℓn]
      omega
    · intro r hr
      rfl
  rw [hsum]

/-- Partial weighted tail `∑_{ℓ = j + 1}^{15} (ℓ - j) a_ℓ`. -/
noncomputable def weightedTail (a : ℤ → ℂ) (j : ℤ) : ℂ :=
  ∑ ℓ ∈ Finset.Icc (j + 1) 15, ((ℓ - j : ℤ) : ℂ) * a ℓ

lemma cscMass_eq_weightedTail (a : ℤ → ℂ) (j : ℤ) :
    cscMass a j = -4 * weightedTail a j := by
  simp [cscMass, weightedTail]

/-- The second difference of the weighted tail recovers the sequence, once it
vanishes past degree `15`. -/
lemma weightedTail_secondDiff (a : ℤ → ℂ)
    (hsupp : ∀ ℓ : ℤ, 15 < ℓ → a ℓ = 0) (j : ℤ) :
    weightedTail a j - 2 * weightedTail a (j - 1) + weightedTail a (j - 2) =
      a (j - 1) := by
  classical
  unfold weightedTail
  by_cases hhigh : 15 < j - 1
  · have hlast : (j - 2) + 1 = j - 1 := by ring
    rw [hlast]
    simp [Finset.Icc_eq_empty_of_lt (show (15 : ℤ) < j + 1 by omega),
      Finset.Icc_eq_empty_of_lt (show (15 : ℤ) < j by omega),
      Finset.Icc_eq_empty_of_lt (show (15 : ℤ) < j - 1 by omega),
      Finset.sum_empty, hsupp (j - 1) hhigh]
  · have hlow : j - 1 ≤ 15 := le_of_not_gt hhigh
    let s := Finset.Icc (j - 2) (15 : ℤ)
    have hs0 : Finset.Icc (j + 1) 15 ⊆ s := by
      intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      rw [Finset.mem_Icc]
      exact ⟨by omega, hℓ.2⟩
    have hs1 : Finset.Icc j 15 ⊆ s := by
      intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      rw [Finset.mem_Icc]
      exact ⟨by omega, hℓ.2⟩
    have hS0 : ∑ ℓ ∈ Finset.Icc (j + 1) 15, ((ℓ - j : ℤ) : ℂ) * a ℓ =
        ∑ ℓ ∈ s, (if j + 1 ≤ ℓ then ((ℓ - j : ℤ) : ℂ) else 0) * a ℓ := by
      refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset hs0 ?_)
      · intro ℓ hℓ
        rw [Finset.mem_Icc] at hℓ
        rw [if_pos hℓ.1]
      · intro ℓ hℓ hnot
        rw [Finset.mem_Icc] at hℓ
        have hlt : ¬ j + 1 ≤ ℓ := by
          rw [Finset.mem_Icc] at hnot
          simp only [not_and] at hnot
          exact fun hle => hnot hle hℓ.2
        rw [if_neg hlt]
        simp
    have hS1 : ∑ ℓ ∈ Finset.Icc ((j - 1) + 1) 15, ((ℓ - (j - 1) : ℤ) : ℂ) * a ℓ =
        ∑ ℓ ∈ s, (if j ≤ ℓ then ((ℓ - (j - 1) : ℤ) : ℂ) else 0) * a ℓ := by
      have hidx : (j - 1) + 1 = j := by ring
      rw [hidx]
      refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset hs1 ?_)
      · intro ℓ hℓ
        rw [Finset.mem_Icc] at hℓ
        rw [if_pos hℓ.1]
      · intro ℓ hℓ hnot
        rw [Finset.mem_Icc] at hℓ
        have hlt : ¬ j ≤ ℓ := by
          rw [Finset.mem_Icc] at hnot
          simp only [not_and] at hnot
          exact fun hle => hnot hle hℓ.2
        rw [if_neg hlt]
        simp
    have hS2 : ∑ ℓ ∈ Finset.Icc ((j - 2) + 1) 15, ((ℓ - (j - 2) : ℤ) : ℂ) * a ℓ =
        ∑ ℓ ∈ s, ((ℓ - (j - 2) : ℤ) : ℂ) * a ℓ := by
      have hidx : (j - 2) + 1 = j - 1 := by ring
      rw [hidx]
      refine Finset.sum_subset ?_ ?_
      · intro ℓ hℓ
        rw [Finset.mem_Icc] at hℓ
        rw [Finset.mem_Icc]
        exact ⟨by omega, hℓ.2⟩
      · intro ℓ hℓ hnot
        rw [Finset.mem_Icc] at hℓ
        have hlt : ¬ j - 1 ≤ ℓ := by
          rw [Finset.mem_Icc] at hnot
          simp only [not_and] at hnot
          exact fun hle => hnot hle hℓ.2
        have heq : ℓ = j - 2 := by omega
        rw [heq]
        simp
    rw [hS0, hS1, hS2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hmem : j - 1 ∈ s := by
      rw [Finset.mem_Icc]
      omega
    have hterm (ℓ : ℤ) (hℓ : ℓ ∈ s) :
        (if j + 1 ≤ ℓ then ((ℓ - j : ℤ) : ℂ) else 0) * a ℓ -
          2 * ((if j ≤ ℓ then ((ℓ - (j - 1) : ℤ) : ℂ) else 0) * a ℓ) +
          ((ℓ - (j - 2) : ℤ) : ℂ) * a ℓ =
          if ℓ = j - 1 then a ℓ else 0 := by
      have hfactor :
          (if j + 1 ≤ ℓ then ((ℓ - j : ℤ) : ℂ) else 0) * a ℓ -
            2 * ((if j ≤ ℓ then ((ℓ - (j - 1) : ℤ) : ℂ) else 0) * a ℓ) +
            ((ℓ - (j - 2) : ℤ) : ℂ) * a ℓ =
          (((if j + 1 ≤ ℓ then ((ℓ - j : ℤ) : ℂ) else 0) -
              2 * (if j ≤ ℓ then ((ℓ - (j - 1) : ℤ) : ℂ) else 0) +
              ((ℓ - (j - 2) : ℤ) : ℂ)) * a ℓ) := by ring
      rw [hfactor]
      by_cases h1 : ℓ = j - 1
      · have hnot1 : ¬ j + 1 ≤ j - 1 := by omega
        have hnotj : ¬ j ≤ j - 1 := by omega
        rw [h1, if_neg hnot1, if_neg hnotj, if_pos rfl]
        push_cast
        ring
      · rw [if_neg h1]
        by_cases hj : ℓ = j
        · have hnot1 : ¬ j + 1 ≤ j := by omega
          rw [hj, if_neg hnot1, if_pos (le_refl j)]
          push_cast
          ring
        · by_cases hhi : j + 1 ≤ ℓ
          · have hjle : j ≤ ℓ := by omega
            rw [if_pos hhi, if_pos hjle]
            push_cast
            ring
          · have hlo : ℓ = j - 2 := by
              rw [Finset.mem_Icc] at hℓ
              omega
            have hnot1 : ¬ j + 1 ≤ j - 2 := by omega
            have hnotj : ¬ j ≤ j - 2 := by omega
            rw [hlo, if_neg hnot1, if_neg hnotj]
            push_cast
            ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s (j - 1) a, if_pos hmem]

end Hyperu.Minorant
