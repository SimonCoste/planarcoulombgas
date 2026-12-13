module

public import Hyperu.Minorant.FourierP
public import Hyperu.Minorant.SineBarrier
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Folded column masses and tail variations.

The atoms `M_{j;c,n}`, `M_{j;d,n}` and the slot bounds `W_{j,*}`.
-/

open Complex intervalIntegral MeasureTheory

namespace Hyperu.Minorant

/-- Atom `t_j = j/18`. -/
noncomputable def minorantAtom (j : ℤ) : ℝ := (j : ℝ) / 18

/-- Phase `exp(i π (t_ℓ - t_j) n)`. -/
noncomputable def columnPhase (ℓ j : ℤ) (n : ℝ) : ℂ :=
  cexp (I * Real.pi * ((ℓ - j : ℤ) : ℝ) / 18 * n)

lemma columnPhase_split (ℓ j : ℤ) (n : ℝ) :
    cexp (I * Real.pi * (ℓ : ℝ) / 18 * n) =
      columnPhase ℓ j n * cexp (I * Real.pi * (j : ℝ) / 18 * n) := by
  rw [columnPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma columnPhase_factor (ℓ j : ℤ) (n : ℝ) :
    columnPhase ℓ j n =
      cexp (-I * Real.pi * (j : ℝ) / 18 * n) *
        cexp (I * Real.pi * (ℓ : ℝ) / 18 * n) := by
  apply mul_right_cancel₀ (Complex.exp_ne_zero (I * Real.pi * (j : ℝ) / 18 * n))
  rw [← columnPhase_split ℓ j n, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Modulated coefficient `a_ℓ = P_ℓ exp(i π t_ℓ n)`. -/
noncomputable def columnCoeff (n : ℝ) (ℓ : ℤ) : ℂ :=
  minorantPCoeff ℓ * cexp (I * Real.pi * (ℓ : ℝ) / 18 * n)

/-- Folded cosine mass `M_{j;c,n}`. -/
noncomputable def columnCsc (j : ℤ) (n : ℝ) : ℂ :=
  foldWeight j * minorantKappa ^ 2 *
    (-4 * ∑ ℓ ∈ Finset.Icc (j + 1) 15,
      ((ℓ - j : ℤ) : ℂ) * minorantPCoeff ℓ * columnPhase ℓ j n)

/-- Folded cotangent mass `M_{j;d,n}`. -/
noncomputable def columnCot (j : ℤ) (n : ℝ) : ℂ :=
  foldWeight j * minorantKappa *
    (I * (minorantPCoeff j + 2 * ∑ ℓ ∈ Finset.Icc (j + 1) 15,
      minorantPCoeff ℓ * columnPhase ℓ j n))

lemma columnCsc_eq_mass (j : ℤ) (n : ℝ) :
    columnCsc j n =
      foldWeight j * minorantKappa ^ 2 *
        (cexp (-I * Real.pi * (j : ℝ) / 18 * n) * cscMass (columnCoeff n) j) := by
  unfold columnCsc cscMass columnCoeff
  have hsum : ∑ ℓ ∈ Finset.Icc (j + 1) 15,
      ((ℓ - j : ℤ) : ℂ) * minorantPCoeff ℓ * columnPhase ℓ j n =
      cexp (-I * Real.pi * (j : ℝ) / 18 * n) *
        ∑ ℓ ∈ Finset.Icc (j + 1) 15,
          ((ℓ - j : ℤ) : ℂ) * (minorantPCoeff ℓ *
            cexp (I * Real.pi * (ℓ : ℝ) / 18 * n)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ℓ _
    rw [columnPhase_factor ℓ j n]
    ring
  rw [hsum]
  ring

lemma columnCot_eq_mass (j : ℤ) (n : ℝ) :
    columnCot j n =
      foldWeight j * minorantKappa *
        (cexp (-I * Real.pi * (j : ℝ) / 18 * n) * cotMass (columnCoeff n) j) := by
  unfold columnCot cotMass columnCoeff
  have hone : cexp (-I * Real.pi * (j : ℝ) / 18 * n) *
      cexp (I * Real.pi * (j : ℝ) / 18 * n) = 1 := by
    rw [← Complex.exp_add]
    have hzero : -I * Real.pi * (j : ℝ) / 18 * n + I * Real.pi * (j : ℝ) / 18 * n = 0 := by
      ring
    rw [hzero, Complex.exp_zero]
  have hparen : minorantPCoeff j + 2 * ∑ ℓ ∈ Finset.Icc (j + 1) 15,
      minorantPCoeff ℓ * columnPhase ℓ j n =
      cexp (-I * Real.pi * (j : ℝ) / 18 * n) *
        (minorantPCoeff j * cexp (I * Real.pi * (j : ℝ) / 18 * n) +
          2 * ∑ ℓ ∈ Finset.Icc (j + 1) 15,
            minorantPCoeff ℓ * cexp (I * Real.pi * (ℓ : ℝ) / 18 * n)) := by
    have hhead : minorantPCoeff j =
        cexp (-I * Real.pi * (j : ℝ) / 18 * n) *
          (minorantPCoeff j * cexp (I * Real.pi * (j : ℝ) / 18 * n)) := by
      calc
        minorantPCoeff j = minorantPCoeff j * 1 := by ring
        _ = minorantPCoeff j * (cexp (-I * Real.pi * (j : ℝ) / 18 * n) *
            cexp (I * Real.pi * (j : ℝ) / 18 * n)) := by rw [← hone]
        _ = cexp (-I * Real.pi * (j : ℝ) / 18 * n) *
            (minorantPCoeff j * cexp (I * Real.pi * (j : ℝ) / 18 * n)) := by ring
    have htail : ∑ ℓ ∈ Finset.Icc (j + 1) 15, minorantPCoeff ℓ * columnPhase ℓ j n =
        cexp (-I * Real.pi * (j : ℝ) / 18 * n) *
          ∑ ℓ ∈ Finset.Icc (j + 1) 15,
            minorantPCoeff ℓ * cexp (I * Real.pi * (ℓ : ℝ) / 18 * n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro ℓ _
      rw [columnPhase_factor ℓ j n]
      ring
    nth_rw 1 [hhead]
    nth_rw 1 [htail]
    have hdist (z w : ℂ) : (2 : ℂ) * (z * w) = z * ((2 : ℂ) * w) := by ring
    rw [hdist, ← mul_add]
  rw [hparen]
  ring

lemma norm_phase (θ : ℝ) : ‖cexp (I * θ)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]

lemma minorantAtom_abs_le {j : ℕ} (hj : j < 16) :
    |minorantAtom j| ≤ (5 : ℝ) / 6 := by
  unfold minorantAtom
  have hj15 : j ≤ 15 := by omega
  have hjR : (j : ℝ) ≤ 15 := by exact_mod_cast hj15
  have hbound : (j : ℝ) / 18 ≤ (15 : ℝ) / 18 := by gcongr
  rw [abs_div, Int.cast_natCast, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (18 : ℝ))]
  norm_num at hbound ⊢
  exact hbound

noncomputable def columnWaveCoeff (n : ℝ) (j : ℕ) : ℂ :=
  if j < 16 then columnCsc (j : ℤ) n else 0

lemma columnWaveCoeff_summable (n : ℝ) :
    Summable fun j => ‖columnWaveCoeff n j‖ :=
  summable_of_ne_finset_zero (s := Finset.range 16) fun j hj => by
    have h16 : ¬ j < 16 := by simpa [Finset.mem_range] using hj
    simp [columnWaveCoeff, not_lt.mp h16]

/-- Wave frequency `t_j` for the column superposition (`0` past the support). -/
noncomputable def columnWaveFreq (j : ℕ) : ℝ :=
  if j < 16 then minorantAtom j else 0

lemma columnWaveFreq_le (j : ℕ) : |columnWaveFreq j| ≤ (5 : ℝ) / 6 := by
  unfold columnWaveFreq
  split_ifs with hj
  · exact minorantAtom_abs_le hj
  · rw [abs_zero]
    norm_num

/-- `∫_a^b (c - t) dt = c(b - a) - (b² - a²)/2`. -/
lemma integral_const_sub_id (c a b : ℝ) :
    ∫ t in a..b, (c - t) = c * (b - a) - (b ^ 2 - a ^ 2) / 2 := by
  have hint : IntervalIntegrable (fun t : ℝ => t) volume a b :=
    continuous_id.intervalIntegrable a b
  have hconst : IntervalIntegrable (fun _ : ℝ => c) volume a b :=
    continuous_const.intervalIntegrable a b
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
    intro t _
    have hsq := (hasDerivAt_id t).pow 2
    have hdiv := hsq.div_const 2
    simpa [mul_comm] using hdiv
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_sub hconst hint, intervalIntegral.integral_const, hid]
  ring

/-- Mass of one frequency slot: `∫_{t_{j-1}}^{t_j} (t_ℓ - t) dt = (ℓ - j + 1/2) / 18²`. -/
lemma slot_mass (j ℓ : ℤ) (hℓ : j ≤ ℓ) :
    ∫ t in minorantAtom (j - 1)..minorantAtom j, (minorantAtom ℓ - t) =
      ((ℓ - j : ℝ) + 1 / 2) / 18 ^ 2 := by
  unfold minorantAtom
  rw [integral_const_sub_id]
  field_simp
  push_cast
  ring

/-- Cosine tail density on the slot `(t_{j-1}, t_j)`. -/
noncomputable def tailDensityC (j : ℤ) (n t : ℝ) : ℂ :=
  -2 * Real.pi ^ 2 * ∑ ℓ ∈ Finset.Icc j 15,
    ((minorantAtom ℓ - t : ℝ) : ℂ) * minorantPCoeff ℓ *
      cexp (I * Real.pi * (minorantAtom ℓ - t) * n)

/-- Cotangent tail density on the same slot. -/
noncomputable def tailDensityD (j : ℤ) (n t : ℝ) : ℂ :=
  2 * I * Real.pi * ∑ ℓ ∈ Finset.Icc j 15,
    minorantPCoeff ℓ * cexp (I * Real.pi * (minorantAtom ℓ - t) * n)

/-- Slot bound `W_{j,c}`. -/
noncomputable def variationC (j : ℤ) : ℝ :=
  2 * (Real.pi / 18) ^ 2 * ∑ ℓ ∈ Finset.Icc j 15,
    ((ℓ - j : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖

/-- Slot bound `W_{j,d}`. -/
noncomputable def variationD (j : ℤ) : ℝ :=
  (2 * Real.pi / 18) * ∑ ℓ ∈ Finset.Icc j 15, ‖minorantPCoeff ℓ‖

/-- Bracket `[g, W] = max_c ∑_j g_j W_{j,c}` against the two slot variations. -/
noncomputable def spectralBracket (g : ℤ → ℝ) : ℝ :=
  max (∑ j ∈ Finset.Icc (1 : ℤ) 15, g j * variationC j)
    (∑ j ∈ Finset.Icc (1 : ℤ) 15, g j * variationD j)

lemma foldWeight_norm_le (j : ℤ) : ‖foldWeight j‖ ≤ 2 := by
  unfold foldWeight
  split_ifs <;> simp

lemma columnPhase_norm (ℓ j : ℤ) (n : ℝ) : ‖columnPhase ℓ j n‖ = 1 := by
  unfold columnPhase
  have harg : I * Real.pi * ((ℓ - j : ℤ) : ℝ) / 18 * n =
      I * ((Real.pi * ((ℓ - j : ℤ) : ℝ) / 18 * n : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg]
  exact norm_phase _

/-- Discrete cosine masses sit under the continuous slot variation. -/
theorem columnCsc_norm_le_variation {j : ℤ} (hj : j ∈ Finset.Icc 0 15) (n : ℝ) :
    ‖columnCsc j n‖ ≤ variationC j := by
  unfold columnCsc variationC
  have hsum : ‖∑ ℓ ∈ Finset.Icc (j + 1) 15,
      ((ℓ - j : ℤ) : ℂ) * minorantPCoeff ℓ * columnPhase ℓ j n‖ ≤
      ∑ ℓ ∈ Finset.Icc (j + 1) 15, ((ℓ - j : ℝ) * ‖minorantPCoeff ℓ‖) := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum ?_
    intro ℓ hℓ
    have hge : j ≤ ℓ := le_trans (Int.le_add_of_nonneg_right (by norm_num))
      (Finset.mem_Icc.mp hℓ).1
    have hpos : 0 ≤ (ℓ - j : ℝ) := by exact_mod_cast Int.sub_nonneg_of_le hge
    have hcast : ‖((ℓ - j : ℤ) : ℂ)‖ = (ℓ - j : ℝ) := by
      have : ((ℓ - j : ℤ) : ℂ) = ((ℓ - j : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    rw [norm_mul, norm_mul, columnPhase_norm, mul_one, hcast]
  have hκ : ‖(minorantKappa : ℂ) ^ 2‖ = (Real.pi / 36) ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by unfold minorantKappa; positivity)]
    unfold minorantKappa
    rfl
  have hpre :
      ‖foldWeight j * (minorantKappa : ℂ) ^ 2 *
          (-4 * ∑ ℓ ∈ Finset.Icc (j + 1) 15,
            ((ℓ - j : ℤ) : ℂ) * minorantPCoeff ℓ * columnPhase ℓ j n)‖ ≤
        2 * (Real.pi / 36) ^ 2 *
          (4 * ∑ ℓ ∈ Finset.Icc (j + 1) 15, ((ℓ - j : ℝ) * ‖minorantPCoeff ℓ‖)) := by
    rw [norm_mul, norm_mul, norm_mul]
    have h4 : ‖(-4 : ℂ)‖ = (4 : ℝ) := by norm_num
    rw [h4]
    refine mul_le_mul (mul_le_mul (foldWeight_norm_le j) (le_of_eq hκ)
        (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity) (by positivity)
  have hrewrite :
      2 * (Real.pi / 36) ^ 2 *
          (4 * ∑ ℓ ∈ Finset.Icc (j + 1) 15, ((ℓ - j : ℝ) * ‖minorantPCoeff ℓ‖)) =
        2 * (Real.pi / 18) ^ 2 *
          ∑ ℓ ∈ Finset.Icc (j + 1) 15, ((ℓ - j : ℝ) * ‖minorantPCoeff ℓ‖) := by
    ring
  have hterms : ∑ ℓ ∈ Finset.Icc (j + 1) 15, ((ℓ - j : ℝ) * ‖minorantPCoeff ℓ‖) ≤
      ∑ ℓ ∈ Finset.Icc j 15, (((ℓ - j : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖) := by
    have hpoint : ∀ ℓ ∈ Finset.Icc (j + 1) 15,
        (ℓ - j : ℝ) * ‖minorantPCoeff ℓ‖ ≤
          ((ℓ - j : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖ := by
      intro ℓ _
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hsub : Finset.Icc (j + 1) 15 ⊆ Finset.Icc j 15 := by
      intro ℓ hℓ
      exact Finset.mem_Icc.mpr ⟨le_trans (Int.le_add_of_nonneg_right (by norm_num))
        (Finset.mem_Icc.mp hℓ).1, (Finset.mem_Icc.mp hℓ).2⟩
    refine (Finset.sum_le_sum hpoint).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    intro ℓ hℓ _
    have hge : j ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have : 0 ≤ (ℓ - j : ℝ) := by exact_mod_cast Int.sub_nonneg_of_le hge
    exact mul_nonneg (by linarith) (norm_nonneg _)
  refine hpre.trans ?_
  rw [hrewrite]
  exact mul_le_mul_of_nonneg_left hterms (by positivity)

/-- Discrete cotangent masses sit under the continuous slot variation. -/
theorem columnCot_norm_le_variation {j : ℤ} (hj : j ∈ Finset.Icc 0 15) (n : ℝ) :
    ‖columnCot j n‖ ≤ variationD j := by
  unfold columnCot variationD
  have hj15 : j ≤ 15 := (Finset.mem_Icc.mp hj).2
  have htail : ‖∑ ℓ ∈ Finset.Icc (j + 1) 15, minorantPCoeff ℓ * columnPhase ℓ j n‖ ≤
      ∑ ℓ ∈ Finset.Icc (j + 1) 15, ‖minorantPCoeff ℓ‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun ℓ _ => ?_
    rw [norm_mul, columnPhase_norm, mul_one]
  have hparen : ‖minorantPCoeff j + 2 * ∑ ℓ ∈ Finset.Icc (j + 1) 15,
        minorantPCoeff ℓ * columnPhase ℓ j n‖ ≤
      ‖minorantPCoeff j‖ + 2 * ∑ ℓ ∈ Finset.Icc (j + 1) 15, ‖minorantPCoeff ℓ‖ := by
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖(2 : ℂ) * ∑ ℓ ∈ Finset.Icc (j + 1) 15,
        minorantPCoeff ℓ * columnPhase ℓ j n‖ ≤
        2 * ∑ ℓ ∈ Finset.Icc (j + 1) 15, ‖minorantPCoeff ℓ‖ := by
      rw [norm_mul]
      have h2n : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
      rw [h2n]
      exact mul_le_mul_of_nonneg_left htail (by norm_num)
    simpa [add_comm] using add_le_add_left h2 ‖minorantPCoeff j‖
  have hκ : ‖(minorantKappa : ℂ)‖ = Real.pi / 36 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold minorantKappa; positivity)]
    unfold minorantKappa
    rfl
  have hpre :
      ‖foldWeight j * (minorantKappa : ℂ) *
          (I * (minorantPCoeff j + 2 * ∑ ℓ ∈ Finset.Icc (j + 1) 15,
            minorantPCoeff ℓ * columnPhase ℓ j n))‖ ≤
        2 * (Real.pi / 36) *
          (‖minorantPCoeff j‖ + 2 * ∑ ℓ ∈ Finset.Icc (j + 1) 15, ‖minorantPCoeff ℓ‖) := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul]
    refine mul_le_mul (mul_le_mul (foldWeight_norm_le j) (le_of_eq hκ)
        (norm_nonneg _) (by positivity)) hparen (by positivity) (by positivity)
  have hsplit : ∑ ℓ ∈ Finset.Icc j 15, ‖minorantPCoeff ℓ‖ =
      ‖minorantPCoeff j‖ + ∑ ℓ ∈ Finset.Icc (j + 1) 15, ‖minorantPCoeff ℓ‖ := by
    have hdisj : j ∉ Finset.Icc (j + 1) 15 := by
      simp [Finset.mem_Icc]
    have hinsert : Finset.Icc j 15 = insert j (Finset.Icc (j + 1) 15) := by
      ext ℓ
      simp only [Finset.mem_insert, Finset.mem_Icc]
      constructor
      · intro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨Int.add_one_le_of_lt h, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨le_rfl, hj15⟩
        · exact ⟨le_trans (Int.le_add_of_nonneg_right (by norm_num)) h1, h2⟩
    rw [hinsert, Finset.sum_insert hdisj]
  have hterms : ‖minorantPCoeff j‖ + 2 * ∑ ℓ ∈ Finset.Icc (j + 1) 15, ‖minorantPCoeff ℓ‖ ≤
      2 * ∑ ℓ ∈ Finset.Icc j 15, ‖minorantPCoeff ℓ‖ := by
    rw [hsplit]
    have htail' : ∑ ℓ ∈ Finset.Icc (j + 1) 15, ‖minorantPCoeff ℓ‖ ≤
        ‖minorantPCoeff j‖ + ∑ ℓ ∈ Finset.Icc (j + 1) 15, ‖minorantPCoeff ℓ‖ := by
      linarith [norm_nonneg (minorantPCoeff j)]
    linarith
  refine hpre.trans ?_
  have hscale := mul_le_mul_of_nonneg_left hterms
    (by positivity : 0 ≤ 2 * (Real.pi / 36))
  refine hscale.trans (le_of_eq ?_)
  ring

lemma variationC_nonneg (j : ℤ) : 0 ≤ variationC j := by
  unfold variationC
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ hℓ => ?_)
  have hge : j ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  have : 0 ≤ (ℓ - j : ℝ) := by exact_mod_cast Int.sub_nonneg_of_le hge
  exact mul_nonneg (by linarith) (norm_nonneg _)

lemma variationD_nonneg (j : ℤ) : 0 ≤ variationD j := by
  unfold variationD
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

lemma spectralBracket_nonneg {g : ℤ → ℝ} (hg : ∀ j, 0 ≤ g j) :
    0 ≤ spectralBracket g := by
  unfold spectralBracket
  refine le_max_iff.mpr (Or.inl ?_)
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hg j) (variationC_nonneg j)

theorem spectralBracket_columnCsc {g : ℤ → ℝ} (hg : ∀ j, 0 ≤ g j) (n : ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15, g j * ‖columnCsc j n‖ ≤ spectralBracket g := by
  refine le_max_of_le_left ?_
  refine Finset.sum_le_sum fun j hj => ?_
  have hj0 : j ∈ Finset.Icc (0 : ℤ) 15 :=
    Finset.mem_Icc.mpr ⟨le_trans (by norm_num : (0 : ℤ) ≤ 1) (Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2⟩
  exact mul_le_mul_of_nonneg_left (columnCsc_norm_le_variation hj0 n) (hg j)

theorem spectralBracket_columnCot {g : ℤ → ℝ} (hg : ∀ j, 0 ≤ g j) (n : ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15, g j * ‖columnCot j n‖ ≤ spectralBracket g := by
  refine le_max_of_le_right ?_
  refine Finset.sum_le_sum fun j hj => ?_
  have hj0 : j ∈ Finset.Icc (0 : ℤ) 15 :=
    Finset.mem_Icc.mpr ⟨le_trans (by norm_num : (0 : ℤ) ≤ 1) (Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2⟩
  exact mul_le_mul_of_nonneg_left (columnCot_norm_le_variation hj0 n) (hg j)

lemma tailDensityC_norm_le (j : ℤ) (n t : ℝ) (ht : t ≤ minorantAtom j) :
    ‖tailDensityC j n t‖ ≤
      2 * Real.pi ^ 2 * ∑ ℓ ∈ Finset.Icc j 15,
        (minorantAtom ℓ - t) * ‖minorantPCoeff ℓ‖ := by
  unfold tailDensityC
  rw [norm_mul]
  have hcoeff : ‖(-2 * (Real.pi : ℂ) ^ 2)‖ = 2 * Real.pi ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real]
    simp [abs_of_pos Real.pi_pos, Complex.norm_real]
  rw [hcoeff]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro ℓ hℓ
  rw [Finset.mem_Icc] at hℓ
  have hpos : 0 ≤ minorantAtom ℓ - t := by
    unfold minorantAtom
    have hℓj : (j : ℝ) ≤ ℓ := by exact_mod_cast hℓ.1
    have htj : t ≤ (j : ℝ) / 18 := by simpa [minorantAtom] using ht
    linarith
  have hphase : ‖cexp (I * Real.pi * (minorantAtom ℓ - t) * n)‖ = 1 := by
    have harg : I * Real.pi * (minorantAtom ℓ - t) * n =
        I * ((Real.pi * (minorantAtom ℓ - t) * n : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg]
    exact norm_phase _
  rw [norm_mul, norm_mul, hphase, mul_one]
  rw [Complex.norm_real]
  simp only [Real.norm_eq_abs, abs_of_nonneg hpos]
  exact le_rfl

lemma tailDensityC_continuous (j : ℤ) (n : ℝ) : Continuous fun t : ℝ => tailDensityC j n t := by
  unfold tailDensityC
  fun_prop

/-- The cosine density has total variation at most `W_{j,c}` on `[t_{j-1}, t_j]`. -/
lemma tailDensityC_variation (j : ℤ) (n : ℝ) :
    ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j n t‖ ≤ variationC j := by
  have hab : minorantAtom (j - 1) ≤ minorantAtom j := by
    unfold minorantAtom
    push_cast
    linarith
  let majorant : ℝ → ℝ := fun t =>
    2 * Real.pi ^ 2 * ∑ ℓ ∈ Finset.Icc j 15, (minorantAtom ℓ - t) * ‖minorantPCoeff ℓ‖
  have hmaj : ∫ t in minorantAtom (j - 1)..minorantAtom j, majorant t = variationC j := by
    unfold majorant variationC
    rw [intervalIntegral.integral_const_mul]
    have hsum := intervalIntegral.integral_finsetSum
      (μ := volume) (a := minorantAtom (j - 1)) (b := minorantAtom j)
      (s := Finset.Icc j 15)
      (f := fun ℓ t => (minorantAtom ℓ - t) * ‖minorantPCoeff ℓ‖)
      (fun ℓ _ => ((continuous_const.sub continuous_id).mul
        continuous_const).intervalIntegrable _ _)
    rw [hsum]
    have hterm : ∑ ℓ ∈ Finset.Icc j 15,
        ∫ t in minorantAtom (j - 1)..minorantAtom j,
          (minorantAtom ℓ - t) * ‖minorantPCoeff ℓ‖ =
        ∑ ℓ ∈ Finset.Icc j 15,
          (((ℓ - j : ℝ) + 1 / 2) / 18 ^ 2) * ‖minorantPCoeff ℓ‖ := by
      refine Finset.sum_congr rfl ?_
      intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      rw [intervalIntegral.integral_mul_const, slot_mass j ℓ hℓ.1]
    rw [hterm]
    have hpull : ∑ ℓ ∈ Finset.Icc j 15,
        (((ℓ - j : ℝ) + 1 / 2) / 18 ^ 2) * ‖minorantPCoeff ℓ‖ =
        (1 / 18 ^ 2) * ∑ ℓ ∈ Finset.Icc j 15,
          ((ℓ - j : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro ℓ _
      ring
    have hscalar : 2 * Real.pi ^ 2 * (1 / 18 ^ 2) = 2 * (Real.pi / 18) ^ 2 := by ring
    rw [hpull, ← mul_assoc, hscalar]
  have hle : ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j n t‖ ≤
      ∫ t in minorantAtom (j - 1)..minorantAtom j, majorant t := by
    refine intervalIntegral.integral_mono_on hab ?_ ?_ ?_
    · exact (tailDensityC_continuous j n).norm.intervalIntegrable _ _
    · have hcont : Continuous majorant := by
        unfold majorant
        refine continuous_const.mul ?_
        refine continuous_finsetSum _ ?_
        intro ℓ _
        exact (continuous_const.sub continuous_id).mul continuous_const
      exact hcont.intervalIntegrable _ _
    · intro t ht
      simpa [majorant] using tailDensityC_norm_le j n t ht.2
  linarith

/-- The cotangent density has total variation at most `W_{j,d}` on `[t_{j-1}, t_j]`. -/
lemma tailDensityD_variation (j : ℤ) (n : ℝ) :
    ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j n t‖ ≤ variationD j := by
  have hab : minorantAtom (j - 1) ≤ minorantAtom j := by
    unfold minorantAtom
    push_cast
    linarith
  let majorant : ℝ → ℝ := fun _ : ℝ =>
    2 * Real.pi * ∑ ℓ ∈ Finset.Icc j 15, ‖minorantPCoeff ℓ‖
  have hpoint : ∀ t, ‖tailDensityD j n t‖ ≤ majorant t := by
    intro t
    unfold tailDensityD majorant
    rw [norm_mul, norm_mul]
    have h2I : ‖(2 : ℂ) * I‖ = 2 := by
      rw [norm_mul]
      simp
    have hπ : ‖(Real.pi : ℂ)‖ = Real.pi := by
      rw [Complex.norm_real]
      exact abs_of_pos Real.pi_pos
    rw [h2I, hπ]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum ?_
    intro ℓ _
    rw [norm_mul]
    have hphase : ‖cexp (I * Real.pi * (minorantAtom ℓ - t) * n)‖ = 1 := by
      have harg : I * Real.pi * (minorantAtom ℓ - t) * n =
          I * ((Real.pi * (minorantAtom ℓ - t) * n : ℝ) : ℂ) := by
        push_cast
        ring
      rw [harg]
      exact norm_phase _
    rw [hphase, mul_one]
  have hmaj : ∫ t in minorantAtom (j - 1)..minorantAtom j, majorant t = variationD j := by
    unfold majorant variationD minorantAtom
    rw [intervalIntegral.integral_const]
    push_cast
    ring
  have hle : ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j n t‖ ≤
      ∫ t in minorantAtom (j - 1)..minorantAtom j, majorant t := by
    refine intervalIntegral.integral_mono_on hab ?_ ?_ ?_
    · apply Continuous.intervalIntegrable
      unfold tailDensityD
      fun_prop
    · exact continuous_const.intervalIntegrable _ _
    · intro t _
      exact hpoint t
  linarith

/-- At a shell node the modulated coefficients sum to zero, because `P` vanishes there. -/
lemma column_sum_zero {n : ℕ} (hn : n ∈ shellResidues) :
    ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ = 0 := by
  have hP : (minorantP (n : ℝ) : ℂ) = trigEval (foldCoeff residueList) (n : ℝ) :=
    minorantP_fourier _
  have hzero : (minorantP (n : ℝ) : ℂ) = 0 := by
    simpa using congrArg (fun r : ℝ => (r : ℂ)) (minorantP_residue n hn)
  have hchar : ∀ ℓ : ℤ, freqChar ℓ (n : ℝ) =
      cexp (I * Real.pi * (ℓ : ℝ) / 18 * (n : ℝ)) := by
    intro ℓ
    unfold freqChar
    congr 1
  unfold trigEval at hP
  rw [hzero] at hP
  calc
    ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ
        = ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15,
            minorantPCoeff ℓ * freqChar ℓ (n : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro ℓ _
          unfold columnCoeff minorantPCoeff
          rw [← hchar]
    _ = 0 := hP.symm

/-- The factor at a shell node has derivative zero, so `P` has a double zero there. -/
lemma hasDerivAt_local_factor (n : ℕ) :
    HasDerivAt (fun s : ℝ => (2 * Real.sin (minorantKappa * (s - (n : ℝ)))) ^ 2) 0 (n : ℝ) := by
  have hsq := (hasDerivAt_sin_sq ((n : ℕ) : ℝ) ((n : ℕ) : ℝ)).const_mul 4
  convert hsq using 1
  · funext s
    ring
  · simp [Real.sin_zero]

lemma hasDerivAt_minorantP_node {n : ℕ} (hn : n ∈ shellResidues) :
    HasDerivAt minorantP 0 (n : ℝ) := by
  let rest : ℝ → ℝ := fun s => ∏ a ∈ shellResidues.erase n,
    (2 * Real.sin (minorantKappa * (s - a))) ^ 2
  have hrest : DifferentiableAt ℝ rest (n : ℝ) := by
    unfold rest
    fun_prop
  have hmul := (hasDerivAt_local_factor n).mul hrest.hasDerivAt
  have hfun : (fun s : ℝ => (2 * Real.sin (minorantKappa * (s - (n : ℝ)))) ^ 2 * rest s) = minorantP := by
    funext s
    unfold minorantP rest
    exact Finset.mul_prod_erase shellResidues
      (fun a : ℕ => (2 * Real.sin (minorantKappa * (s - a))) ^ 2) hn
  rw [← hfun]
  convert hmul using 1
  simp [rest]

lemma hasDerivAt_coe_real (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x := by
  rw [hasDerivAt_iff_isLittleO]
  have hzero : (fun y : ℝ => (y : ℂ) - (x : ℂ) - (y - x) • (1 : ℂ)) = fun _ => 0 := by
    funext y
    rw [Algebra.smul_def, mul_one, map_sub (algebraMap ℝ ℂ)]
    exact sub_self _
  rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

lemma hasDerivAt_freqChar (j : ℤ) (s : ℝ) :
    HasDerivAt (fun t => freqChar j t)
      (freqChar j s * (I * (Real.pi : ℂ) * (j : ℂ) / 18)) s := by
  unfold freqChar
  have hcoe := hasDerivAt_coe_real s
  have hlin := hcoe.const_mul (I * (Real.pi : ℂ) * (j : ℂ) / 18)
  simpa [mul_comm] using hlin.cexp

lemma hasDerivAt_trigEval (c : ℤ → ℂ) (s : ℝ) :
    HasDerivAt (trigEval c)
      (∑ j ∈ Finset.Icc (-15 : ℤ) 15,
        c j * freqChar j s * (I * (Real.pi : ℂ) * (j : ℂ) / 18)) s := by
  unfold trigEval
  refine HasDerivAt.fun_sum (A := fun j t => c j * freqChar j t)
    (A' := fun j => c j * freqChar j s * (I * (Real.pi : ℂ) * (j : ℂ) / 18)) ?_
  intro j _
  have hconst : HasDerivAt (fun _ : ℝ => c j) (0 : ℂ) s := hasDerivAt_const s (c j)
  convert hconst.mul (hasDerivAt_freqChar j s) using 1
  ring

/-- Differentiating a Fourier moment increases its order by one. -/
theorem hasDerivAt_trigMoment (c : ℤ → ℂ) (k : ℕ) (s : ℝ) :
    HasDerivAt
      (fun t => ∑ j ∈ Finset.Icc (-15 : ℤ) 15,
        c j * freqChar j t * (I * (Real.pi : ℂ) * (j : ℂ) / 18) ^ k)
      (∑ j ∈ Finset.Icc (-15 : ℤ) 15,
        c j * freqChar j s * (I * (Real.pi : ℂ) * (j : ℂ) / 18) ^ (k + 1)) s := by
  refine HasDerivAt.fun_sum ?_
  intro j _
  convert ((hasDerivAt_freqChar j s).const_mul (c j)).mul_const
    ((I * (Real.pi : ℂ) * (j : ℂ) / 18) ^ k) using 1
  rw [pow_succ]
  ring

/-- The derivative of the real interpolation polynomial is its first Fourier moment. -/
theorem deriv_minorantP_eq_fourier (s : ℝ) :
    deriv minorantP s =
      (∑ j ∈ Finset.Icc (-15 : ℤ) 15,
        minorantPCoeff j * freqChar j s * (I * (Real.pi : ℂ) * (j : ℂ) / 18)).re := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_trigEval minorantPCoeff s)
  have hfun : (fun t => (trigEval minorantPCoeff t).re) = minorantP := by
    funext t
    change (trigEval (foldCoeff residueList) t).re = _
    rw [← minorantP_fourier]
    simp
  change HasDerivAt (fun t => (trigEval minorantPCoeff t).re) _ s at h
  rw [hfun] at h
  exact h.deriv

/-- The second derivative is the real part of the quadratic Fourier moment. -/
theorem deriv_deriv_minorantP_eq_fourier (s : ℝ) :
    deriv (deriv minorantP) s =
      (∑ j ∈ Finset.Icc (-15 : ℤ) 15,
        minorantPCoeff j * freqChar j s * (I * (Real.pi : ℂ) * (j : ℂ) / 18) ^ 2).re := by
  rw [funext deriv_minorantP_eq_fourier]
  have h := hasDerivAt_trigMoment minorantPCoeff 1 s
  rw [show (1 : ℕ) + 1 = 2 by decide] at h
  simp only [pow_one] at h
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h).deriv

/-- The third derivative is the real part of the cubic Fourier moment. -/
theorem deriv_third_minorantP_eq_fourier (s : ℝ) :
    deriv (deriv (deriv minorantP)) s =
      (∑ j ∈ Finset.Icc (-15 : ℤ) 15,
        minorantPCoeff j * freqChar j s * (I * (Real.pi : ℂ) * (j : ℂ) / 18) ^ 3).re := by
  rw [funext deriv_deriv_minorantP_eq_fourier]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_trigMoment minorantPCoeff 2 s)).deriv

/-- The double zero isolates the local sine factor in the second derivative. -/
theorem deriv_deriv_minorantP_node {n : ℕ} (hn : n ∈ shellResidues) :
    deriv (deriv minorantP) (n : ℝ) = 2 * minorantQN n := by
  let k := minorantKappa
  let localSin : ℝ → ℝ := fun s => Real.sin (k * (s - n))
  let localCos : ℝ → ℝ := fun s => Real.cos (k * (s - n))
  let rest : ℝ → ℝ := fun s => ∏ a ∈ shellResidues.erase n,
    (2 * Real.sin (k * (s - a))) ^ 2
  have hsin (s : ℝ) : HasDerivAt localSin (k * localCos s) s := by
    unfold localSin localCos
    simpa [mul_comm] using (((hasDerivAt_id s).sub_const (n : ℝ)).const_mul k).sin
  have hcos (s : ℝ) : HasDerivAt localCos (-k * localSin s) s := by
    unfold localSin localCos
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (((hasDerivAt_id s).sub_const (n : ℝ)).const_mul k).cos
  have hrest : ContDiff ℝ 2 rest := by
    unfold rest
    fun_prop
  have hrest' : Differentiable ℝ (deriv rest) :=
    (ContDiff.deriv' (n := 1) hrest).differentiable (by norm_num)
  have hP : minorantP = fun s => 4 * localSin s ^ 2 * rest s := by
    funext s
    unfold minorantP localSin rest k
    rw [← Finset.mul_prod_erase _ _ hn]
    ring
  have hderiv : deriv minorantP = fun s =>
      (8 * k * (localSin s * localCos s)) * rest s +
        (4 * localSin s ^ 2) * deriv rest s := by
    funext s
    rw [hP]
    have h := (((hsin s).pow 2).const_mul 4).mul
      ((hrest.differentiable (by norm_num)) s).hasDerivAt
    convert h.deriv using 1
    simp only [Pi.pow_apply]
    ring
  rw [hderiv]
  have hzero : localSin n = 0 := by simp [localSin]
  have hone : localCos n = 1 := by simp [localCos]
  have h := ((((hsin n).mul (hcos n)).const_mul (8 * k)).mul
      ((hrest.differentiable (by norm_num)) n).hasDerivAt).add
    ((((hsin n).pow 2).const_mul 4).mul (hrest' n).hasDerivAt)
  change deriv ((fun y => 8 * k * (localSin * localCos) y) * rest +
    (fun y => 4 * (localSin ^ 2) y) * deriv rest) n = _
  rw [h.deriv, minorantQN_eq_factors hn]
  change _ = 2 * ((2 * k) ^ 2 * rest n)
  simp [Pi.mul_apply, Pi.pow_apply, hzero, hone]
  ring

/-- The two-sided Fourier sum at a shell node gives twice its nodal coefficient. -/
theorem minorantQN_two_sided {n : ℕ} (hn : n ∈ shellResidues) :
    (∑ j ∈ Finset.Icc (-15 : ℤ) 15,
      minorantPCoeff j * freqChar j (n : ℝ) *
        (I * (Real.pi : ℂ) * (j : ℂ) / 18) ^ 2).re = 2 * minorantQN n := by
  rw [← deriv_deriv_minorantP_eq_fourier, deriv_deriv_minorantP_node hn]

/-- At a shell node the first moment vanishes, because `P` has a double zero there. -/
lemma column_moment_zero {n : ℕ} (hn : n ∈ shellResidues) :
    ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, (ℓ : ℂ) * columnCoeff (n : ℝ) ℓ = 0 := by
  have hfun : trigEval (foldCoeff residueList) = fun s => (minorantP s : ℂ) := by
    funext s
    exact (minorantP_fourier s).symm
  have htrig := hasDerivAt_trigEval (foldCoeff residueList) (n : ℝ)
  rw [hfun] at htrig
  have hcomp :=
    HasDerivAt.scomp (x := (n : ℝ)) (hasDerivAt_coe_real (minorantP (n : ℝ)))
      (hasDerivAt_minorantP_node hn)
  have hreal : HasDerivAt (fun s : ℝ => (minorantP s : ℂ)) (0 : ℂ) (n : ℝ) := by
    convert hcomp using 1
    · funext s
      rfl
    · simp
  have hderiv := htrig.unique hreal
  have hfactor : ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15,
      foldCoeff residueList ℓ * freqChar ℓ (n : ℝ) *
        (I * (Real.pi : ℂ) * (ℓ : ℂ) / 18) =
      (I * (Real.pi : ℂ) / 18) *
        ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, (ℓ : ℂ) * columnCoeff (n : ℝ) ℓ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ℓ _
    unfold columnCoeff minorantPCoeff freqChar
    have hℓ : (ℓ : ℂ) = ((ℓ : ℝ) : ℂ) := by push_cast; rfl
    rw [hℓ]
    ring
  have hzero : (I * (Real.pi : ℂ) / 18) *
      ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, (ℓ : ℂ) * columnCoeff (n : ℝ) ℓ = 0 := by
    rw [← hfactor, hderiv]
  have hne : I * (Real.pi : ℂ) / 18 ≠ 0 := by
    apply div_ne_zero
    · simp [Complex.I_ne_zero, Real.pi_ne_zero]
    · norm_num
  exact (mul_eq_zero.mp hzero).resolve_left hne

lemma integral_cexp_linear (ω : ℂ) (a : ℝ) (hω : ω ≠ 0) :
    ∫ t in (0 : ℝ)..a, cexp (ω * t) = (cexp (ω * a) - 1) / ω := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun s : ℝ => cexp (ω * s) / ω) (cexp (ω * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => ω * (s : ℂ)) ω t := by
      simpa using (hasDerivAt_coe_real t).const_mul ω
    have hexp := hlin.cexp
    have hdiv := hexp.div_const ω
    convert hdiv using 1
    field_simp [hω]
  have hint : IntervalIntegrable (fun t : ℝ => cexp (ω * t)) volume 0 a :=
    (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).intervalIntegrable _ _
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hsub, show ω * ((0 : ℝ) : ℂ) = 0 by push_cast; ring, Complex.exp_zero]
  field_simp [hω]

/-- `(e^{iπ a u} - 1)/u = iπ ∫₀^a e^{iπ t u} dt`. -/
lemma exp_sub_one_integral (a u : ℝ) (hu : u ≠ 0) :
    (cexp (I * Real.pi * a * u) - 1) / u =
      I * Real.pi * ∫ t in (0 : ℝ)..a, cexp (I * Real.pi * t * u) := by
  have hω : I * (Real.pi : ℂ) * u ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    · exact_mod_cast hu
  have hint := integral_cexp_linear (I * Real.pi * u) a hω
  have hcomm : I * Real.pi * a * u = I * Real.pi * u * a := by ring
  calc
    (cexp (I * Real.pi * a * u) - 1) / u
        = (cexp (I * Real.pi * u * a) - 1) / u := by rw [hcomm]
    _ = I * Real.pi * ((cexp (I * Real.pi * u * a) - 1) / (I * Real.pi * u)) := by
          field_simp [hω]
    _ = I * Real.pi * ∫ t in (0 : ℝ)..a, cexp (I * Real.pi * u * t) := by
          rw [← hint]
    _ = I * Real.pi * ∫ t in (0 : ℝ)..a, cexp (I * Real.pi * t * u) := by
          congr 1
          refine intervalIntegral.integral_congr (fun t _ => ?_)
          congr 1
          ring

lemma integral_weight_cexp (ω : ℂ) (a : ℝ) (hω : ω ≠ 0) :
    ∫ t in (0 : ℝ)..a, (a - t) * cexp (ω * t) =
      (cexp (ω * a) - 1 - a * ω) / ω ^ 2 := by
  let φ : ℝ → ℂ := fun t => cexp (ω * t) * (ω * (a - t) + 1) / ω ^ 2
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) a, HasDerivAt φ ((a - t) * cexp (ω * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => ω * (s : ℂ)) ω t := by
      simpa using (hasDerivAt_coe_real t).const_mul ω
    have hexp := hlin.cexp
    have haff : HasDerivAt (fun s : ℝ => ω * (a - s) + 1) (-ω) t := by
      have hneg := (hasDerivAt_coe_real t).const_mul (-1)
      have hbase := (hasDerivAt_const t (a : ℂ)).add hneg
      have hmul := hbase.const_mul ω
      have haff0 := hmul.add (hasDerivAt_const t (1 : ℂ))
      convert haff0 using 1
      · funext s
        simp only [Pi.add_apply]
        ring_nf
      · ring_nf
    have hmul := hexp.mul haff
    have hdiv := hmul.div_const (ω ^ 2)
    convert hdiv using 1
    field_simp [hω]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (a - t) * cexp (ω * t)) volume 0 a :=
    ((continuous_const.sub continuous_ofReal).mul
      (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal))).intervalIntegrable _ _
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hφa : φ a = cexp (ω * a) / ω ^ 2 := by
    unfold φ
    ring
  have hφ0 : φ 0 = (a * ω + 1) / ω ^ 2 := by
    unfold φ
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring_nf
  rw [hsub, hφa, hφ0]
  ring

/-- `(e^{iπ a u} - 1 - iπ a u)/u² = -π² ∫₀^a (a - t) e^{iπ t u} dt`. -/
lemma exp_quadratic_integral (a u : ℝ) (hu : u ≠ 0) :
    (cexp (I * Real.pi * a * u) - 1 - I * Real.pi * a * u) / u ^ 2 =
      -Real.pi ^ 2 * ∫ t in (0 : ℝ)..a, (a - t) * cexp (I * Real.pi * t * u) := by
  have hω : I * (Real.pi : ℂ) * u ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    · exact_mod_cast hu
  have hint := integral_weight_cexp (I * Real.pi * u) a hω
  have hsq : (I * (Real.pi : ℂ) * u) ^ 2 = -Real.pi ^ 2 * u ^ 2 := by
    have hpow : (I * (Real.pi : ℂ) * u) ^ 2 = I ^ 2 * ((Real.pi : ℂ) * u) ^ 2 := by ring
    rw [hpow, Complex.I_sq]
    ring
  calc
    (cexp (I * Real.pi * a * u) - 1 - I * Real.pi * a * u) / u ^ 2
        = (cexp (I * Real.pi * u * a) - 1 - a * (I * Real.pi * u)) / u ^ 2 := by ring_nf
    _ = -Real.pi ^ 2 *
          ((cexp (I * Real.pi * u * a) - 1 - a * (I * Real.pi * u)) /
            (I * Real.pi * u) ^ 2) := by
          rw [hsq]
          field_simp [hω, hu]
    _ = -Real.pi ^ 2 * ∫ t in (0 : ℝ)..a, (a - t) * cexp (I * Real.pi * u * t) := by
          rw [← hint]
    _ = -Real.pi ^ 2 * ∫ t in (0 : ℝ)..a, (a - t) * cexp (I * Real.pi * t * u) := by
          congr 1
          refine intervalIntegral.integral_congr (fun t _ => ?_)
          congr 1
          ring_nf

/-- Off a shell node, `P(n+u)/u²` is the integral of the cosine tail against the wave. -/
theorem minorantP_tail_integral {n : ℕ} (hn : n ∈ shellResidues) {u : ℝ} (hu : u ≠ 0) :
    (minorantP ((n : ℝ) + u) : ℂ) / u ^ 2 =
      -Real.pi ^ 2 * ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ *
        ∫ t in (0 : ℝ)..minorantAtom ℓ,
          (minorantAtom ℓ - t) * cexp (I * Real.pi * t * u) := by
  have hmoment : ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15,
      minorantAtom ℓ * columnCoeff (n : ℝ) ℓ = 0 := by
    have hpull : ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15,
        (minorantAtom ℓ : ℂ) * columnCoeff (n : ℝ) ℓ =
        ((1 : ℂ) / 18) * ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, (ℓ : ℂ) * columnCoeff (n : ℝ) ℓ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro ℓ _
      unfold minorantAtom
      push_cast
      ring
    rw [hpull, column_moment_zero hn, mul_zero]
  have hpoly : ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15,
      columnCoeff (n : ℝ) ℓ * (1 + I * Real.pi * minorantAtom ℓ * u) = 0 := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, column_sum_zero hn]
    have hB : ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15,
        columnCoeff (n : ℝ) ℓ * (I * Real.pi * minorantAtom ℓ * u) = 0 := by
      have hpull : ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15,
          columnCoeff (n : ℝ) ℓ * (I * Real.pi * minorantAtom ℓ * u) =
          (I * Real.pi * u) * ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15,
            minorantAtom ℓ * columnCoeff (n : ℝ) ℓ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro ℓ _
        ring
      rw [hpull, hmoment, mul_zero]
    rw [hB, add_zero]
  have hP : (minorantP ((n : ℝ) + u) : ℂ) =
      ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15,
        columnCoeff (n : ℝ) ℓ * cexp (I * Real.pi * minorantAtom ℓ * u) := by
    have hf := minorantP_fourier ((n : ℝ) + u)
    unfold trigEval at hf
    rw [hf]
    refine Finset.sum_congr rfl ?_
    intro ℓ _
    unfold columnCoeff minorantPCoeff freqChar
    have hsplit : I * (Real.pi : ℂ) * (ℓ : ℂ) / 18 * (((n : ℝ) + u : ℝ) : ℂ) =
        I * Real.pi * (ℓ : ℝ) / 18 * (n : ℝ) + I * Real.pi * minorantAtom ℓ * u := by
      unfold minorantAtom
      push_cast
      ring
    rw [hsplit, Complex.exp_add]
    ring
  have hdrop : ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15,
      columnCoeff (n : ℝ) ℓ * cexp (I * Real.pi * minorantAtom ℓ * u) =
      ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ *
        (cexp (I * Real.pi * minorantAtom ℓ * u) - 1
          - I * Real.pi * minorantAtom ℓ * u) := by
    have hsub : ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15,
        columnCoeff (n : ℝ) ℓ * cexp (I * Real.pi * minorantAtom ℓ * u) -
        ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15,
          columnCoeff (n : ℝ) ℓ * (1 + I * Real.pi * minorantAtom ℓ * u) =
        ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ *
          (cexp (I * Real.pi * minorantAtom ℓ * u) -
            (1 + I * Real.pi * minorantAtom ℓ * u)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro ℓ _
      ring
    rw [hpoly, sub_zero] at hsub
    refine hsub.trans ?_
    refine Finset.sum_congr rfl ?_
    intro ℓ _
    ring
  calc
    (minorantP ((n : ℝ) + u) : ℂ) / u ^ 2
        = (∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ *
            (cexp (I * Real.pi * minorantAtom ℓ * u) - 1
              - I * Real.pi * minorantAtom ℓ * u)) / u ^ 2 := by
          rw [hP, hdrop]
    _ = ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ *
          ((cexp (I * Real.pi * minorantAtom ℓ * u) - 1
            - I * Real.pi * minorantAtom ℓ * u) / u ^ 2) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl ?_
          intro ℓ _
          ring
    _ = -Real.pi ^ 2 * ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ *
          ∫ t in (0 : ℝ)..minorantAtom ℓ,
            (minorantAtom ℓ - t) * cexp (I * Real.pi * t * u) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro ℓ _
          rw [exp_quadratic_integral (minorantAtom ℓ) u hu]
          ring

/-- Off a shell node, `P(n+u)/u` is the integral of the cotangent tail against the wave. -/
theorem minorantP_slope_integral {n : ℕ} (hn : n ∈ shellResidues) {u : ℝ} (hu : u ≠ 0) :
    (minorantP ((n : ℝ) + u) : ℂ) / u =
      I * Real.pi * ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ *
        ∫ t in (0 : ℝ)..minorantAtom ℓ, cexp (I * Real.pi * t * u) := by
  have hP : (minorantP ((n : ℝ) + u) : ℂ) =
      ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15,
        columnCoeff (n : ℝ) ℓ * cexp (I * Real.pi * minorantAtom ℓ * u) := by
    have hf := minorantP_fourier ((n : ℝ) + u)
    unfold trigEval at hf
    rw [hf]
    refine Finset.sum_congr rfl ?_
    intro ℓ _
    unfold columnCoeff minorantPCoeff freqChar
    have hsplit : I * (Real.pi : ℂ) * (ℓ : ℂ) / 18 * (((n : ℝ) + u : ℝ) : ℂ) =
        I * Real.pi * (ℓ : ℝ) / 18 * (n : ℝ) + I * Real.pi * minorantAtom ℓ * u := by
      unfold minorantAtom
      push_cast
      ring
    rw [hsplit, Complex.exp_add]
    ring
  have hdrop : ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15,
      columnCoeff (n : ℝ) ℓ * cexp (I * Real.pi * minorantAtom ℓ * u) =
      ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ *
        (cexp (I * Real.pi * minorantAtom ℓ * u) - 1) := by
    have hsub : ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15,
        columnCoeff (n : ℝ) ℓ * cexp (I * Real.pi * minorantAtom ℓ * u) -
        ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ * 1 =
        ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ *
          (cexp (I * Real.pi * minorantAtom ℓ * u) - 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro ℓ _
      ring
    simpa [column_sum_zero hn] using hsub
  calc
    (minorantP ((n : ℝ) + u) : ℂ) / u
        = (∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ *
            (cexp (I * Real.pi * minorantAtom ℓ * u) - 1)) / u := by
          rw [hP, hdrop]
    _ = ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ *
          ((cexp (I * Real.pi * minorantAtom ℓ * u) - 1) / u) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl ?_
          intro ℓ _
          ring
    _ = I * Real.pi * ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ *
          ∫ t in (0 : ℝ)..minorantAtom ℓ, cexp (I * Real.pi * t * u) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro ℓ _
          rw [exp_sub_one_integral (minorantAtom ℓ) u hu]
          ring

end Hyperu.Minorant
