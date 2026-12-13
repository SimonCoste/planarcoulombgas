module

public import Hyperu.Minorant.OperatorBounds
public import Hyperu.Minorant.OwnSide
public import Hyperu.Minorant.Profiles
public import Hyperu.Minorant.RadialSchwartz
public import Hyperu.Minorant.Tail
public import Hyperu.Minorant.WaveColumns
public import Hyperu.Minorant.Waves

@[expose] public section

/-!
# One opposite-side Fourier wave, in jet coordinates.

After multiplication by `e^{π h s}`, the transform `ˆΦ_{k,t}` is the oscillation
`λ_k(t) exp(i π ζ_{k,h}(t) s)`. Its value and derivative are the input of
`wave_jet`.
-/

open Complex FourierTransform
open scoped FourierTransform

namespace Hyperu.Minorant

theorem weighted_fourier_wave {k t : ℝ} (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s) :
    (minorantJWeight s : ℂ) * 𝓕 (gaussC (waveParam k t)) (radiusPoint s) =
      waveLambda k t * cexp (I * Real.pi * waveZeta k (minorantH : ℝ) t * s) := by
  have hnorm : (triB : ℂ) * (‖radiusPoint s‖ : ℂ) ^ 2 = s := by
    exact_mod_cast (by simpa [minorantS] using minorantS_radiusPoint hs)
  rw [fourier_wave_damped (v := (minorantH : ℝ)) hk (radiusPoint s), hnorm]
  unfold minorantJWeight
  have hcancel : (Real.exp (Real.pi * (minorantH : ℝ) * s) : ℂ) *
      cexp (-(Real.pi : ℂ) * (minorantH : ℝ) * s) = 1 := by
    rw [ofReal_exp, ← exp_add]
    have : ↑(Real.pi * (minorantH : ℝ) * s) +
        -(Real.pi : ℂ) * (minorantH : ℝ) * s = 0 := by
      push_cast
      ring
    rw [this, exp_zero]
  calc
    (Real.exp (Real.pi * (minorantH : ℝ) * s) : ℂ) *
        (waveLambda k t * cexp (-(Real.pi : ℂ) * (minorantH : ℝ) * s) *
          cexp (I * Real.pi * waveZeta k (minorantH : ℝ) t * s)) =
        waveLambda k t *
          ((Real.exp (Real.pi * (minorantH : ℝ) * s) : ℂ) *
            cexp (-(Real.pi : ℂ) * (minorantH : ℝ) * s)) *
          cexp (I * Real.pi * waveZeta k (minorantH : ℝ) t * s) := by ring
    _ = waveLambda k t * cexp (I * Real.pi * waveZeta k (minorantH : ℝ) t * s) := by
      rw [hcancel]
      ring

theorem hasDerivAt_weighted_wave {k t : ℝ} (s : ℝ) :
    HasDerivAt (fun u : ℝ => waveLambda k t *
        cexp ((I * Real.pi * waveZeta k (minorantH : ℝ) t) * u))
      (waveLambda k t * (cexp ((I * Real.pi * waveZeta k (minorantH : ℝ) t) * s) *
        (I * Real.pi * waveZeta k (minorantH : ℝ) t))) s :=
  (hasDerivAt_expLine (I * Real.pi * waveZeta k (minorantH : ℝ) t) s).const_mul
    (waveLambda k t)

/-- Cancelling this wave changes the node coordinates by the formula in
\eqref{eq:appB-wavejet}. -/
lemma fourier_waveSchwartz_eq {k t : ℝ} (hk : 0 < k) (x : Plane) :
    (𝓕 (waveSchwartz k t hk)) x = 𝓕 (gaussC (waveParam k t)) x := by
  rw [SchwartzMap.fourier_coe]
  have hfun : (⇑(waveSchwartz k t hk)) = gaussC (waveParam k t) := by
    ext y
    exact waveSchwartz_apply k t hk y
  rw [hfun]

lemma minorantColumnWave_finite {n k : ℝ} (hk : 0 < k) (x : Plane) :
    minorantColumnWave n k hk x =
      ∑ j ∈ Finset.range 16,
        columnCsc (j : ℤ) n * waveSchwartz k (minorantAtom (j : ℤ)) hk x := by
  rw [minorantColumnWave_apply]
  have hsum : ∑' j, (columnWaveCoeff n j • waveSchwartz k (columnWaveFreq j) hk x : ℂ) =
      ∑ j ∈ Finset.range 16,
        (columnWaveCoeff n j • waveSchwartz k (columnWaveFreq j) hk x : ℂ) :=
    tsum_eq_sum (f := fun j : ℕ =>
      (columnWaveCoeff n j • waveSchwartz k (columnWaveFreq j) hk x : ℂ))
      (s := Finset.range 16) (fun j hj => by
        have hj16 : ¬ j < 16 := by simpa [Finset.mem_range] using hj
        simp [columnWaveCoeff, hj16])
  rw [hsum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj16 : j < 16 := by simpa [Finset.mem_range] using hj
  simp [columnWaveCoeff, columnWaveFreq, hj16, smul_eq_mul]

lemma schwartz_sum_apply {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → SchwartzMap Plane ℂ) (x : Plane) :
    (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, Finset.sum_insert ha, ih]

lemma minorantColumnWave_sum {n k : ℝ} (hk : 0 < k) :
    minorantColumnWave n k hk =
      ∑ j ∈ Finset.range 16,
        columnCsc (j : ℤ) n • waveSchwartz k (minorantAtom (j : ℤ)) hk := by
  ext x
  rw [minorantColumnWave_finite hk x, schwartz_sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [smul_eq_mul]

/-- The weighted cosine column is the sum of its sixteen atomic oscillations. -/
theorem weighted_column_wave {n k : ℝ} (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s) :
    (minorantJWeight s : ℂ) * (𝓕 (minorantColumnWave n k hk)) (radiusPoint s) =
      ∑ j ∈ Finset.range 16,
        columnCsc (j : ℤ) n * waveLambda k (minorantAtom j) *
          cexp (I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom j) * s) := by
  rw [minorantColumnWave_sum hk]
  rw [← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ)]
  rw [map_sum (SchwartzMap.fourierTransformCLM ℂ)]
  simp_rw [map_smul (SchwartzMap.fourierTransformCLM ℂ),
    SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ)]
  rw [schwartz_sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_apply, smul_eq_mul, mul_assoc]
  rw [fourier_waveSchwartz_eq hk (radiusPoint s),
    mul_left_comm ((minorantJWeight s) : ℂ), weighted_fourier_wave hk hs]
  ring

lemma minorantColumnCotWave_finite {n k : ℝ} (hk : 0 < k) (x : Plane) :
    minorantColumnCotWave n k hk x =
      ∑ j ∈ Finset.range 16,
        columnCot (j : ℤ) n * waveSchwartz k (minorantAtom (j : ℤ)) hk x := by
  rw [minorantColumnCotWave_apply]
  have hsum : ∑' j, (columnCotWaveCoeff n j • waveSchwartz k (columnWaveFreq j) hk x : ℂ) =
      ∑ j ∈ Finset.range 16,
        (columnCotWaveCoeff n j • waveSchwartz k (columnWaveFreq j) hk x : ℂ) :=
    tsum_eq_sum (f := fun j : ℕ =>
      (columnCotWaveCoeff n j • waveSchwartz k (columnWaveFreq j) hk x : ℂ))
      (s := Finset.range 16) (fun j hj => by
        have hj16 : ¬ j < 16 := by simpa [Finset.mem_range] using hj
        simp [columnCotWaveCoeff, hj16])
  rw [hsum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj16 : j < 16 := by simpa [Finset.mem_range] using hj
  simp [columnCotWaveCoeff, columnWaveFreq, hj16, smul_eq_mul]

lemma minorantColumnCotWave_sum {n k : ℝ} (hk : 0 < k) :
    minorantColumnCotWave n k hk =
      ∑ j ∈ Finset.range 16,
        columnCot (j : ℤ) n • waveSchwartz k (minorantAtom (j : ℤ)) hk := by
  ext x
  rw [minorantColumnCotWave_finite hk x, schwartz_sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [smul_eq_mul]

/-- The weighted cotangent column is the sum of its sixteen atomic oscillations. -/
theorem weighted_column_cot_wave {n k : ℝ} (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s) :
    (minorantJWeight s : ℂ) * (𝓕 (minorantColumnCotWave n k hk)) (radiusPoint s) =
      ∑ j ∈ Finset.range 16,
        columnCot (j : ℤ) n * waveLambda k (minorantAtom j) *
          cexp (I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom j) * s) := by
  rw [minorantColumnCotWave_sum hk]
  rw [← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ)]
  rw [map_sum (SchwartzMap.fourierTransformCLM ℂ)]
  simp_rw [map_smul (SchwartzMap.fourierTransformCLM ℂ),
    SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ)]
  rw [schwartz_sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_apply, smul_eq_mul, mul_assoc]
  rw [fourier_waveSchwartz_eq hk (radiusPoint s),
    mul_left_comm ((minorantJWeight s) : ℂ), weighted_fourier_wave hk hs]
  ring

/-- Differentiating the cosine column term by term. -/
theorem hasDerivAt_weighted_column_wave {n k : ℝ} (_hk : 0 < k) (s : ℝ) :
    HasDerivAt (fun u : ℝ => ∑ j ∈ Finset.range 16,
        columnCsc (j : ℤ) n * waveLambda k (minorantAtom (j : ℤ)) *
          cexp ((I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ))) * u))
      (∑ j ∈ Finset.range 16,
        columnCsc (j : ℤ) n * (waveLambda k (minorantAtom (j : ℤ)) *
          (cexp ((I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ))) * s) *
            (I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)))))) s := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  simpa [mul_assoc] using
    (hasDerivAt_weighted_wave (k := k) (t := minorantAtom (j : ℤ)) s).const_mul
      (columnCsc (j : ℤ) n)

/-- Differentiating the cotangent column term by term. -/
theorem hasDerivAt_weighted_column_cot_wave {n k : ℝ} (_hk : 0 < k) (s : ℝ) :
    HasDerivAt (fun u : ℝ => ∑ j ∈ Finset.range 16,
        columnCot (j : ℤ) n * waveLambda k (minorantAtom (j : ℤ)) *
          cexp ((I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ))) * u))
      (∑ j ∈ Finset.range 16,
        columnCot (j : ℤ) n * (waveLambda k (minorantAtom (j : ℤ)) *
          (cexp ((I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ))) * s) *
            (I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)))))) s := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  simpa [mul_assoc] using
    (hasDerivAt_weighted_wave (k := k) (t := minorantAtom (j : ℤ)) s).const_mul
      (columnCot (j : ℤ) n)

/-- Cancelling a sum of jets is the sum of the cancellations. -/
lemma jetCorrection_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (Q D : ℂ) (z z' : ι → ℂ) :
    jetCorrection Q D (∑ i ∈ s, z i) (∑ i ∈ s, z' i) =
      ∑ i ∈ s, jetCorrection Q D (z i) (z' i) := by
  induction s using Finset.induction_on with
  | empty => simp [jetCorrection]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : jetCorrection Q D (z a + ∑ i ∈ s, z i) (z' a + ∑ i ∈ s, z' i) =
        jetCorrection Q D (z a) (z' a) +
          jetCorrection Q D (∑ i ∈ s, z i) (∑ i ∈ s, z' i) := by
      unfold jetCorrection
      ext <;> simp [mul_add, mul_sub, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc]
    rw [hadd, ih]

lemma jetCorrection_const_mul (Q D c z z' : ℂ) :
    jetCorrection Q D (c * z) (c * z') =
      (c * (jetCorrection Q D z z').1, c * (jetCorrection Q D z z').2) := by
  unfold jetCorrection
  ext <;> ring

theorem weighted_wave_correction {k t : ℝ} (Q D : ℂ) (n : ℝ) :
    jetCorrection Q D
      (waveLambda k t * cexp (I * Real.pi * waveZeta k (minorantH : ℝ) t * n))
      (waveLambda k t * cexp (I * Real.pi * waveZeta k (minorantH : ℝ) t * n) *
        (I * Real.pi * waveZeta k (minorantH : ℝ) t)) =
      (Q⁻¹ * waveLambda k t * cexp (I * Real.pi * waveZeta k (minorantH : ℝ) t * n) * -1,
        Q⁻¹ * waveLambda k t * cexp (I * Real.pi * waveZeta k (minorantH : ℝ) t * n) *
          (D - I * Real.pi * waveZeta k (minorantH : ℝ) t)) := by
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    wave_jet Q D (waveLambda k t)
      (cexp (I * Real.pi * waveZeta k (minorantH : ℝ) t * n))
      (waveZeta k (minorantH : ℝ) t)

/-- Cancelling the cosine column is the sum of the sixteen wave cancellations. -/
theorem column_wave_jet {n k : ℝ} (_hk : 0 < k) (Q D : ℂ) (s : ℝ) :
    jetCorrection Q D
      (∑ j ∈ Finset.range 16,
        columnCsc (j : ℤ) n *
          (waveLambda k (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s)))
      (∑ j ∈ Finset.range 16,
        columnCsc (j : ℤ) n *
          (waveLambda k (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
            (I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ))))) =
      ∑ j ∈ Finset.range 16,
        (columnCsc (j : ℤ) n *
            (Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
              cexp (I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) * -1),
          columnCsc (j : ℤ) n *
            (Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
              cexp (I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
              (D - I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ))))) := by
  rw [jetCorrection_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [jetCorrection_const_mul, weighted_wave_correction]

/-- Cancelling the cotangent column is the sum of the sixteen wave cancellations. -/
theorem column_cot_wave_jet {n k : ℝ} (_hk : 0 < k) (Q D : ℂ) (s : ℝ) :
    jetCorrection Q D
      (∑ j ∈ Finset.range 16,
        columnCot (j : ℤ) n *
          (waveLambda k (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s)))
      (∑ j ∈ Finset.range 16,
        columnCot (j : ℤ) n *
          (waveLambda k (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
            (I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ))))) =
      ∑ j ∈ Finset.range 16,
        (columnCot (j : ℤ) n *
            (Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
              cexp (I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) * -1),
          columnCot (j : ℤ) n *
            (Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
              cexp (I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
              (D - I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ))))) := by
  rw [jetCorrection_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [jetCorrection_const_mul, weighted_wave_correction]

lemma atom_le_five_six (j : ℕ) (hj : j < 16) :
    0 ≤ minorantAtom (j : ℤ) ∧ minorantAtom (j : ℤ) ≤ 5 / 6 := by
  unfold minorantAtom
  constructor
  · positivity
  · have hj15 : (j : ℝ) ≤ 15 := by exact_mod_cast (Nat.le_pred_of_lt hj)
    have hdiv : (j : ℝ) / 18 ≤ 15 / 18 := by
      gcongr
    exact hdiv.trans_eq (by norm_num)

lemma pair_sum_l1 {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℂ × ℂ) :
    ‖(∑ i ∈ s, p i).1‖ + ‖(∑ i ∈ s, p i).2‖ ≤
      ∑ i ∈ s, (‖(p i).1‖ + ‖(p i).2‖) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Prod.fst_add, Prod.snd_add]
    have h1 := norm_add_le (p a).1 (∑ i ∈ s, p i).1
    have h2 := norm_add_le (p a).2 (∑ i ∈ s, p i).2
    linarith

/-- The cosine column, summed over its sixteen atoms, is at most the endpoint envelope. -/
theorem column_wave_jet_le_endpoint {n k s : ℝ} (hk : 0 < k) (hs : 1 ≤ s)
    (hkH : k = minorantH ∨ k = minorantHH) (Q D : ℂ) (hQ : Q ≠ 0) :
    ‖(jetCorrection Q D
        (∑ j ∈ Finset.range 16,
          columnCsc (j : ℤ) n *
            (waveLambda k (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s)))
        (∑ j ∈ Finset.range 16,
          columnCsc (j : ℤ) n *
            (waveLambda k (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
              (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)))))).1‖ +
      ‖(jetCorrection Q D
        (∑ j ∈ Finset.range 16,
          columnCsc (j : ℤ) n *
            (waveLambda k (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s)))
        (∑ j ∈ Finset.range 16,
          columnCsc (j : ℤ) n *
            (waveLambda k (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
              (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)))))).2‖ ≤
      ∑ j ∈ Finset.range 16,
        ‖columnCsc (j : ℤ) n‖ * ‖Q‖⁻¹ *
          (1 + ‖D‖ + ‖Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ))‖) *
          (Real.sqrt (waveX k (5 / 6)) * Real.exp (-waveE k (minorantH : ℝ) (5 / 6) * s)) := by
  rw [column_wave_jet hk Q D s]
  refine (pair_sum_l1 (Finset.range 16) _).trans ?_
  refine Finset.sum_le_sum fun j hj => ?_
  have hj16 : j < 16 := by simpa [Finset.mem_range] using hj
  have hmem := atom_le_five_six j hj16
  have hwave := wave_jet_le_endpoint (k := k) (v := (minorantH : ℝ))
    (t := minorantAtom (j : ℤ)) (n := s) hk hmem.1 hmem.2 hs hkH Q D hQ
  have hscale : ‖columnCsc (j : ℤ) n *
        (Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
          cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
            -1)‖ +
      ‖columnCsc (j : ℤ) n *
        (Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
          cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
          (D - Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ))))‖ =
      ‖columnCsc (j : ℤ) n‖ *
        (‖Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
            cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
              -1‖ +
          ‖Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
            cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
            (D - Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)))‖) := by
    simp only [norm_mul, mul_add]
  rw [hscale]
  have hjet := weighted_wave_correction (k := k) (t := minorantAtom (j : ℤ)) Q D s
  rw [hjet] at hwave
  have hplain : ‖Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
        cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) * -1‖ +
      ‖Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
        cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
          (D - Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)))‖ ≤
      ‖Q‖⁻¹ * (1 + ‖D‖ + ‖Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ))‖) *
        (Real.sqrt (waveX k (5 / 6)) * Real.exp (-waveE k (minorantH : ℝ) (5 / 6) * s)) := by
    simpa using hwave
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left hplain (norm_nonneg (columnCsc (j : ℤ) n))

/-- The cotangent column, summed over its sixteen atoms, is at most the endpoint envelope. -/
theorem column_cot_wave_jet_le_endpoint {n k s : ℝ} (hk : 0 < k) (hs : 1 ≤ s)
    (hkH : k = minorantH ∨ k = minorantHH) (Q D : ℂ) (hQ : Q ≠ 0) :
    ‖(jetCorrection Q D
        (∑ j ∈ Finset.range 16,
          columnCot (j : ℤ) n *
            (waveLambda k (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s)))
        (∑ j ∈ Finset.range 16,
          columnCot (j : ℤ) n *
            (waveLambda k (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
              (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)))))).1‖ +
      ‖(jetCorrection Q D
        (∑ j ∈ Finset.range 16,
          columnCot (j : ℤ) n *
            (waveLambda k (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s)))
        (∑ j ∈ Finset.range 16,
          columnCot (j : ℤ) n *
            (waveLambda k (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
              (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)))))).2‖ ≤
      ∑ j ∈ Finset.range 16,
        ‖columnCot (j : ℤ) n‖ * ‖Q‖⁻¹ *
          (1 + ‖D‖ + ‖Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ))‖) *
          (Real.sqrt (waveX k (5 / 6)) * Real.exp (-waveE k (minorantH : ℝ) (5 / 6) * s)) := by
  rw [column_cot_wave_jet hk Q D s]
  refine (pair_sum_l1 (Finset.range 16) _).trans ?_
  refine Finset.sum_le_sum fun j hj => ?_
  have hj16 : j < 16 := by simpa [Finset.mem_range] using hj
  have hmem := atom_le_five_six j hj16
  have hwave := wave_jet_le_endpoint (k := k) (v := (minorantH : ℝ))
    (t := minorantAtom (j : ℤ)) (n := s) hk hmem.1 hmem.2 hs hkH Q D hQ
  have hscale : ‖columnCot (j : ℤ) n *
        (Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
          cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
            -1)‖ +
      ‖columnCot (j : ℤ) n *
        (Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
          cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
          (D - Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ))))‖ =
      ‖columnCot (j : ℤ) n‖ *
        (‖Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
            cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
              -1‖ +
          ‖Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
            cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
            (D - Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)))‖) := by
    simp only [norm_mul, mul_add]
  rw [hscale]
  have hjet := weighted_wave_correction (k := k) (t := minorantAtom (j : ℤ)) Q D s
  rw [hjet] at hwave
  have hplain : ‖Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
        cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) * -1‖ +
      ‖Q⁻¹ * waveLambda k (minorantAtom (j : ℤ)) *
        cexp (Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)) * s) *
          (D - Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ)))‖ ≤
      ‖Q‖⁻¹ * (1 + ‖D‖ + ‖Complex.I * Real.pi * waveZeta k (minorantH : ℝ) (minorantAtom (j : ℤ))‖) *
        (Real.sqrt (waveX k (5 / 6)) * Real.exp (-waveE k (minorantH : ℝ) (5 / 6) * s)) := by
    simpa using hwave
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left hplain (norm_nonneg (columnCot (j : ℤ) n))

noncomputable def columnPref (mass : ℤ → ℝ → ℂ) (n : ℝ) (Q D : ℂ) : ℝ :=
  ∑ j ∈ Finset.range 16,
    ‖mass (j : ℤ) n‖ * ‖Q‖⁻¹ *
      (1 + ‖D‖ + ‖Complex.I * Real.pi *
        waveZeta (minorantH) (minorantH : ℝ) (minorantAtom (j : ℤ))‖) *
      Real.sqrt (waveX (minorantH) (5 / 6))

private lemma column_pref_pull (mass : ℤ → ℝ → ℂ) (n s : ℝ) (Q D : ℂ) :
    ∑ j ∈ Finset.range 16,
      ‖mass (j : ℤ) n‖ * ‖Q‖⁻¹ *
        (1 + ‖D‖ + ‖Complex.I * Real.pi *
          waveZeta (minorantH) (minorantH : ℝ) (minorantAtom (j : ℤ))‖) *
        (Real.sqrt (waveX (minorantH) (5 / 6)) *
          Real.exp (-waveE (minorantH) (minorantH : ℝ) (5 / 6) * s)) =
      columnPref mass n Q D *
        Real.exp (-waveE (minorantH) (minorantH : ℝ) (5 / 6) * s) := by
  unfold columnPref
  have hpoint : ∀ j ∈ Finset.range 16,
      ‖mass (j : ℤ) n‖ * ‖Q‖⁻¹ *
        (1 + ‖D‖ + ‖Complex.I * Real.pi *
          waveZeta (minorantH) (minorantH : ℝ) (minorantAtom (j : ℤ))‖) *
        (Real.sqrt (waveX (minorantH) (5 / 6)) *
          Real.exp (-waveE (minorantH) (minorantH : ℝ) (5 / 6) * s)) =
        (‖mass (j : ℤ) n‖ * ‖Q‖⁻¹ *
          (1 + ‖D‖ + ‖Complex.I * Real.pi *
            waveZeta (minorantH) (minorantH : ℝ) (minorantAtom (j : ℤ))‖) *
          Real.sqrt (waveX (minorantH) (5 / 6))) *
          Real.exp (-waveE (minorantH) (minorantH : ℝ) (5 / 6) * s) := by
    intro j _
    ring
  refine Eq.trans (Finset.sum_congr rfl hpoint) ?_
  rw [← Finset.sum_mul]

/-- Once the cosine masses fit in the variation `119`, a node at distance
at least `36` contributes less than `schurDelta`. -/
theorem column_wave_jet_far_lt {n s : ℝ} (hs : 36 ≤ s) (Q D : ℂ) (hQ : Q ≠ 0)
    (hpref : columnPref columnCsc n Q D ≤ 119) :
    ‖(jetCorrection Q D
        (∑ j ∈ Finset.range 16,
          columnCsc (j : ℤ) n *
            (waveLambda (minorantH) (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta (minorantH) (minorantH : ℝ)
                (minorantAtom (j : ℤ)) * s)))
        (∑ j ∈ Finset.range 16,
          columnCsc (j : ℤ) n *
            (waveLambda (minorantH) (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta (minorantH) (minorantH : ℝ)
                (minorantAtom (j : ℤ)) * s) *
              (Complex.I * Real.pi * waveZeta (minorantH) (minorantH : ℝ)
                (minorantAtom (j : ℤ)))))).1‖ +
      ‖(jetCorrection Q D
        (∑ j ∈ Finset.range 16,
          columnCsc (j : ℤ) n *
            (waveLambda (minorantH) (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta (minorantH) (minorantH : ℝ)
                (minorantAtom (j : ℤ)) * s)))
        (∑ j ∈ Finset.range 16,
          columnCsc (j : ℤ) n *
            (waveLambda (minorantH) (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta (minorantH) (minorantH : ℝ)
                (minorantAtom (j : ℤ)) * s) *
              (Complex.I * Real.pi * waveZeta (minorantH) (minorantH : ℝ)
                (minorantAtom (j : ℤ)))))).2‖ < schurDelta := by
  have hjet := column_wave_jet_le_endpoint (n := n) (k := minorantH) (s := s)
    (hk := by unfold minorantH; norm_num) (hs := le_trans (by norm_num) hs)
    (Or.inl rfl) Q D hQ
  rw [column_pref_pull] at hjet
  have hexp : 0 ≤ Real.exp (-waveE (minorantH) (minorantH : ℝ) (5 / 6) * s) :=
    (Real.exp_pos _).le
  have h119 := mul_le_mul_of_nonneg_right hpref hexp
  exact lt_of_le_of_lt (hjet.trans h119) (coupling_D_node_lt hs)

/-- The same comparison for the cotangent column. -/
theorem column_cot_wave_jet_far_lt {n s : ℝ} (hs : 36 ≤ s) (Q D : ℂ) (hQ : Q ≠ 0)
    (hpref : columnPref columnCot n Q D ≤ 119) :
    ‖(jetCorrection Q D
        (∑ j ∈ Finset.range 16,
          columnCot (j : ℤ) n *
            (waveLambda (minorantH) (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta (minorantH) (minorantH : ℝ)
                (minorantAtom (j : ℤ)) * s)))
        (∑ j ∈ Finset.range 16,
          columnCot (j : ℤ) n *
            (waveLambda (minorantH) (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta (minorantH) (minorantH : ℝ)
                (minorantAtom (j : ℤ)) * s) *
              (Complex.I * Real.pi * waveZeta (minorantH) (minorantH : ℝ)
                (minorantAtom (j : ℤ)))))).1‖ +
      ‖(jetCorrection Q D
        (∑ j ∈ Finset.range 16,
          columnCot (j : ℤ) n *
            (waveLambda (minorantH) (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta (minorantH) (minorantH : ℝ)
                (minorantAtom (j : ℤ)) * s)))
        (∑ j ∈ Finset.range 16,
          columnCot (j : ℤ) n *
            (waveLambda (minorantH) (minorantAtom (j : ℤ)) *
              cexp (Complex.I * Real.pi * waveZeta (minorantH) (minorantH : ℝ)
                (minorantAtom (j : ℤ)) * s) *
              (Complex.I * Real.pi * waveZeta (minorantH) (minorantH : ℝ)
                (minorantAtom (j : ℤ)))))).2‖ < schurDelta := by
  have hjet := column_cot_wave_jet_le_endpoint (n := n) (k := minorantH) (s := s)
    (hk := by unfold minorantH; norm_num) (hs := le_trans (by norm_num) hs)
    (Or.inl rfl) Q D hQ
  rw [column_pref_pull] at hjet
  have hexp : 0 ≤ Real.exp (-waveE (minorantH) (minorantH : ℝ) (5 / 6) * s) :=
    (Real.exp_pos _).le
  have h119 := mul_le_mul_of_nonneg_right hpref hexp
  exact lt_of_le_of_lt (hjet.trans h119) (coupling_D_node_lt hs)

end Hyperu.Minorant
