module

public import Hyperu.Minorant.Ansatz
public import Hyperu.Minorant.Columns
public import Hyperu.Minorant.Reduction
public import Hyperu.Minorant.SchwartzPair
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

@[expose] public section

/-! # The finite and infinite parts of the radial input

Interchange the finite frequency sum and the absolutely convergent sum of
translated tail columns. Their dependence on the node is only through a phase,
so both tail densities use the same continuous amplitude. The Fourier transform
of each restricted density has bounded derivatives of every order. -/

open Complex MeasureTheory Set VectorFourier
open scoped FourierTransform ContDiff RealInnerProductSpace

namespace Hyperu.Minorant

structure NodeList where
  c : minorantNodes → ℝ
  d : minorantNodes → ℝ
  a : minorantTail → ℝ
  b : minorantTail → ℝ
  sum_a : Summable (fun n => |a n|)
  sum_b : Summable (fun n => |b n|)

noncomputable def tailAmplitude (a : minorantTail → ℝ) (u : ℝ) : ℂ :=
  ∑' n : minorantTail, (a n : ℂ) * cexp (I * (Real.pi * u * (n.val : ℝ) : ℝ))

lemma tailAmplitude_continuous (a : minorantTail → ℝ) (ha : Summable (fun n => |a n|)) :
    Continuous (tailAmplitude a) := by
  apply continuous_tsum (fun n => ?_) ha
  · intro n u
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · fun_prop

/-- The two folded spectral densities on one frequency slot, summed with the tail
coefficients. The cosine density has the extra linear factor `t_ℓ - t`. -/
noncomputable def slotDensity (p : NodeList) (j : ℤ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc j 15, minorantPCoeff k *
    ((-2 * (Real.pi : ℂ) ^ 2) * (minorantAtom k - t : ℝ) *
      tailAmplitude p.a (minorantAtom k - t) +
      2 * I * Real.pi * tailAmplitude p.b (minorantAtom k - t))

lemma slotDensity_continuous (p : NodeList) (j : ℤ) : Continuous (slotDensity p j) := by
  have ha := tailAmplitude_continuous p.a p.sum_a
  have hb := tailAmplitude_continuous p.b p.sum_b
  unfold slotDensity
  fun_prop

/-- In the frequency variable this is the absolutely convergent superposition
of the two density columns already bounded in `Columns`. -/
theorem slotDensity_hasSum (p : NodeList) (j : ℤ) (t : ℝ) :
    HasSum (fun n : minorantTail => (p.a n : ℂ) * tailDensityC j n.val t +
      (p.b n : ℂ) * tailDensityD j n.val t) (slotDensity p j t) := by
  let e (k : ℤ) (n : minorantTail) := cexp (I * (Real.pi * (minorantAtom k - t) * (n.val : ℝ) : ℝ))
  have hs (c : minorantTail → ℝ) (hc : Summable (fun n => |c n|)) (k : ℤ) :
      HasSum (fun n => (c n : ℂ) * e k n) (tailAmplitude c (minorantAtom k - t)) := by
    apply Summable.hasSum
    apply hc.of_norm_bounded
    intro n
    simp only [e, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, le_rfl]
  let A (k : ℤ) : ℂ := -2 * (Real.pi : ℂ)^2 * (minorantAtom k - t : ℝ)
  let B : ℂ := 2 * I * Real.pi
  have h := hasSum_sum (s := Finset.Icc j 15) fun k _ =>
    ((((hs p.a p.sum_a k).mul_left (A k)).add ((hs p.b p.sum_b k).mul_left B)).mul_left (minorantPCoeff k))
  apply h.congr_fun
  intro n
  unfold tailDensityC tailDensityD
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [A, B, e, Complex.ofReal_mul, Complex.ofReal_sub]
  ring_nf

/-- Transform in one frequency slot, with the positive phase `exp(i π t s)`.
Mathlib's Fourier kernel uses `-2π`, hence the argument `-s/2`. -/
noncomputable def slotProfile (p : NodeList) (j : ℤ) (s : ℝ) : ℝ :=
  ((𝓕 ((Icc (minorantAtom (j - 1)) (minorantAtom j)).indicator (slotDensity p j)))
    (-s / 2)).re

lemma fourier_interval_temperate (f : ℝ → ℂ) (hf : Continuous f) (a b : ℝ) :
    (𝓕 ((Icc a b).indicator f)).HasTemperateGrowth := by
  let g := (Icc a b).indicator f
  have hmeas : AEStronglyMeasurable g volume :=
    hf.aestronglyMeasurable.indicator measurableSet_Icc
  have hm (n : ℕ) : Integrable (fun t => ‖t‖ ^ n * ‖g t‖) := by
    have h' : (fun t => ‖t‖ ^ n * ‖g t‖) =
        (Icc a b).indicator (fun t => ‖t‖ ^ n * ‖f t‖) := by
      funext t
      by_cases ht : t ∈ Icc a b <;> simp [g, ht]
    rw [h', integrable_indicator_iff measurableSet_Icc]
    exact ((continuous_norm.pow n).mul hf.norm).continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨Real.contDiff_fourier (N := ⊤) (fun n _ => hm n), fun n => ?_⟩
  refine ⟨0, ∫ t : ℝ, ‖fourierPowSMulRight (innerSL ℝ) g t n‖, fun s => ?_⟩
  rw [Real.iteratedFDeriv_fourier (N := ⊤) (fun n _ => hm n) hmeas (le_top : (n : ℕ∞) ≤ ⊤),
    pow_zero, mul_one]
  exact Real.norm_fourier_le_integral_norm _ _

lemma slotProfile_temperate (p : NodeList) (j : ℤ) :
    (slotProfile p j).HasTemperateGrowth := by
  have hf := fourier_interval_temperate _ (slotDensity_continuous p j)
    (minorantAtom (j - 1)) (minorantAtom j)
  have hlin : (fun s : ℝ => -s / 2).HasTemperateGrowth := by
    simp only [div_eq_mul_inv]
    fun_prop
  exact Complex.hasTemperateGrowth_re.comp (hf.comp hlin)

noncomputable def sineFactor (n : ℕ) (s : ℝ) : ℝ :=
  (2 * Real.sin (minorantKappa * (s - n))) ^ 2

lemma sineProduct_temperate (S : Finset ℕ) :
    (fun s => ∏ n ∈ S, sineFactor n s).HasTemperateGrowth := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert n S hn ih =>
    simp only [Finset.prod_insert hn]
    apply Function.HasTemperateGrowth.mul _ ih
    unfold sineFactor
    simp only [pow_two]
    fun_prop

/-- Cancel the vanishing sine factor before evaluating at a finite node. -/
noncomputable def finiteProfileColumn (n : ℕ) (c d s : ℝ) : ℝ :=
  (c * (4 * minorantKappa ^ 2) + d * (4 * minorantKappa) *
    Real.sin (minorantKappa * (s - n)) * Real.cos (minorantKappa * (s - n))) *
    ∏ k ∈ shellResidues.erase n, sineFactor k s

theorem finiteProfileColumn_off_pole {n : ℕ} (hn : n ∈ shellResidues) (c d s : ℝ)
    (hs : Real.sin (minorantKappa * (s-n)) ≠ 0) :
    finiteProfileColumn n c d s =
      c * minorantKappa ^ 2 * minorantP s / Real.sin (minorantKappa * (s-n)) ^ 2 +
      d * minorantKappa * minorantP s * Real.cos (minorantKappa * (s-n)) /
        Real.sin (minorantKappa * (s-n)) := by
  have hP : minorantP s = sineFactor n s * ∏ k ∈ shellResidues.erase n, sineFactor k s :=
    (Finset.mul_prod_erase shellResidues (fun k => sineFactor k s) hn).symm
  rw [hP, finiteProfileColumn, sineFactor]
  field_simp [hs]
  ring

lemma finiteProfileColumn_temperate (n : ℕ) (c d : ℝ) :
    (finiteProfileColumn n c d).HasTemperateGrowth := by
  unfold finiteProfileColumn
  apply Function.HasTemperateGrowth.mul _ (sineProduct_temperate _)
  fun_prop

noncomputable def finiteProfile (p : NodeList) (s : ℝ) : ℝ :=
  finiteProfileColumn 0 minorantC0 0 s +
    ∑ n : minorantNodes, finiteProfileColumn n (p.c n) (p.d n) s

noncomputable def tailProfile (p : NodeList) (C s : ℝ) : ℝ :=
  C * minorantP s + ∑ j ∈ Finset.Icc (1 : ℤ) 15, slotProfile p j s

lemma finiteProfile_temperate (p : NodeList) : (finiteProfile p).HasTemperateGrowth :=
  (finiteProfileColumn_temperate _ _ _).add (.sum (fun i _ => finiteProfileColumn_temperate i _ _))

lemma tailProfile_temperate (p : NodeList) (C : ℝ) : (tailProfile p C).HasTemperateGrowth := by
  apply Function.HasTemperateGrowth.add _ (Function.HasTemperateGrowth.sum
    (fun i (_ : i ∈ Finset.Icc (1 : ℤ) 15) => slotProfile_temperate p i))
  exact (Function.HasTemperateGrowth.const C).mul (sineProduct_temperate shellResidues)

/-- Gaussian damping after pulling back an undamped temperate profile. -/
noncomputable def profileWave (k : ℝ) (hk : 0 < k) (p : ℝ → ℝ) :
    SchwartzMap Plane ℂ :=
  (SchwartzMap.smulLeftCLM ℝ (p ∘ minorantS)
    (realGaussSchwartz (Real.pi * (k * triB)) (by positivity [triB_pos, Real.pi_pos])
    )).postcompCLM Complex.ofRealCLM

lemma profileWave_apply {k : ℝ} (hk : 0 < k) {p : ℝ → ℝ}
    (hp : p.HasTemperateGrowth) (x : Plane) :
    profileWave k hk p x = ((p (minorantS x) * Real.exp (-(Real.pi * k) * minorantS x) : ℝ) : ℂ) := by
  have hS : minorantS.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const triB).mul (Function.hasTemperateGrowth_norm_sq (H := Plane))
  rw [profileWave, SchwartzMap.postcompCLM_apply, SchwartzMap.smulLeftCLM_apply_apply (hp.comp hS)]
  change ((p (minorantS x) * Real.exp (-(Real.pi * (k * triB)) * ‖x‖ ^ 2) : ℝ) : ℂ) = _
  congr 3
  unfold minorantS
  ring

/-- Both parts of (Ui), with the fixed coefficients at zero and the prescribed `C`. -/
noncomputable def nodeInput (p : NodeList) (C : ℝ) : SchwartzMap Plane ℂ :=
  profileWave minorantHH (by norm_num [minorantHH]) (finiteProfile p) +
    profileWave minorantH (by norm_num [minorantH]) (tailProfile p C)

lemma nodeInput_apply (p : NodeList) (C : ℝ) (x : Plane) :
    nodeInput p C x = ((finiteProfile p (minorantS x) *
      Real.exp (-(Real.pi * minorantHH) * minorantS x) + tailProfile p C (minorantS x) *
      Real.exp (-(Real.pi * minorantH) * minorantS x) : ℝ) : ℂ) := by
  simp only [nodeInput, add_apply, profileWave_apply _ (finiteProfile_temperate p),
    profileWave_apply _ (tailProfile_temperate p C), Complex.ofReal_add]

theorem nodeInput_real (p : NodeList) (C : ℝ) (x : Plane) : (nodeInput p C x).im = 0 := by
  rw [nodeInput_apply, Complex.ofReal_im]

theorem nodeInput_radial (p : NodeList) (C : ℝ) (x y : Plane) (h : ‖x‖ = ‖y‖) :
    nodeInput p C x = nodeInput p C y := by
  simp only [nodeInput_apply, minorantS, h]

open scoped ComplexConjugate in
/-- The transform of a real, even Schwartz function is real: conjugation negates
the frequency, and the transform is even. -/
lemma fourier_real_even (f : SchwartzMap Plane ℂ) (hr : ∀ x, (f x).im = 0)
    (he : ∀ x, f (-x) = f x) (w : Plane) : (𝓕 f w).im = 0 := by
  have hfr (x : Plane) : conj (f x) = f x := by
    apply Complex.ext <;> simp [hr]
  have heq : conj (𝓕 f w) = 𝓕 f (-w) := by
    simp only [SchwartzMap.fourier_coe, Real.fourier_eq', smul_eq_mul, ← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    rw [map_mul, hfr, ← Complex.exp_conj]
    congr 2
    simp [inner_neg_right]
    exact Or.inl (map_natCast (starRingEnd ℂ) 2)
  rw [fourier_even f he] at heq
  have h := congrArg Complex.im heq
  simp only [Complex.conj_im] at h
  linarith

noncomputable def foldedInput (p q : NodeList) (C D : ℝ) : SchwartzMap Plane ℂ :=
  nodeInput p C + 𝓕 (nodeInput q D)

lemma foldedInput_radial (p q : NodeList) (C D : ℝ) (x y : Plane) (h : ‖x‖ = ‖y‖) :
    foldedInput p q C D x = foldedInput p q C D y := by
  simp only [foldedInput, add_apply, SchwartzMap.fourier_coe,
    nodeInput_radial p C x y h, fourier_radial (nodeInput_radial q D) h]

lemma foldedInput_real (p q : NodeList) (C D : ℝ) (x : Plane) :
    (foldedInput p q C D x).im = 0 := by
  simp only [foldedInput, add_apply, Complex.add_im, nodeInput_real, zero_add]
  exact fourier_real_even _ (nodeInput_real q D)
    (fun y => nodeInput_radial q D _ _ (norm_neg y)) x

theorem foldedInput_fourier (p q : NodeList) (C D : ℝ) :
    𝓕 (foldedInput p q C D) = foldedInput q p D C :=
  (minorant_fourier_pair _ _ (fun x => nodeInput_radial p C _ _ (norm_neg x))
    (fun x => nodeInput_radial q D _ _ (norm_neg x))).1

end Hyperu.Minorant
