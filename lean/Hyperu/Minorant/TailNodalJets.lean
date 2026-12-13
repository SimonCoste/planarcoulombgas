module

public import Hyperu.Minorant.SpectralRep
public import Hyperu.Minorant.CertQDSoundness
public import Hyperu.Minorant.FiniteJets
public import Hyperu.Minorant.WeightedNodalJets
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-!
# Nodal jets of the tail profile, periodic copies of the finite profile, and Fourier derivatives.

Proves:
1. Third derivative of `P` at a residue node and `fourierDN = minorantDN` (`dAt_holds_minorantDN`).
2. Exact nodal values and slopes of `tailProfile p C` at every `m ∈ shellN`.
3. Exact nodal values and slopes of `weightedFiniteProfile p` at every `m ∈ minorantTail`.
4. Exact first and second `s`-derivatives of the spectral formula for `𝓕 (nodeInput p C)`.
-/

open Complex MeasureTheory Set Filter
open scoped FourierTransform BigOperators intervalIntegral Topology ContDiff

namespace Hyperu.Minorant

/-! ### 1. Third derivative of `minorantP` and `fourierDN = minorantDN` -/

lemma deriv_third_minorantP_node {n : ℕ} (hn : n ∈ shellResidues) :
    deriv (deriv (deriv minorantP)) (n : ℝ) = 6 * minorantQN n * minorantDN n := by
  let g : ℝ → ℝ := fun s => (Real.sin (minorantKappa * (s - n)) / minorantKappa) ^ 2
  let h : ℝ → ℝ := finiteProfileColumn n 1 0
  have hP : minorantP = fun s => g s * h s := by
    funext s
    unfold g h finiteProfileColumn minorantP sineFactor
    rw [← Finset.mul_prod_erase shellResidues
      (fun a => (2 * Real.sin (minorantKappa * (s - a))) ^ 2) hn]
    have hk : minorantKappa ≠ 0 := minorantKappa_ne_zero
    field_simp [hk]
    ring
  have hg_cd : ContDiff ℝ ∞ g := by
    unfold g; fun_prop
  have hh_cd : ContDiff ℝ ∞ h := (finiteProfileColumn_temperate n 1 0).1
  -- Compute derivatives of g explicitly
  have hg0 : g n = 0 := by simp [g]
  have hg1_eq : deriv g = fun s =>
      (2 / minorantKappa) * Real.sin (minorantKappa * (s - n)) *
        Real.cos (minorantKappa * (s - n)) := by
    funext s
    have h1 : HasDerivAt (fun t : ℝ => minorantKappa * (t - n)) minorantKappa s := by
      simpa using ((hasDerivAt_id s).sub_const (n : ℝ)).const_mul minorantKappa
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (minorantKappa * (t - n)) / minorantKappa)
        (Real.cos (minorantKappa * (s - n))) s := by
      convert (h1.sin.div_const minorantKappa) using 1
      field_simp [minorantKappa_ne_zero]
    have h3 : HasDerivAt g (2 * (Real.sin (minorantKappa * (s - n)) / minorantKappa) *
        Real.cos (minorantKappa * (s - n))) s := by
      simpa [g] using h2.fun_pow 2
    rw [h3.deriv]
    ring
  have hg1 : deriv g n = 0 := by simp [hg1_eq]
  have hg2_eq : deriv (deriv g) = fun s =>
      2 * (Real.cos (minorantKappa * (s - n)) ^ 2 - Real.sin (minorantKappa * (s - n)) ^ 2) := by
    rw [hg1_eq]
    funext s
    have h1 : HasDerivAt (fun t : ℝ => minorantKappa * (t - n)) minorantKappa s := by
      simpa using ((hasDerivAt_id s).sub_const (n : ℝ)).const_mul minorantKappa
    have h2 := ((h1.sin.const_mul (2 / minorantKappa)).fun_mul h1.cos)
    rw [h2.deriv]
    field_simp [minorantKappa_ne_zero]
    ring
  have hg2 : deriv (deriv g) n = 2 := by simp [hg2_eq]
  have hg3 : deriv (deriv (deriv g)) n = 0 := by
    rw [hg2_eq]
    have h1 : HasDerivAt (fun t : ℝ => minorantKappa * (t - n)) minorantKappa n := by
      simpa using ((hasDerivAt_id (n : ℝ)).sub_const (n : ℝ)).const_mul minorantKappa
    have h2 := ((h1.cos.fun_pow 2).fun_sub (h1.sin.fun_pow 2)).const_mul 2
    rw [h2.deriv]
    simp
  -- Compute derivatives of g * h via product rule
  have h1_eq : deriv minorantP = fun s => deriv g s * h s + g s * deriv h s := by
    rw [hP]
    funext s
    exact ((hg_cd.differentiable (by decide) s).hasDerivAt.fun_mul
      (hh_cd.differentiable (by decide) s).hasDerivAt).deriv
  have h2_eq : deriv (deriv minorantP) = fun s =>
      deriv (deriv g) s * h s + 2 * deriv g s * deriv h s + g s * deriv (deriv h) s := by
    rw [h1_eq]
    funext s
    have hd1 : DifferentiableAt ℝ (deriv g) s := by
      rw [hg1_eq]; fun_prop
    have hd2 : DifferentiableAt ℝ (deriv h) s :=
      (contDiff_infty_iff_deriv.mp hh_cd).2.differentiable (by decide) s
    have hA := hd1.hasDerivAt.fun_mul (hh_cd.differentiable (by decide) s).hasDerivAt
    have hB := (hg_cd.differentiable (by decide) s).hasDerivAt.fun_mul hd2.hasDerivAt
    rw [(hA.fun_add hB).deriv]
    ring
  have h3_at : deriv (deriv (deriv minorantP)) n =
      deriv (deriv (deriv g)) n * h n + 3 * deriv (deriv g) n * deriv h n +
        3 * deriv g n * deriv (deriv h) n + g n * deriv (deriv (deriv h)) n := by
    rw [h2_eq]
    have hg0d : DifferentiableAt ℝ g n := hg_cd.differentiable (by decide) n
    have hg1d : DifferentiableAt ℝ (deriv g) n := by rw [hg1_eq]; fun_prop
    have hg2d : DifferentiableAt ℝ (deriv (deriv g)) n := by rw [hg2_eq]; fun_prop
    have hh0d : DifferentiableAt ℝ h n := hh_cd.differentiable (by decide) n
    have hh1d : DifferentiableAt ℝ (deriv h) n :=
      (contDiff_infty_iff_deriv.mp hh_cd).2.differentiable (by decide) n
    have hh2d : DifferentiableAt ℝ (deriv (deriv h)) n :=
      (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hh_cd).2).2.differentiable
        (by decide) n
    have hA := hg2d.hasDerivAt.fun_mul hh0d.hasDerivAt
    have hB := (hg1d.hasDerivAt.const_mul 2).fun_mul hh1d.hasDerivAt
    have hC := hg0d.hasDerivAt.fun_mul hh2d.hasDerivAt
    rw [((hA.fun_add hB).fun_add hC).deriv]
    ring
  rw [h3_at, hg0, hg1, hg2, hg3]
  have hh_val : h n = minorantQN n := by
    simpa [h] using finiteProfileColumn_value hn 1 0
  have hh_der : deriv h n = minorantQN n * minorantDN n := by
    simpa [h] using (finiteProfileColumn_jet hn 1 0).deriv
  rw [hh_der]
  ring

private lemma sum_odd_frequency (term : ℤ → ℝ)
    (hsym : ∀ j, term (-j) = term j) (hzero : term 0 = 0) :
    ∑ j ∈ Finset.Icc (-15 : ℤ) 15, term j =
      2 * ∑ j ∈ Finset.Icc (1 : ℕ) 15, term (j : ℤ) := by
  let S := Finset.Icc (1 : ℕ) 15
  let P := S.image (fun j : ℕ => (j : ℤ))
  let N := S.image (fun j : ℕ => -(j : ℤ))
  have hsplit : Finset.Icc (-15 : ℤ) 15 = insert 0 (P ∪ N) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image, P, N, S]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_trichotomy j 0 with h | rfl | h
      · exact Or.inr (Or.inr ⟨(-j).toNat, ⟨by omega, by omega⟩, by omega⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨j.toNat, ⟨by omega, by omega⟩, by omega⟩)
    · rintro (rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_Icc, P, N, S]
    rintro j ⟨a, ha, rfl⟩ ⟨b, hb, h⟩; omega
  have hmem : (0 : ℤ) ∉ P ∪ N := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, P, N, S]
    rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩) <;> omega
  rw [hsplit, Finset.sum_insert hmem, hzero, zero_add, Finset.sum_union hdisj]
  unfold P N
  rw [Finset.sum_image (fun a _ b _ hab => by omega),
    Finset.sum_image (fun a _ b _ hab => by omega)]
  simp_rw [hsym, two_mul]
  rfl

theorem fourierDN_eq_minorantDN {n : ℕ} (hn : n ∈ shellResidues) :
    fourierDN n = minorantDN n := by
  have h3 := deriv_third_minorantP_eq_fourier (n : ℝ)
  rw [deriv_third_minorantP_node hn] at h3
  let term : ℤ → ℝ := fun j =>
    (minorantPCoeff j * freqChar j (n : ℝ)).im * (Real.pi * (j : ℝ) / 18) ^ 3
  have hsym (j : ℤ) : term (-j) = term j := by
    unfold term
    rw [minorantPCoeff_conj, freqChar_neg, mul_comm (star (minorantPCoeff j)), ← star_mul]
    simp only [Complex.star_def, Complex.conj_im, Int.cast_neg]
    ring
  have hzero : term 0 = 0 := by simp [term]
  have hfold : (∑ j ∈ Finset.Icc (-15 : ℤ) 15,
      minorantPCoeff j * freqChar j (n : ℝ) *
        (I * (Real.pi : ℂ) * (j : ℂ) / 18) ^ 3).re =
      ∑ j ∈ Finset.Icc (-15 : ℤ) 15, term j := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hω : (I * (Real.pi : ℂ) * (j : ℂ) / 18) ^ 3 =
        -I * (((Real.pi * (j : ℝ) / 18) ^ 3 : ℝ) : ℂ) := by
      have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, I_sq]; ring
      push_cast
      linear_combination ((Real.pi : ℂ) * (j : ℂ) / 18) ^ 3 * hI3
    rw [hω]
    unfold term
    have hre : ∀ (z : ℂ) (r : ℝ), (z * (-I * (r : ℂ))).re = z.im * r := fun z r => by
      simp [Complex.mul_re, Complex.mul_im]
    exact hre _ _
  have hcert : fourierDNum n = ∑ j ∈ Finset.Icc (1 : ℕ) 15, term (j : ℤ) := by
    unfold fourierDNum
    have hrange : Finset.range 16 = insert (0 : ℕ) (Finset.Icc 1 15) := by decide
    rw [hrange, Finset.sum_insert (by decide)]
    rw [show (minorantPCoeff (↑(0 : ℕ) : ℤ) *
        exp (I * (Real.pi * ((2 * 0 * n : ℕ) : ℝ) / 36))).im *
        (Real.pi * ((0 : ℕ) : ℝ) / 18) ^ 3 = 0 by simp, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold term freqChar
    push_cast
    have hphase : I * (↑Real.pi * (2 * (j : ℂ) * n) / 36) =
        I * ↑Real.pi * (j : ℂ) / 18 * n := by ring
    rw [hphase]
  rw [hfold, sum_odd_frequency term hsym hzero, ← hcert] at h3
  have hQeq : fourierQN n = minorantQN n := fourierQN_eq_minorantQN hn
  have hnI : n ∈ nodesI := by
    have : ∀ k ∈ shellResidues, k ∈ nodesI := by decide
    exact this n hn
  have hQne : fourierQN n ≠ 0 := (fourierQN_pos n hnI).ne'
  unfold fourierDN
  rw [div_eq_iff (mul_ne_zero (by norm_num) hQne), hQeq]
  linarith

theorem dAt_holds_minorantDN {n : ℕ} (hn : n ∈ shellResidues) :
    (dAt piTight coeffList n).holds (minorantDN n) := by
  have hnI : n ∈ nodesI := (by decide : ∀ k ∈ shellResidues, k ∈ nodesI) n hn
  rw [← fourierDN_eq_minorantDN hn]
  exact dAt_holds_fourier n hnI

/-! ### 2. Single-node tail columns `tailColC` and `tailColD` -/

noncomputable def tailColC (n : ℕ) (s : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc (1 : ℤ) 15,
    ∫ t in minorantAtom (j - 1)..minorantAtom j,
      tailDensityC j n t * cexp (I * Real.pi * t * s)).re

noncomputable def tailColD (n : ℕ) (s : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc (1 : ℤ) 15,
    ∫ t in minorantAtom (j - 1)..minorantAtom j,
      tailDensityD j n t * cexp (I * Real.pi * t * s)).re

private lemma minorantP_mod36 (n : ℕ) (u : ℝ) :
    minorantP ((n : ℝ) + u) = minorantP (((n % 36 : ℕ) : ℝ) + u) := by
  have hdiv : (n : ℝ) = ((n % 36 : ℕ) : ℝ) + 36 * ((n / 36 : ℕ) : ℝ) := by
    have := Nat.mod_add_div n 36
    have h' : ((n % 36 + 36 * (n / 36) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'.symm
  have hrew : (n : ℝ) + u = (((n % 36 : ℕ) : ℝ) + u) + 36 * ((n / 36 : ℕ) : ℝ) := by
    rw [hdiv]; ring
  rw [hrew]
  exact minorantP_period_nat (n / 36) (((n % 36 : ℕ) : ℝ) + u)

private lemma columnCoeff_mod36 (n : ℕ) (ℓ : ℤ) :
    columnCoeff (n : ℝ) ℓ = columnCoeff ((n % 36 : ℕ) : ℝ) ℓ := by
  unfold columnCoeff
  congr 1
  have hdiv : (n : ℝ) = ((n % 36 : ℕ) : ℝ) + 36 * ((n / 36 : ℕ) : ℝ) := by
    have := Nat.mod_add_div n 36
    have h' : ((n % 36 + 36 * (n / 36) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'.symm
  rw [hdiv]
  have harg : I * (Real.pi : ℂ) * (ℓ : ℝ) / 18 * ((((n % 36 : ℕ) : ℝ) + 36 * ((n / 36 : ℕ) : ℝ) : ℝ) : ℂ) =
      I * (Real.pi : ℂ) * (ℓ : ℝ) / 18 * ((n % 36 : ℕ) : ℝ) +
        ((ℓ * ((n / 36 : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [Int.cast_mul, Int.cast_natCast]
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma isMinorantZero_of_mod36 {n : ℕ} (hn : n % 36 ∈ shellResidues) :
    isMinorantZero (n : ℝ) := by
  refine ⟨n % 36, hn, (n / 36 : ℕ), ?_⟩
  have hdiv : n % 36 + 36 * (n / 36) = n := Nat.mod_add_div n 36
  have h' : ((n % 36 + 36 * (n / 36) : ℕ) : ℝ) = (n : ℝ) := congrArg Nat.cast hdiv
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h'
  rw [Int.cast_natCast]
  linarith

private lemma minorantP_shift_derivs (k : ℕ) (s : ℝ) :
    deriv minorantP (s + 36 * (k : ℝ)) = deriv minorantP s ∧
      deriv (deriv minorantP) (s + 36 * (k : ℝ)) = deriv (deriv minorantP) s ∧
      deriv (deriv (deriv minorantP)) (s + 36 * (k : ℝ)) =
        deriv (deriv (deriv minorantP)) s := by
  have hper : ∀ x, minorantP (x + 36 * (k : ℝ)) = minorantP x := fun x =>
    minorantP_period_nat k x
  have hper1 : ∀ x, deriv minorantP (x + 36 * (k : ℝ)) = deriv minorantP x := fun x => by
    have h := ((minorantP_smooth.differentiable (by decide) _).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const (36 * (k : ℝ)))).deriv
    have hfun : (minorantP ∘ fun t : ℝ => id t + 36 * (k : ℝ)) = minorantP := by
      funext t; exact hper t
    rw [hfun] at h
    simpa using h.symm
  have hd_sm1 : ContDiff ℝ ∞ (deriv minorantP) := (contDiff_infty_iff_deriv.mp minorantP_smooth).2
  have hper2 : ∀ x, deriv (deriv minorantP) (x + 36 * (k : ℝ)) = deriv (deriv minorantP) x := fun x => by
    have h := ((hd_sm1.differentiable (by decide) _).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const (36 * (k : ℝ)))).deriv
    have hfun : (deriv minorantP ∘ fun t : ℝ => id t + 36 * (k : ℝ)) = deriv minorantP := by
      funext t; exact hper1 t
    rw [hfun] at h
    simpa using h.symm
  have hd_sm2 : ContDiff ℝ ∞ (deriv (deriv minorantP)) := (contDiff_infty_iff_deriv.mp hd_sm1).2
  have hper3 : ∀ x, deriv (deriv (deriv minorantP)) (x + 36 * (k : ℝ)) =
      deriv (deriv (deriv minorantP)) x := fun x => by
    have h := ((hd_sm2.differentiable (by decide) _).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const (36 * (k : ℝ)))).deriv
    have hfun : (deriv (deriv minorantP) ∘ fun t : ℝ => id t + 36 * (k : ℝ)) =
        deriv (deriv minorantP) := by
      funext t; exact hper2 t
    rw [hfun] at h
    simpa using h.symm
  exact ⟨hper1 s, hper2 s, hper3 s⟩

private lemma intervalIntegral_split_atoms (f : ℝ → ℂ) (hf : Continuous f) (ℓ : ℕ) :
    ∫ t in (0 : ℝ)..minorantAtom (ℓ : ℤ), f t =
      ∑ j ∈ Finset.Icc (1 : ℤ) (ℓ : ℤ),
        ∫ t in minorantAtom (j - 1)..minorantAtom j, f t := by
  induction ℓ with
  | zero =>
    simp [minorantAtom]
  | succ k ih =>
    have hsplit : Finset.Icc (1 : ℤ) ((k + 1 : ℕ) : ℤ) =
        insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (k : ℤ)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (1 : ℤ) (k : ℤ) := by
      simp [Finset.mem_Icc]
    rw [hsplit, Finset.sum_insert hnot, ← ih, add_comm]
    have hprev : minorantAtom ((1 + (k : ℤ)) - 1) = minorantAtom (k : ℤ) := by
      congr 1; omega
    push_cast
    rw [hprev]
    rw [add_comm (∫ t in minorantAtom (k : ℤ)..minorantAtom (1 + (k : ℤ)), f t)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (hf.intervalIntegrable (μ := MeasureTheory.volume) _ _)).symm

theorem tailColC_eq_div {n : ℕ} (hn : n % 36 ∈ shellResidues) {s : ℝ} (hs : s ≠ n) :
    tailColC n s = minorantP s / (s - n) ^ 2 := by
  let u := s - n
  have hu : u ≠ 0 := sub_ne_zero.mpr hs
  have hP := minorantP_tail_integral hn hu
  rw [← minorantP_mod36 n u, show (n : ℝ) + u = s by ring] at hP
  have hP' : (minorantP s : ℂ) / u ^ 2 =
      -Real.pi ^ 2 * ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ *
        ∫ t in (0 : ℝ)..minorantAtom ℓ,
          (minorantAtom ℓ - t) * cexp (I * Real.pi * t * u) := by
    rw [hP]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => by rw [columnCoeff_mod36 n ℓ]
  -- Fold the real part of hP' from [-15, 15] to [1, 15]
  let term : ℤ → ℂ := fun ℓ =>
    columnCoeff (n : ℝ) ℓ *
      ∫ t in (0 : ℝ)..minorantAtom ℓ,
        (minorantAtom ℓ - t) * cexp (I * Real.pi * t * u)
  have hterm_neg (ℓ : ℤ) : term (-ℓ) = star (term ℓ) := by
    unfold term
    have hc : columnCoeff (n : ℝ) (-ℓ) = star (columnCoeff (n : ℝ) ℓ) := by
      unfold columnCoeff
      rw [minorantPCoeff_conj, Complex.star_def, map_mul, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat, Int.cast_neg]
      push_cast; ring
    rw [hc, Complex.star_def, map_mul]
    congr 1
    -- ∫_0^{-a} (-a - t) e^{i π t u} dt = conj (∫_0^a (a - t) e^{i π t u} dt)
    have hma : minorantAtom (-ℓ) = -minorantAtom ℓ := by unfold minorantAtom; push_cast; ring
    rw [hma]
    have hsub := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := minorantAtom ℓ)
      (fun t => (minorantAtom ℓ - t) * cexp (I * Real.pi * (-t) * u))
    simp only [neg_zero] at hsub
    -- Substitute t ↦ -t: ∫_0^{-a} (-a - t) e^{iπ t u} dt = ∫_0^a (a - t) e^{-iπ t u} dt
    have hsub' : ∫ t in (0 : ℝ)..(-minorantAtom ℓ),
        ((-minorantAtom ℓ : ℝ) - (t : ℂ)) * cexp (I * Real.pi * t * u) =
        ∫ t in (0 : ℝ)..minorantAtom ℓ,
          ((minorantAtom ℓ : ℝ) - (t : ℂ)) * cexp (-I * Real.pi * t * u) := by
      have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := minorantAtom ℓ)
        (fun t => ((-minorantAtom ℓ : ℝ) - (t : ℂ)) * cexp (I * Real.pi * t * u))
      simp only [neg_zero] at h1
      rw [intervalIntegral.integral_symm 0 (-minorantAtom ℓ)] at h1
      have h2 : -(∫ t in (0 : ℝ)..(-minorantAtom ℓ),
          ((-minorantAtom ℓ : ℝ) - (t : ℂ)) * cexp (I * Real.pi * t * u)) =
          ∫ t in (0 : ℝ)..minorantAtom ℓ,
            -(((minorantAtom ℓ : ℝ) - (t : ℂ)) * cexp (-I * Real.pi * t * u)) := by
        rw [← h1]
        refine intervalIntegral.integral_congr fun t _ => ?_
        push_cast
        have harg : I * (Real.pi : ℂ) * (-t) * u = -I * (Real.pi : ℂ) * t * u := by ring
        rw [harg]; ring
      rw [intervalIntegral.integral_neg] at h2
      exact neg_inj.mp h2
    rw [hsub']
    have hconj_int : (starRingEnd ℂ) (∫ t in (0 : ℝ)..minorantAtom ℓ,
        ((minorantAtom ℓ : ℝ) - (t : ℂ)) * cexp (I * Real.pi * t * u)) =
        ∫ t in (0 : ℝ)..minorantAtom ℓ,
          (starRingEnd ℂ) (((minorantAtom ℓ : ℝ) - (t : ℂ)) * cexp (I * Real.pi * t * u)) :=
      (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (f := fun t : ℝ => ((minorantAtom ℓ : ℝ) - (t : ℂ)) * cexp (I * Real.pi * t * u))
        ((by fun_prop : Continuous _).intervalIntegrable _ _)).symm
    rw [hconj_int]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hterm0 : (term 0).re = 0 := by simp [term, minorantAtom]
  have hre_fold : (∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, term ℓ).re =
      2 * ∑ ℓ ∈ Finset.Icc (1 : ℕ) 15, (term (ℓ : ℤ)).re := by
    rw [Complex.re_sum]
    exact sum_odd_frequency (fun ℓ => (term ℓ).re)
      (fun ℓ => by rw [hterm_neg ℓ]; simp [Complex.star_def]) hterm0
  have hdiv_re : minorantP s / u ^ 2 =
      (-2 * (Real.pi : ℂ) ^ 2 * ∑ ℓ ∈ Finset.Icc (1 : ℕ) 15, term (ℓ : ℤ)).re := by
    have h1 := congrArg Complex.re hP'
    rw [show ((minorantP s : ℂ) / (u : ℂ) ^ 2) = (((minorantP s / u ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
      Complex.ofReal_re] at h1
    have h2 : (-Real.pi ^ 2 * ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, term ℓ).re =
        -Real.pi ^ 2 * (∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, term ℓ).re := by
      have : (-(Real.pi : ℂ) ^ 2) = (((-Real.pi ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h3 : (-2 * (Real.pi : ℂ) ^ 2 * ∑ ℓ ∈ Finset.Icc (1 : ℕ) 15, term (ℓ : ℤ)).re =
        -2 * Real.pi ^ 2 * (∑ ℓ ∈ Finset.Icc (1 : ℕ) 15, term (ℓ : ℤ)).re := by
      have : (-2 * (Real.pi : ℂ) ^ 2) = (((-2 * Real.pi ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [h2, hre_fold] at h1
    rw [h3, Complex.re_sum]
    linarith
  rw [hdiv_re]
  unfold tailColC
  congr 1
  -- Swap sums: ∑_{ℓ=1}^{15} ∑_{j=1}^ℓ = ∑_{j=1}^{15} ∑_{ℓ=j}^{15}
  have hsplit_each (ℓ : ℕ) :
      term (ℓ : ℤ) = ∑ j ∈ Finset.Icc (1 : ℤ) (ℓ : ℤ),
        ∫ t in minorantAtom (j - 1)..minorantAtom j,
          columnCoeff (n : ℝ) (ℓ : ℤ) * ((minorantAtom (ℓ : ℤ) - t) * cexp (I * Real.pi * t * u)) := by
    unfold term
    rw [intervalIntegral_split_atoms _ (by fun_prop) ℓ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
  simp_rw [hsplit_each]
  rw [Finset.mul_sum]
  have hrew : ∑ ℓ ∈ Finset.Icc (1 : ℕ) 15, (-2 * (Real.pi : ℂ) ^ 2) *
      ∑ j ∈ Finset.Icc (1 : ℤ) (ℓ : ℤ),
        ∫ t in minorantAtom (j - 1)..minorantAtom j,
          columnCoeff (n : ℝ) (ℓ : ℤ) * ((minorantAtom (ℓ : ℤ) - t) * cexp (I * Real.pi * t * u)) =
      ∑ ℓ ∈ Finset.Icc (1 : ℤ) 15, ∑ j ∈ Finset.Icc (1 : ℤ) ℓ,
        ∫ t in minorantAtom (j - 1)..minorantAtom j,
          (-2 * (Real.pi : ℂ) ^ 2) * (minorantAtom ℓ - t) * minorantPCoeff ℓ *
            cexp (I * Real.pi * (minorantAtom ℓ - t) * n) * cexp (I * Real.pi * t * s) := by
    refine Finset.sum_nbij (fun ℓ : ℕ => (ℓ : ℤ)) ?_ ?_ ?_ ?_
    · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ ⊢; omega
    · intro a _ b _ h; exact Nat.cast_injective h
    · intro ℓ hℓ; simp only [Finset.mem_Icc, Set.mem_image, Finset.mem_coe] at hℓ ⊢
      exact ⟨ℓ.toNat, ⟨by omega, by omega⟩, by omega⟩
    · intro ℓ _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      unfold columnCoeff minorantAtom u
      have hexp : cexp (I * Real.pi * (ℓ : ℝ) / 18 * n) * cexp (I * Real.pi * t * (s - n)) =
          cexp (I * Real.pi * ((ℓ : ℝ) / 18 - t) * n) * cexp (I * Real.pi * t * s) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      push_cast
      linear_combination (-2 * (Real.pi : ℂ) ^ 2) * ((ℓ : ℂ) / 18 - t) * minorantPCoeff (ℓ : ℤ) * hexp
  rw [hrew]
  -- Swap triangular sums over Icc 1 15
  have hswap (F : ℤ → ℤ → ℂ) :
      ∑ ℓ ∈ Finset.Icc (1 : ℤ) 15, ∑ j ∈ Finset.Icc (1 : ℤ) ℓ, F j ℓ =
        ∑ j ∈ Finset.Icc (1 : ℤ) 15, ∑ ℓ ∈ Finset.Icc j 15, F j ℓ := by
    have hL : ∑ ℓ ∈ Finset.Icc (1 : ℤ) 15, ∑ j ∈ Finset.Icc (1 : ℤ) ℓ, F j ℓ =
        ∑ ℓ ∈ Finset.Icc (1 : ℤ) 15, ∑ j ∈ Finset.Icc (1 : ℤ) 15, if j ≤ ℓ then F j ℓ else 0 := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ ⊢; omega
    have hR : ∑ j ∈ Finset.Icc (1 : ℤ) 15, ∑ ℓ ∈ Finset.Icc j 15, F j ℓ =
        ∑ j ∈ Finset.Icc (1 : ℤ) 15, ∑ ℓ ∈ Finset.Icc (1 : ℤ) 15, if j ≤ ℓ then F j ℓ else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
    rw [hL, hR, Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← intervalIntegral.integral_finset_sum (fun ℓ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold tailDensityC
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  push_cast
  ring

theorem tailColD_eq_div {n : ℕ} (hn : n % 36 ∈ shellResidues) {s : ℝ} (hs : s ≠ n) :
    tailColD n s = minorantP s / (s - n) := by
  let u := s - n
  have hu : u ≠ 0 := sub_ne_zero.mpr hs
  have hP := minorantP_slope_integral hn hu
  rw [← minorantP_mod36 n u, show (n : ℝ) + u = s by ring] at hP
  have hP' : (minorantP s : ℂ) / u =
      I * Real.pi * ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, columnCoeff (n : ℝ) ℓ *
        ∫ t in (0 : ℝ)..minorantAtom ℓ, cexp (I * Real.pi * t * u) := by
    rw [hP]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => by rw [columnCoeff_mod36 n ℓ]
  let term : ℤ → ℂ := fun ℓ =>
    I * Real.pi * (columnCoeff (n : ℝ) ℓ *
      ∫ t in (0 : ℝ)..minorantAtom ℓ, cexp (I * Real.pi * t * u))
  have hterm_neg (ℓ : ℤ) : term (-ℓ) = star (term ℓ) := by
    unfold term
    have hc : columnCoeff (n : ℝ) (-ℓ) = star (columnCoeff (n : ℝ) ℓ) := by
      unfold columnCoeff
      rw [minorantPCoeff_conj, Complex.star_def, map_mul, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat, Int.cast_neg]
      push_cast; ring
    have hma : minorantAtom (-ℓ) = -minorantAtom ℓ := by unfold minorantAtom; push_cast; ring
    have hsub' : ∫ t in (0 : ℝ)..(-minorantAtom ℓ), cexp (I * Real.pi * t * u) =
        -(∫ t in (0 : ℝ)..minorantAtom ℓ, cexp (-I * Real.pi * t * u)) := by
      have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := minorantAtom ℓ)
        (fun t => cexp (I * Real.pi * t * u))
      simp only [neg_zero] at h1
      rw [intervalIntegral.integral_symm 0 (-minorantAtom ℓ)] at h1
      have h2 : -(∫ t in (0 : ℝ)..(-minorantAtom ℓ), cexp (I * Real.pi * t * u)) =
          ∫ t in (0 : ℝ)..minorantAtom ℓ, cexp (-I * Real.pi * t * u) := by
        rw [← h1]
        refine intervalIntegral.integral_congr fun t _ => ?_
        congr 1; push_cast; ring
      exact neg_eq_iff_eq_neg.mp h2
    have hconj_int : (starRingEnd ℂ) (∫ t in (0 : ℝ)..minorantAtom ℓ, cexp (I * Real.pi * t * u)) =
        ∫ t in (0 : ℝ)..minorantAtom ℓ, cexp (-I * Real.pi * t * u) := by
      have hcint : (starRingEnd ℂ) (∫ t in (0 : ℝ)..minorantAtom ℓ, cexp (I * Real.pi * t * u)) =
          ∫ t in (0 : ℝ)..minorantAtom ℓ, (starRingEnd ℂ) (cexp (I * Real.pi * t * u)) :=
        (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
          (f := fun t : ℝ => cexp (I * Real.pi * t * u))
          ((by fun_prop : Continuous _).intervalIntegrable _ _)).symm
      rw [hcint]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← Complex.exp_conj]
      congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    rw [hma, hsub', hc, Complex.star_def, map_mul, map_mul, map_mul,
      Complex.conj_I, Complex.conj_ofReal, hconj_int]
    ring
  have hterm0 : (term 0).re = 0 := by simp [term, minorantAtom]
  have hdiv_re : minorantP s / u =
      (2 * ∑ ℓ ∈ Finset.Icc (1 : ℕ) 15, term (ℓ : ℤ)).re := by
    have h1 := congrArg Complex.re hP'
    rw [show ((minorantP s : ℂ) / (u : ℂ)) = (((minorantP s / u : ℝ) : ℂ)) by push_cast; rfl,
      Complex.ofReal_re] at h1
    rw [Finset.mul_sum, Complex.re_sum] at h1
    have hfold := sum_odd_frequency (fun ℓ => (term ℓ).re)
      (fun ℓ => by rw [hterm_neg ℓ]; simp [Complex.star_def]) hterm0
    change minorantP s / u = ∑ ℓ ∈ Finset.Icc (-15 : ℤ) 15, (term ℓ).re at h1
    rw [h1, hfold]
    simp [Complex.mul_re, Complex.re_sum]
  rw [hdiv_re]
  unfold tailColD
  congr 1
  have hsplit_each (ℓ : ℕ) :
      term (ℓ : ℤ) = ∑ j ∈ Finset.Icc (1 : ℤ) (ℓ : ℤ),
        ∫ t in minorantAtom (j - 1)..minorantAtom j,
          I * Real.pi * columnCoeff (n : ℝ) (ℓ : ℤ) * cexp (I * Real.pi * t * u) := by
    unfold term
    rw [intervalIntegral_split_atoms _ (by fun_prop) ℓ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  simp_rw [hsplit_each]
  rw [Finset.mul_sum]
  have hrew : ∑ ℓ ∈ Finset.Icc (1 : ℕ) 15, (2 : ℂ) *
      ∑ j ∈ Finset.Icc (1 : ℤ) (ℓ : ℤ),
        ∫ t in minorantAtom (j - 1)..minorantAtom j,
          I * Real.pi * columnCoeff (n : ℝ) (ℓ : ℤ) * cexp (I * Real.pi * t * u) =
      ∑ ℓ ∈ Finset.Icc (1 : ℤ) 15, ∑ j ∈ Finset.Icc (1 : ℤ) ℓ,
        ∫ t in minorantAtom (j - 1)..minorantAtom j,
          2 * I * Real.pi * minorantPCoeff ℓ *
            cexp (I * Real.pi * (minorantAtom ℓ - t) * n) * cexp (I * Real.pi * t * s) := by
    refine Finset.sum_nbij (fun ℓ : ℕ => (ℓ : ℤ)) ?_ ?_ ?_ ?_
    · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ ⊢; omega
    · intro a _ b _ h; exact Nat.cast_injective h
    · intro ℓ hℓ; simp only [Finset.mem_Icc, Set.mem_image, Finset.mem_coe] at hℓ ⊢
      exact ⟨ℓ.toNat, ⟨by omega, by omega⟩, by omega⟩
    · intro ℓ _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      unfold columnCoeff minorantAtom u
      have hexp : cexp (I * Real.pi * (ℓ : ℝ) / 18 * n) * cexp (I * Real.pi * t * (s - n)) =
          cexp (I * Real.pi * ((ℓ : ℝ) / 18 - t) * n) * cexp (I * Real.pi * t * s) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      push_cast
      linear_combination (2 * I * Real.pi * minorantPCoeff (ℓ : ℤ)) * hexp
  rw [hrew]
  have hswap (F : ℤ → ℤ → ℂ) :
      ∑ ℓ ∈ Finset.Icc (1 : ℤ) 15, ∑ j ∈ Finset.Icc (1 : ℤ) ℓ, F j ℓ =
        ∑ j ∈ Finset.Icc (1 : ℤ) 15, ∑ ℓ ∈ Finset.Icc j 15, F j ℓ := by
    have hL : ∑ ℓ ∈ Finset.Icc (1 : ℤ) 15, ∑ j ∈ Finset.Icc (1 : ℤ) ℓ, F j ℓ =
        ∑ ℓ ∈ Finset.Icc (1 : ℤ) 15, ∑ j ∈ Finset.Icc (1 : ℤ) 15, if j ≤ ℓ then F j ℓ else 0 := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ ⊢; omega
    have hR : ∑ j ∈ Finset.Icc (1 : ℤ) 15, ∑ ℓ ∈ Finset.Icc j 15, F j ℓ =
        ∑ j ∈ Finset.Icc (1 : ℤ) 15, ∑ ℓ ∈ Finset.Icc (1 : ℤ) 15, if j ≤ ℓ then F j ℓ else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
    rw [hL, hR, Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← intervalIntegral.integral_finset_sum (fun ℓ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold tailDensityD
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  push_cast
  ring

/-! ### 3. Smoothness and parametric differentiation of compactly supported wave integrals -/

lemma intervalIntegral_wave_hasDerivAt (g : ℝ → ℂ) (hg : Continuous g)
    (w : ℝ → ℂ) (hw : Continuous w) (a b : ℝ) (hab : a ≤ b) (s : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ t in a..b, g t * cexp (w t * r))
      (∫ t in a..b, g t * w t * cexp (w t * s)) s := by
  let F : ℝ → ℝ → ℂ := fun r t => g t * cexp (w t * r)
  let F' : ℝ → ℝ → ℂ := fun r t => g t * w t * cexp (w t * r)
  have hF_meas (r : ℝ) : AEStronglyMeasurable (F r) (volume.restrict (uIoc a b)) :=
    (hg.mul (Complex.continuous_exp.comp (hw.mul continuous_const))).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F s) volume a b :=
    (hg.mul (Complex.continuous_exp.comp (hw.mul continuous_const))).intervalIntegrable a b
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (uIoc a b)) :=
    ((hg.mul hw).mul (Complex.continuous_exp.comp (hw.mul continuous_const))).aestronglyMeasurable
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hg.mul hw).continuousOn)
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM a ⟨le_rfl, hab⟩)
  have hW0 : 0 ≤ W := le_trans (norm_nonneg _) (hW a ⟨le_rfl, hab⟩)
  let B : ℝ := M * Real.exp (W * (|s| + 1))
  have hbound : ∀ᵐ t ∂volume, t ∈ uIoc a b → ∀ r ∈ Metric.ball s 1, ‖F' r t‖ ≤ B := by
    refine Filter.Eventually.of_forall fun t ht r hr => ?_
    have htI : t ∈ Icc a b := by
      rw [Set.uIoc_of_le hab] at ht; exact ⟨ht.1.le, ht.2⟩
    have hrabs : |r| ≤ |s| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have := abs_sub_abs_le_abs_sub r s
      linarith
    have hnorm : ‖F' r t‖ = ‖g t * w t‖ * Real.exp ((w t * r).re) := by
      unfold F'; rw [norm_mul, Complex.norm_exp]
    rw [hnorm]
    have hre : (w t * r).re ≤ W * (|s| + 1) := by
      calc
        (w t * r).re ≤ ‖w t * r‖ := Complex.re_le_norm _
        _ = ‖w t‖ * |r| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ W * (|s| + 1) := mul_le_mul (hW t htI) hrabs (abs_nonneg _) hW0
    exact mul_le_mul (hM t htI) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hM0
  have hB_int : IntervalIntegrable (fun _ : ℝ => B) volume a b :=
    continuous_const.intervalIntegrable a b
  have hderiv : ∀ᵐ t ∂volume, t ∈ uIoc a b → ∀ r ∈ Metric.ball s 1,
      HasDerivAt (fun x => F x t) (F' r t) r := by
    refine Filter.Eventually.of_forall fun t _ r _ => ?_
    have h1 : HasDerivAt (fun x : ℝ => w t * (x : ℂ)) (w t) r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (w t)
    convert (h1.cexp.const_mul (g t)) using 1
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s one_pos)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound hB_int hderiv).2

lemma intervalIntegral_wave_hasDerivAt_re (g : ℝ → ℂ) (hg : Continuous g)
    (w : ℝ → ℂ) (hw : Continuous w) (a b : ℝ) (hab : a ≤ b) (s : ℝ) :
    HasDerivAt (fun r : ℝ => (∫ t in a..b, g t * cexp (w t * r)).re)
      (∫ t in a..b, g t * w t * cexp (w t * s)).re s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
    (intervalIntegral_wave_hasDerivAt g hg w hw a b hab s)

private lemma tailColC_hasDerivAt (n : ℕ) (s : ℝ) :
    HasDerivAt (tailColC n)
      (∑ j ∈ Finset.Icc (1 : ℤ) 15,
        ∫ t in minorantAtom (j - 1)..minorantAtom j,
          tailDensityC j n t * (I * Real.pi * t) * cexp (I * Real.pi * t * s)).re s := by
  have hfun : tailColC n = fun (r : ℝ) =>
      ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        (∫ t in minorantAtom (j - 1)..minorantAtom j,
          tailDensityC j n t * cexp (I * Real.pi * t * r)).re := by
    funext r; unfold tailColC; rw [Complex.re_sum]
  rw [hfun, Complex.re_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
  exact intervalIntegral_wave_hasDerivAt_re (tailDensityC j n)
    (by unfold tailDensityC; fun_prop) (fun t => I * Real.pi * t) (by fun_prop) _ _ hab s

private lemma tailColD_hasDerivAt (n : ℕ) (s : ℝ) :
    HasDerivAt (tailColD n)
      (∑ j ∈ Finset.Icc (1 : ℤ) 15,
        ∫ t in minorantAtom (j - 1)..minorantAtom j,
          tailDensityD j n t * (I * Real.pi * t) * cexp (I * Real.pi * t * s)).re s := by
  have hfun : tailColD n = fun (r : ℝ) =>
      ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        (∫ t in minorantAtom (j - 1)..minorantAtom j,
          tailDensityD j n t * cexp (I * Real.pi * t * r)).re := by
    funext r; unfold tailColD; rw [Complex.re_sum]
  rw [hfun, Complex.re_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
  exact intervalIntegral_wave_hasDerivAt_re (tailDensityD j n)
    (by unfold tailDensityD; fun_prop) (fun t => I * Real.pi * t) (by fun_prop) _ _ hab s

private lemma tailColC_hasDerivAt_deriv (n : ℕ) (s : ℝ) :
    HasDerivAt (deriv (tailColC n))
      (∑ j ∈ Finset.Icc (1 : ℤ) 15,
        ∫ t in minorantAtom (j - 1)..minorantAtom j,
          tailDensityC j n t * (I * Real.pi * t) ^ 2 * cexp (I * Real.pi * t * s)).re s := by
  have hfun : deriv (tailColC n) = fun (r : ℝ) =>
      ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        (∫ t in minorantAtom (j - 1)..minorantAtom j,
          (tailDensityC j n t * (I * Real.pi * t)) * cexp (I * Real.pi * t * r)).re := by
    funext r; rw [(tailColC_hasDerivAt n r).deriv, Complex.re_sum]
  rw [hfun, Complex.re_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
  have h := intervalIntegral_wave_hasDerivAt_re (fun t => tailDensityC j n t * (I * Real.pi * t))
    (by unfold tailDensityC; fun_prop) (fun t => I * Real.pi * t) (by fun_prop) _ _ hab s
  convert h using 2
  refine intervalIntegral.integral_congr fun t _ => by ring

private lemma tailColD_hasDerivAt_deriv (n : ℕ) (s : ℝ) :
    HasDerivAt (deriv (tailColD n))
      (∑ j ∈ Finset.Icc (1 : ℤ) 15,
        ∫ t in minorantAtom (j - 1)..minorantAtom j,
          tailDensityD j n t * (I * Real.pi * t) ^ 2 * cexp (I * Real.pi * t * s)).re s := by
  have hfun : deriv (tailColD n) = fun (r : ℝ) =>
      ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        (∫ t in minorantAtom (j - 1)..minorantAtom j,
          (tailDensityD j n t * (I * Real.pi * t)) * cexp (I * Real.pi * t * r)).re := by
    funext r; rw [(tailColD_hasDerivAt n r).deriv, Complex.re_sum]
  rw [hfun, Complex.re_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
  have h := intervalIntegral_wave_hasDerivAt_re (fun t => tailDensityD j n t * (I * Real.pi * t))
    (by unfold tailDensityD; fun_prop) (fun t => I * Real.pi * t) (by fun_prop) _ _ hab s
  convert h using 2
  refine intervalIntegral.integral_congr fun t _ => by ring

private lemma tailColC_hasDerivAt_deriv2 (n : ℕ) (s : ℝ) :
    DifferentiableAt ℝ (deriv (deriv (tailColC n))) s := by
  have hfun : deriv (deriv (tailColC n)) = fun (r : ℝ) =>
      ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        (∫ t in minorantAtom (j - 1)..minorantAtom j,
          (tailDensityC j n t * (I * Real.pi * t) ^ 2) * cexp (I * Real.pi * t * r)).re := by
    funext r; rw [(tailColC_hasDerivAt_deriv n r).deriv, Complex.re_sum]
  rw [hfun]
  refine DifferentiableAt.fun_sum fun j _ => ?_
  have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
  exact (intervalIntegral_wave_hasDerivAt_re (fun t => tailDensityC j n t * (I * Real.pi * t) ^ 2)
    (by unfold tailDensityC; fun_prop) (fun t => I * Real.pi * t) (by fun_prop) _ _ hab s).differentiableAt

/-! ### 4. Nodal jets of `tailColC` and `tailColD` -/

lemma tailColC_self_jet {n : ℕ} (hn : n % 36 ∈ shellResidues) :
    tailColC n n = minorantQN (n % 36) ∧
      HasDerivAt (tailColC n) (minorantQN (n % 36) * minorantDN (n % 36)) n := by
  have hP : minorantP = fun s => (s - n) ^ 2 * tailColC n s := by
    funext s
    by_cases hs : s = n
    · subst hs
      have h0 : minorantP (n : ℝ) = 0 := by
        have := minorantP_mod36 n 0
        simp only [add_zero] at this
        rw [this, minorantP_residue _ hn]
      simp [h0]
    · rw [tailColC_eq_div hn hs]
      have hne : s - n ≠ 0 := sub_ne_zero.mpr hs
      field_simp [hne]
  have hd1 (s : ℝ) : deriv minorantP s =
      2 * (s - n) * tailColC n s + (s - n) ^ 2 * deriv (tailColC n) s := by
    rw [hP]
    have h1 : HasDerivAt (fun t : ℝ => (t - n) ^ 2) (2 * (s - n)) s := by
      simpa using ((hasDerivAt_id s).sub_const (n : ℝ)).fun_pow 2
    exact (h1.fun_mul (tailColC_hasDerivAt n s).differentiableAt.hasDerivAt).deriv
  have hd2 (s : ℝ) : deriv (deriv minorantP) s =
      2 * tailColC n s + 4 * (s - n) * deriv (tailColC n) s +
        (s - n) ^ 2 * deriv (deriv (tailColC n)) s := by
    rw [funext hd1]
    have hA : HasDerivAt (fun t : ℝ => 2 * (t - n) * tailColC n t)
        (2 * tailColC n s + 2 * (s - n) * deriv (tailColC n) s) s := by
      have hlin : HasDerivAt (fun t : ℝ => 2 * (t - n)) 2 s := by
        simpa using ((hasDerivAt_id s).sub_const (n : ℝ)).const_mul 2
      exact (hlin.fun_mul (tailColC_hasDerivAt n s).differentiableAt.hasDerivAt).congr_deriv (by ring)
    have hB : HasDerivAt (fun t : ℝ => (t - n) ^ 2 * deriv (tailColC n) t)
        (2 * (s - n) * deriv (tailColC n) s + (s - n) ^ 2 * deriv (deriv (tailColC n)) s) s := by
      have hsq : HasDerivAt (fun t : ℝ => (t - n) ^ 2) (2 * (s - n)) s := by
        simpa using ((hasDerivAt_id s).sub_const (n : ℝ)).fun_pow 2
      exact (hsq.fun_mul (tailColC_hasDerivAt_deriv n s).differentiableAt.hasDerivAt).congr_deriv (by ring)
    rw [(hA.fun_add hB).deriv]; ring
  have hd3 : deriv (deriv (deriv minorantP)) n = 6 * deriv (tailColC n) n := by
    rw [funext hd2]
    have hA := (tailColC_hasDerivAt n n).differentiableAt.hasDerivAt.const_mul 2
    have hB : HasDerivAt (fun t : ℝ => 4 * (t - n) * deriv (tailColC n) t)
        (4 * deriv (tailColC n) n) n := by
      have hlin : HasDerivAt (fun t : ℝ => 4 * (t - n)) 4 n := by
        simpa using ((hasDerivAt_id (n : ℝ)).sub_const (n : ℝ)).const_mul 4
      simpa using hlin.fun_mul (tailColC_hasDerivAt_deriv n n).differentiableAt.hasDerivAt
    have hC : HasDerivAt (fun t : ℝ => (t - n) ^ 2 * deriv (deriv (tailColC n)) t) 0 n := by
      have hsq : HasDerivAt (fun t : ℝ => (t - n) ^ 2) 0 n := by
        simpa using ((hasDerivAt_id (n : ℝ)).sub_const (n : ℝ)).fun_pow 2
      simpa using hsq.fun_mul (tailColC_hasDerivAt_deriv2 n n).hasDerivAt
    rw [((hA.fun_add hB).fun_add hC).deriv]
    ring
  have hdiv : (n : ℝ) = ((n % 36 : ℕ) : ℝ) + 36 * ((n / 36 : ℕ) : ℝ) := by
    have := Nat.mod_add_div n 36
    have h' : ((n % 36 + 36 * (n / 36) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'.symm
  have hshift2 : deriv (deriv minorantP) n = deriv (deriv minorantP) (n % 36 : ℕ) := by
    rw [hdiv]; exact (minorantP_shift_derivs (n / 36) ((n % 36 : ℕ) : ℝ)).2.1
  have hshift3 : deriv (deriv (deriv minorantP)) n =
      deriv (deriv (deriv minorantP)) (n % 36 : ℕ) := by
    rw [hdiv]; exact (minorantP_shift_derivs (n / 36) ((n % 36 : ℕ) : ℝ)).2.2
  have hval : tailColC n n = minorantQN (n % 36) := by
    have h2 := hd2 n
    simp only [sub_self, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at h2
    rw [hshift2, deriv_deriv_minorantP_node hn] at h2
    linarith
  have hder : deriv (tailColC n) n = minorantQN (n % 36) * minorantDN (n % 36) := by
    rw [hshift3, deriv_third_minorantP_node hn] at hd3
    linarith
  exact ⟨hval, hder ▸ (tailColC_hasDerivAt n n).differentiableAt.hasDerivAt⟩

lemma tailColD_self_jet {n : ℕ} (hn : n % 36 ∈ shellResidues) :
    tailColD n n = 0 ∧ HasDerivAt (tailColD n) (minorantQN (n % 36)) n := by
  have hP : minorantP = fun s => (s - n) * tailColD n s := by
    funext s
    by_cases hs : s = n
    · subst hs
      have h0 : minorantP (n : ℝ) = 0 := by
        have := minorantP_mod36 n 0
        simp only [add_zero] at this
        rw [this, minorantP_residue _ hn]
      simp [h0]
    · rw [tailColD_eq_div hn hs]
      have hne : s - n ≠ 0 := sub_ne_zero.mpr hs
      field_simp [hne]
  have hd1 (s : ℝ) : deriv minorantP s =
      tailColD n s + (s - n) * deriv (tailColD n) s := by
    rw [hP]
    have h1 : HasDerivAt (fun t : ℝ => t - n) 1 s := (hasDerivAt_id s).sub_const (n : ℝ)
    simpa using (h1.fun_mul (tailColD_hasDerivAt n s).differentiableAt.hasDerivAt).deriv
  have hd2 : deriv (deriv minorantP) n = 2 * deriv (tailColD n) n := by
    rw [funext hd1]
    have hA := (tailColD_hasDerivAt n n).differentiableAt.hasDerivAt
    have hB : HasDerivAt (fun t : ℝ => (t - n) * deriv (tailColD n) t)
        (deriv (tailColD n) n) n := by
      have hlin : HasDerivAt (fun t : ℝ => t - n) 1 n := (hasDerivAt_id (n : ℝ)).sub_const (n : ℝ)
      simpa using hlin.fun_mul (tailColD_hasDerivAt_deriv n n).differentiableAt.hasDerivAt
    rw [(hA.fun_add hB).deriv]
    ring
  have hval : tailColD n n = 0 := by
    have h1 := hd1 n
    simp only [sub_self, zero_mul, add_zero] at h1
    rw [(minorantP_at_zero (isMinorantZero_of_mod36 hn)).2] at h1
    exact h1.symm
  have hshift2 : deriv (deriv minorantP) n = deriv (deriv minorantP) (n % 36 : ℕ) := by
    have hdiv : (n : ℝ) = ((n % 36 : ℕ) : ℝ) + 36 * ((n / 36 : ℕ) : ℝ) := by
      have := Nat.mod_add_div n 36
      have h' : ((n % 36 + 36 * (n / 36) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast this
      push_cast at h'
      exact h'.symm
    rw [hdiv]; exact (minorantP_shift_derivs (n / 36) ((n % 36 : ℕ) : ℝ)).2.1
  have hder : deriv (tailColD n) n = minorantQN (n % 36) := by
    rw [hshift2, deriv_deriv_minorantP_node hn] at hd2
    linarith
  exact ⟨hval, hder ▸ (tailColD_hasDerivAt n n).differentiableAt.hasDerivAt⟩

lemma tailColC_other_jet {n m : ℕ} (hn : n % 36 ∈ shellResidues) (hm : m % 36 ∈ shellResidues)
    (hne : m ≠ n) :
    tailColC n m = 0 ∧ HasDerivAt (tailColC n) 0 m := by
  have hmne : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast hne
  have hm0 : isMinorantZero (m : ℝ) := isMinorantZero_of_mod36 hm
  obtain ⟨hPm, hdPm⟩ := minorantP_at_zero hm0
  have hval : tailColC n m = 0 := by
    rw [tailColC_eq_div hn hmne, hPm, zero_div]
  have hloc : tailColC n =ᶠ[𝓝 (m : ℝ)] fun s => minorantP s / (s - n) ^ 2 := by
    have hopen : IsOpen {s : ℝ | s ≠ n} := isOpen_ne
    filter_upwards [hopen.mem_nhds hmne] with s hs
    exact tailColC_eq_div hn hs
  have hder : HasDerivAt (fun s : ℝ => minorantP s / (s - n) ^ 2) 0 m := by
    have h1 : HasDerivAt minorantP 0 m := by
      simpa [hdPm] using (minorantP_smooth.differentiable (by decide) (m : ℝ)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (s - n) ^ 2) (2 * ((m : ℝ) - n)) m := by
      simpa using ((hasDerivAt_id (m : ℝ)).sub_const (n : ℝ)).fun_pow 2
    have hden : ((m : ℝ) - n) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hmne)
    simpa [hPm] using h1.fun_div h2 hden
  exact ⟨hval, hder.congr_of_eventuallyEq hloc⟩

lemma tailColD_other_jet {n m : ℕ} (hn : n % 36 ∈ shellResidues) (hm : m % 36 ∈ shellResidues)
    (hne : m ≠ n) :
    tailColD n m = 0 ∧ HasDerivAt (tailColD n) 0 m := by
  have hmne : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast hne
  have hm0 : isMinorantZero (m : ℝ) := isMinorantZero_of_mod36 hm
  obtain ⟨hPm, hdPm⟩ := minorantP_at_zero hm0
  have hval : tailColD n m = 0 := by
    rw [tailColD_eq_div hn hmne, hPm, zero_div]
  have hloc : tailColD n =ᶠ[𝓝 (m : ℝ)] fun s => minorantP s / (s - n) := by
    have hopen : IsOpen {s : ℝ | s ≠ n} := isOpen_ne
    filter_upwards [hopen.mem_nhds hmne] with s hs
    exact tailColD_eq_div hn hs
  have hder : HasDerivAt (fun s : ℝ => minorantP s / (s - n)) 0 m := by
    have h1 : HasDerivAt minorantP 0 m := by
      simpa [hdPm] using (minorantP_smooth.differentiable (by decide) (m : ℝ)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => s - n) 1 m := (hasDerivAt_id (m : ℝ)).sub_const (n : ℝ)
    have hden : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr hmne
    simpa [hPm] using h1.fun_div h2 hden
  exact ⟨hval, hder.congr_of_eventuallyEq hloc⟩

/-! ### 5. Uniform bounds and termwise nodal jets of `tailProfile p C` -/

private lemma tailDensityC_bound (j : ℤ) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc (minorantAtom (j - 1)) (minorantAtom j)) :
    ‖tailDensityC j n t‖ ≤
      2 * Real.pi ^ 2 * ∑ ℓ ∈ Finset.Icc j 15,
        (|minorantAtom ℓ - minorantAtom (j - 1)| + |minorantAtom j - minorantAtom (j - 1)|) *
          ‖minorantPCoeff ℓ‖ := by
  unfold tailDensityC
  rw [norm_mul, show ‖(-2 * (Real.pi : ℂ) ^ 2)‖ = 2 * Real.pi ^ 2 by
    rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show ‖cexp (I * Real.pi * (minorantAtom ℓ - t) * ((n : ℝ) : ℂ))‖ = 1 by
      rw [show I * Real.pi * (minorantAtom ℓ - t) * ((n : ℝ) : ℂ) =
        I * ((Real.pi * (minorantAtom ℓ - t) * (n : ℝ) : ℝ) : ℂ) by push_cast; ring]
      exact norm_phase _,
    mul_one]
  have ht_dist : |minorantAtom ℓ - t| ≤
      |minorantAtom ℓ - minorantAtom (j - 1)| + |minorantAtom j - minorantAtom (j - 1)| := by
    have htri := abs_sub_le (minorantAtom ℓ) (minorantAtom (j - 1)) t
    have ht' : |minorantAtom (j - 1) - t| ≤ |minorantAtom j - minorantAtom (j - 1)| := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1),
        abs_of_nonneg (sub_nonneg.mpr (ht.1.trans ht.2))]
      linarith [ht.2]
    linarith
  exact mul_le_mul_of_nonneg_right ht_dist (norm_nonneg _)

private lemma tailDensityD_bound (j : ℤ) (n : ℕ) (t : ℝ) :
    ‖tailDensityD j n t‖ ≤ 2 * Real.pi * ∑ ℓ ∈ Finset.Icc j 15, ‖minorantPCoeff ℓ‖ := by
  unfold tailDensityD
  rw [norm_mul, show ‖(2 * I * (Real.pi : ℂ))‖ = 2 * Real.pi by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  rw [norm_mul,
    show ‖cexp (I * Real.pi * (minorantAtom ℓ - t) * ((n : ℝ) : ℂ))‖ = 1 by
      rw [show I * Real.pi * (minorantAtom ℓ - t) * ((n : ℝ) : ℂ) =
        I * ((Real.pi * (minorantAtom ℓ - t) * (n : ℝ) : ℝ) : ℂ) by push_cast; ring]
      exact norm_phase _,
    mul_one]

/-- Uniform bound on `|tailColC n s|`, `|deriv (tailColC n) s|`, `|tailColD n s|`, `|deriv (tailColD n) s|`. -/
lemma tailCol_uniform_bounds :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (s : ℝ),
      |tailColC n s| ≤ K ∧ |deriv (tailColC n) s| ≤ K ∧
      |tailColD n s| ≤ K ∧ |deriv (tailColD n) s| ≤ K := by
  -- Use `variationC` and `variationD` already proved in `Columns.lean`!
  let K := (1 + Real.pi) * (∑ j ∈ Finset.Icc (1 : ℤ) 15, (variationC j + variationD j))
  refine ⟨K, ?_, fun n s => ?_⟩
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
      add_nonneg (variationC_nonneg j) (variationD_nonneg j))
  have h1 : |tailColC n s| ≤ ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationC j := by
    unfold tailColC
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le hab
      (g := fun t => ‖tailDensityC j n t‖) ?_ ?_).trans (tailDensityC_variation j n)
    · exact Filter.Eventually.of_forall fun t _ => by
        rw [norm_mul, show I * Real.pi * t * s = I * ((Real.pi * t * s : ℝ) : ℂ) by push_cast; ring,
          norm_phase, mul_one]
    · exact (by unfold tailDensityC; fun_prop : Continuous _).norm.intervalIntegrable _ _
  have h2 : |deriv (tailColC n) s| ≤ Real.pi * ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationC j := by
    rw [(tailColC_hasDerivAt n s).deriv, Finset.mul_sum]
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_))
    have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj15 : j ≤ 15 := (Finset.mem_Icc.mp hj).2
    refine (intervalIntegral.norm_integral_le_of_norm_le hab
      (g := fun t => Real.pi * ‖tailDensityC j n t‖) ?_ ?_).trans ?_
    · exact Filter.Eventually.of_forall fun t ht => by
        have ht1 : |t| ≤ 1 := by
          unfold minorantAtom at ht
          have hlo : (0 : ℝ) ≤ ((j - 1 : ℤ) : ℝ) / 18 := by
            have : (0 : ℤ) ≤ j - 1 := by omega
            have : (0 : ℝ) ≤ ((j - 1 : ℤ) : ℝ) := by exact_mod_cast this
            linarith
          have hhi : ((j : ℤ) : ℝ) / 18 ≤ 1 := by
            have : (j : ℝ) ≤ 15 := by exact_mod_cast hj15
            linarith
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          Complex.norm_real, Real.norm_eq_abs,
          show I * Real.pi * t * s = I * ((Real.pi * t * s : ℝ) : ℂ) by push_cast; ring,
          norm_phase, mul_one]
        have hpi : Real.pi * |t| ≤ Real.pi := mul_le_of_le_one_right Real.pi_pos.le ht1
        nlinarith [norm_nonneg (tailDensityC j n t)]
    · exact ((by unfold tailDensityC; fun_prop : Continuous _).norm.const_mul Real.pi).intervalIntegrable _ _
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (tailDensityC_variation j n) Real.pi_pos.le
  have h3 : |tailColD n s| ≤ ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationD j := by
    unfold tailColD
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le hab
      (g := fun t => ‖tailDensityD j n t‖) ?_ ?_).trans (tailDensityD_variation j n)
    · exact Filter.Eventually.of_forall fun t _ => by
        rw [norm_mul, show I * Real.pi * t * s = I * ((Real.pi * t * s : ℝ) : ℂ) by push_cast; ring,
          norm_phase, mul_one]
    · exact (by unfold tailDensityD; fun_prop : Continuous _).norm.intervalIntegrable _ _
  have h4 : |deriv (tailColD n) s| ≤ Real.pi * ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationD j := by
    rw [(tailColD_hasDerivAt n s).deriv, Finset.mul_sum]
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_))
    have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj15 : j ≤ 15 := (Finset.mem_Icc.mp hj).2
    refine (intervalIntegral.norm_integral_le_of_norm_le hab
      (g := fun t => Real.pi * ‖tailDensityD j n t‖) ?_ ?_).trans ?_
    · exact Filter.Eventually.of_forall fun t ht => by
        have ht1 : |t| ≤ 1 := by
          unfold minorantAtom at ht
          have hlo : (0 : ℝ) ≤ ((j - 1 : ℤ) : ℝ) / 18 := by
            have : (0 : ℤ) ≤ j - 1 := by omega
            have : (0 : ℝ) ≤ ((j - 1 : ℤ) : ℝ) := by exact_mod_cast this
            linarith
          have hhi : ((j : ℤ) : ℝ) / 18 ≤ 1 := by
            have : (j : ℝ) ≤ 15 := by exact_mod_cast hj15
            linarith
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          Complex.norm_real, Real.norm_eq_abs,
          show I * Real.pi * t * s = I * ((Real.pi * t * s : ℝ) : ℂ) by push_cast; ring,
          norm_phase, mul_one]
        have hpi : Real.pi * |t| ≤ Real.pi := mul_le_of_le_one_right Real.pi_pos.le ht1
        nlinarith [norm_nonneg (tailDensityD j n t)]
    · exact ((by unfold tailDensityD; fun_prop : Continuous _).norm.const_mul Real.pi).intervalIntegrable _ _
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (tailDensityD_variation j n) Real.pi_pos.le
  have hC0 : 0 ≤ ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationC j :=
    Finset.sum_nonneg fun j _ => variationC_nonneg j
  have hD0 : 0 ≤ ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationD j :=
    Finset.sum_nonneg fun j _ => variationD_nonneg j
  have hsum_eq : ∑ j ∈ Finset.Icc (1 : ℤ) 15, (variationC j + variationD j) =
      (∑ j ∈ Finset.Icc (1 : ℤ) 15, variationC j) + ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationD j :=
    Finset.sum_add_distrib
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [K] <;> rw [hsum_eq] <;> nlinarith [Real.pi_pos]

/-- Interchange the slot integral with the `ℓ¹`-convergent tail sum. -/
lemma slotIntegral_hasSum_tail (p : NodeList) (j : ℤ) (w : ℝ → ℂ) (hw : Continuous w) :
    HasSum (fun n : minorantTail =>
      ∫ t in minorantAtom (j - 1)..minorantAtom j,
        ((p.a n : ℂ) * tailDensityC j n.val t + (p.b n : ℂ) * tailDensityD j n.val t) * w t)
      (∫ t in minorantAtom (j - 1)..minorantAtom j, slotDensity p j t * w t) := by
  have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
  let a := minorantAtom (j - 1)
  let b := minorantAtom j
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn
  have hW0 : 0 ≤ W := le_trans (norm_nonneg _) (hW a ⟨le_rfl, hab⟩)
  -- Uniform bound on ‖tailDensityC j n t‖ and ‖tailDensityD j n t‖ on [a, b]
  let MC := 2 * Real.pi ^ 2 * ∑ ℓ ∈ Finset.Icc j 15,
    (|minorantAtom ℓ - a| + |b - a|) * ‖minorantPCoeff ℓ‖
  let MD := 2 * Real.pi * ∑ ℓ ∈ Finset.Icc j 15, ‖minorantPCoeff ℓ‖
  have hMC0 : 0 ≤ MC := by positivity
  have hMD0 : 0 ≤ MD := by positivity
  have hrew : ∀ n : minorantTail,
      ∫ t in minorantAtom (j - 1)..minorantAtom j,
        ((p.a n : ℂ) * tailDensityC j n.val t + (p.b n : ℂ) * tailDensityD j n.val t) * w t =
      ∫ t in Ioc a b,
        ((p.a n : ℂ) * tailDensityC j n.val t + (p.b n : ℂ) * tailDensityD j n.val t) * w t :=
    fun n => intervalIntegral.integral_of_le hab
  simp_rw [hrew]
  rw [intervalIntegral.integral_of_le hab]
  have htsum_pt : ∀ t ∈ Ioc a b,
      HasSum (fun n : minorantTail =>
        ((p.a n : ℂ) * tailDensityC j n.val t + (p.b n : ℂ) * tailDensityD j n.val t) * w t)
        (slotDensity p j t * w t) :=
    fun t _ => (slotDensity_hasSum p j t).mul_right (w t)
  have hdom : Summable fun n : minorantTail =>
      ∫ t in Ioc a b,
        ‖((p.a n : ℂ) * tailDensityC j n.val t + (p.b n : ℂ) * tailDensityD j n.val t) * w t‖ := by
    let bound : minorantTail → ℝ := fun n =>
      (|p.a n| * MC + |p.b n| * MD) * W * (b - a)
    have hsum_b : Summable bound :=
      (((p.sum_a.mul_right MC).add (p.sum_b.mul_right MD)).mul_right W).mul_right (b - a)
    refine Summable.of_nonneg_of_le (fun _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioc
      (fun _ _ => norm_nonneg _)) (fun n => ?_) hsum_b
    have hpt : ∀ t ∈ Ioc a b,
        ‖((p.a n : ℂ) * tailDensityC j n.val t + (p.b n : ℂ) * tailDensityD j n.val t) * w t‖ ≤
          (|p.a n| * MC + |p.b n| * MD) * W := fun t ht => by
      have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
      rw [norm_mul]
      refine mul_le_mul ?_ (hW t htI) (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (tailDensityC_bound j n.val t htI) (abs_nonneg _)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (tailDensityD_bound j n.val t) (abs_nonneg _)
    have hint1 : IntegrableOn (fun t => ‖((p.a n : ℂ) * tailDensityC j n.val t +
        (p.b n : ℂ) * tailDensityD j n.val t) * w t‖) (Ioc a b) := by
      have hc : Continuous fun t => ((p.a n : ℂ) * tailDensityC j n.val t +
          (p.b n : ℂ) * tailDensityD j n.val t) * w t := by
        unfold tailDensityC tailDensityD; fun_prop
      exact (hc.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun _ : ℝ => (|p.a n| * MC + |p.b n| * MD) * W) (Ioc a b) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    calc
      ∫ t in Ioc a b, ‖((p.a n : ℂ) * tailDensityC j n.val t +
          (p.b n : ℂ) * tailDensityD j n.val t) * w t‖
        ≤ ∫ _ in Ioc a b, (|p.a n| * MC + |p.b n| * MD) * W :=
          MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_Ioc hpt
      _ = bound n := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
            Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
          ring
  have hmeas (n : minorantTail) : IntegrableOn
      (fun t => ((p.a n : ℂ) * tailDensityC j n.val t +
        (p.b n : ℂ) * tailDensityD j n.val t) * w t) (Ioc a b) := by
    have hc : Continuous fun t => ((p.a n : ℂ) * tailDensityC j n.val t +
        (p.b n : ℂ) * tailDensityD j n.val t) * w t := by
      unfold tailDensityC tailDensityD; fun_prop
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h := MeasureTheory.hasSum_integral_of_summable_integral_norm hmeas hdom
  have heq : ∫ t in Ioc a b,
        ∑' n : minorantTail,
          ((p.a n : ℂ) * tailDensityC j n.val t + (p.b n : ℂ) * tailDensityD j n.val t) * w t =
      ∫ t in Ioc a b, slotDensity p j t * w t :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => (htsum_pt t ht).tsum_eq
  rw [← heq]
  exact h

lemma tailProfile_eq_tsum (p : NodeList) (C s : ℝ) :
    tailProfile p C s = C * minorantP s +
      ∑' n : minorantTail, (p.a n * tailColC n.val s + p.b n * tailColD n.val s) := by
  unfold tailProfile
  congr 1
  have hslot (j : ℤ) : HasSum (fun n : minorantTail =>
      (∫ t in minorantAtom (j - 1)..minorantAtom j,
        ((p.a n : ℂ) * tailDensityC j n.val t + (p.b n : ℂ) * tailDensityD j n.val t) *
          cexp (I * Real.pi * t * s)).re) (slotProfile p j s) := by
    rw [slotProfile_eq_integral p j s]
    exact Complex.reCLM.hasSum (slotIntegral_hasSum_tail p j (fun t => cexp (I * Real.pi * t * s))
      (by fun_prop))
  have hsum := hasSum_sum (s := Finset.Icc (1 : ℤ) 15) fun j _ => hslot j
  rw [← hsum.tsum_eq]
  congr 1
  funext n
  unfold tailColC tailColD
  rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : Continuous fun t => tailDensityC j n.val t * cexp (I * Real.pi * t * s) := by
    unfold tailDensityC; fun_prop
  have hd : Continuous fun t => tailDensityD j n.val t * cexp (I * Real.pi * t * s) := by
    unfold tailDensityD; fun_prop
  have hadd : ∫ t in minorantAtom (j - 1)..minorantAtom j,
      ((p.a n : ℂ) * tailDensityC j n.val t + (p.b n : ℂ) * tailDensityD j n.val t) *
        cexp (I * Real.pi * t * s) =
      (p.a n : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
          tailDensityC j n.val t * cexp (I * Real.pi * t * s)) +
      (p.b n : ℂ) * (∫ t in minorantAtom (j - 1)..minorantAtom j,
          tailDensityD j n.val t * cexp (I * Real.pi * t * s)) := by
    have hrew : ∀ t, ((p.a n : ℂ) * tailDensityC j n.val t +
          (p.b n : ℂ) * tailDensityD j n.val t) * cexp (I * Real.pi * t * s) =
        (p.a n : ℂ) * (tailDensityC j n.val t * cexp (I * Real.pi * t * s)) +
        (p.b n : ℂ) * (tailDensityD j n.val t * cexp (I * Real.pi * t * s)) := fun t => by ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_add ((hc.const_mul _).intervalIntegrable _ _)
      ((hd.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hadd]
  simp [Complex.add_re, Complex.mul_re]

lemma tailProfile_hasDerivAt_tsum (p : NodeList) (C s : ℝ) :
    HasDerivAt (tailProfile p C)
      (C * deriv minorantP s +
        ∑' n : minorantTail, (p.a n * deriv (tailColC n.val) s +
          p.b n * deriv (tailColD n.val) s)) s := by
  have hfun : tailProfile p C = fun r => C * minorantP r +
      ∑' n : minorantTail, (p.a n * tailColC n.val r + p.b n * tailColD n.val r) := by
    funext r; exact tailProfile_eq_tsum p C r
  rw [hfun]
  have hP : HasDerivAt (fun r => C * minorantP r) (C * deriv minorantP s) s :=
    (minorantP_smooth.differentiable (by decide) s).hasDerivAt.const_mul C
  refine hP.add ?_
  obtain ⟨K, hK0, hK⟩ := tailCol_uniform_bounds
  let u : minorantTail → ℝ := fun n => (|p.a n| + |p.b n|) * K
  have hu : Summable u := (p.sum_a.add p.sum_b).mul_right K
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : minorantTail) (r : ℝ) => p.a n * tailColC n.val r + p.b n * tailColD n.val r)
    (g' := fun (n : minorantTail) (r : ℝ) =>
      p.a n * deriv (tailColC n.val) r + p.b n * deriv (tailColD n.val) r)
    hu isOpen_univ isPreconnected_univ ?_ ?_ (y₀ := 0) (mem_univ 0) ?_ (mem_univ s)
  · intro n r _
    exact ((tailColC_hasDerivAt n.val r).differentiableAt.hasDerivAt.const_mul (p.a n)).fun_add
      ((tailColD_hasDerivAt n.val r).differentiableAt.hasDerivAt.const_mul (p.b n))
  · intro n r _
    rw [Real.norm_eq_abs]
    have h1 := (hK n.val r).2.1
    have h2 := (hK n.val r).2.2.2
    have htri := abs_add_le (p.a n * deriv (tailColC n.val) r) (p.b n * deriv (tailColD n.val) r)
    rw [abs_mul, abs_mul] at htri
    nlinarith [abs_nonneg (p.a n), abs_nonneg (p.b n)]
  · refine Summable.of_norm_bounded (g := u) hu fun n => ?_
    rw [Real.norm_eq_abs]
    have h1 := (hK n.val 0).1
    have h2 := (hK n.val 0).2.2.1
    have htri := abs_add_le (p.a n * tailColC n.val 0) (p.b n * tailColD n.val 0)
    rw [abs_mul, abs_mul] at htri
    nlinarith [abs_nonneg (p.a n), abs_nonneg (p.b n)]

theorem tailProfile_finite_node_jet (p : NodeList) (C : ℝ) (m : minorantNodes) :
    tailProfile p C m.val = 0 ∧ HasDerivAt (tailProfile p C) 0 m.val := by
  have hm_res : m.val % 36 ∈ shellResidues := by
    have hm := m.property
    fin_cases m <;> decide
  have hm0 : isMinorantZero (m.val : ℝ) := isMinorantZero_of_mod36 hm_res
  obtain ⟨hPm, hdPm⟩ := minorantP_at_zero hm0
  have hne (n : minorantTail) : m.val ≠ n.val := by
    intro h; exact n.property.2 (h ▸ m.property)
  have hval : tailProfile p C m.val = 0 := by
    rw [tailProfile_eq_tsum, hPm, mul_zero, zero_add]
    have hzero : ∀ n : minorantTail,
        p.a n * tailColC n.val m.val + p.b n * tailColD n.val m.val = 0 := fun n => by
      have hn_res := n.property.1.2
      rw [(tailColC_other_jet hn_res hm_res (hne n)).1,
        (tailColD_other_jet hn_res hm_res (hne n)).1]
      ring
    simp [hzero]
  have hder : HasDerivAt (tailProfile p C) 0 m.val := by
    have h := tailProfile_hasDerivAt_tsum p C m.val
    have hzero : ∀ n : minorantTail,
        p.a n * deriv (tailColC n.val) m.val + p.b n * deriv (tailColD n.val) m.val = 0 := fun n => by
      have hn_res := n.property.1.2
      rw [(tailColC_other_jet hn_res hm_res (hne n)).2.deriv,
        (tailColD_other_jet hn_res hm_res (hne n)).2.deriv]
      ring
    simpa [hdPm, hzero] using h
  exact ⟨hval, hder⟩

theorem tailProfile_tail_node_jet (p : NodeList) (C : ℝ) (m : minorantTail) :
    tailProfile p C m.val = minorantQN (m.val % 36) * p.a m ∧
      HasDerivAt (tailProfile p C)
        (minorantQN (m.val % 36) * (p.b m + minorantDN (m.val % 36) * p.a m)) m.val := by
  have hm_res : m.val % 36 ∈ shellResidues := m.property.1.2
  have hm0 : isMinorantZero (m.val : ℝ) := isMinorantZero_of_mod36 hm_res
  obtain ⟨hPm, hdPm⟩ := minorantP_at_zero hm0
  have hval : tailProfile p C m.val = minorantQN (m.val % 36) * p.a m := by
    rw [tailProfile_eq_tsum, hPm, mul_zero, zero_add]
    rw [tsum_eq_single m]
    · rw [(tailColC_self_jet hm_res).1, (tailColD_self_jet hm_res).1]
      ring
    · intro n hn
      have hne : m.val ≠ n.val := fun h => hn (Subtype.ext h.symm)
      rw [(tailColC_other_jet n.property.1.2 hm_res hne).1,
        (tailColD_other_jet n.property.1.2 hm_res hne).1]
      ring
  have hder : HasDerivAt (tailProfile p C)
      (minorantQN (m.val % 36) * (p.b m + minorantDN (m.val % 36) * p.a m)) m.val := by
    have h := tailProfile_hasDerivAt_tsum p C m.val
    rw [hdPm, mul_zero, zero_add, tsum_eq_single m] at h
    · rw [(tailColC_self_jet hm_res).2.deriv, (tailColD_self_jet hm_res).2.deriv] at h
      exact h.congr_deriv (by ring)
    · intro n hn
      have hne : m.val ≠ n.val := fun h => hn (Subtype.ext h.symm)
      rw [(tailColC_other_jet n.property.1.2 hm_res hne).2.deriv,
        (tailColD_other_jet n.property.1.2 hm_res hne).2.deriv]
      ring
  exact ⟨hval, hder⟩

/-! ### 6. Own-side periodic jets of `weightedFiniteProfile p` at tail nodes -/

lemma finiteProfile_at_zero_copy (p : NodeList) (k : ℤ) :
    finiteProfile p (36 * (k : ℝ)) = minorantQN 0 * minorantC0 ∧
      HasDerivAt (finiteProfile p) (minorantQN 0 * (minorantDN 0 * minorantC0)) (36 * (k : ℝ)) := by
  have h0 : finiteProfile p 0 = minorantQN 0 * minorantC0 ∧
      HasDerivAt (finiteProfile p) (minorantQN 0 * (minorantDN 0 * minorantC0)) 0 := by
    have h0res : (0 : ℕ) ∈ shellResidues := by decide
    have hne (n : minorantNodes) : (0 : ℕ) ≠ n.val := by
      intro h; exact (by decide : 0 ∉ minorantNodes) (h ▸ n.property)
    constructor
    · unfold finiteProfile
      have hv := finiteProfileColumn_value h0res (minorantC0 : ℝ) 0
      simp only [Nat.cast_zero] at hv
      rw [hv]
      have hz : ∑ n : minorantNodes, finiteProfileColumn n.val (p.c n) (p.d n) 0 = 0 :=
        Finset.sum_eq_zero fun n _ => by
          simpa using (finiteProfileColumn_other h0res (hne n) (p.c n) (p.d n)).1
      rw [hz, add_zero]
    · have hA : HasDerivAt (finiteProfileColumn 0 (minorantC0 : ℝ) 0)
          (minorantQN 0 * (0 + minorantDN 0 * (minorantC0 : ℝ))) 0 := by
        simpa using finiteProfileColumn_jet h0res (minorantC0 : ℝ) 0
      have hB : HasDerivAt (fun s => ∑ n : minorantNodes, finiteProfileColumn n.val (p.c n) (p.d n) s)
          0 0 := by
        simpa using HasDerivAt.fun_sum (u := Finset.univ) fun n _ =>
          (by simpa using (finiteProfileColumn_other h0res (hne n) (p.c n) (p.d n)).2 :
            HasDerivAt (finiteProfileColumn n.val (p.c n) (p.d n)) 0 0)
      have hC := hA.fun_add hB
      convert hC using 1
      · funext s; simp [finiteProfile]
      · simp
  have per := (finiteProfile_periodic p).int_mul k
  refine ⟨by simpa [mul_comm] using (per 0).trans h0.1, ?_⟩
  have hg : HasDerivAt (fun s : ℝ => s - (k : ℝ) * 36) 1 (36 * (k : ℝ)) :=
    (hasDerivAt_id _).sub_const _
  have hf : HasDerivAt (finiteProfile p) (minorantQN 0 * (minorantDN 0 * minorantC0))
      (36 * (k : ℝ) - (k : ℝ) * 36) := by
    rw [show (36 : ℝ) * k - k * 36 = 0 by ring]; exact h0.2
  have hshift := hf.comp (h := fun s : ℝ => s - (k : ℝ) * 36) (36 * (k : ℝ)) hg
  convert hshift using 1
  · funext x
    simpa only [Function.comp_apply, sub_add_cancel] using per (x - (k : ℝ) * 36)
  · ring

lemma finiteProfile_at_other_residue (p : NodeList) {r : ℕ} (hr : r ∈ shellResidues)
    (hr0 : r ≠ 0) (hrf : r ∉ minorantNodes) (k : ℤ) :
    finiteProfile p ((r : ℝ) + 36 * k) = 0 ∧
      HasDerivAt (finiteProfile p) 0 ((r : ℝ) + 36 * k) := by
  have hbase : finiteProfile p r = 0 ∧ HasDerivAt (finiteProfile p) 0 r := by
    have hne (n : minorantNodes) : r ≠ n.val := fun h => hrf (h ▸ n.property)
    constructor
    · unfold finiteProfile
      rw [(finiteProfileColumn_other hr hr0 _ _).1, zero_add]
      exact Finset.sum_eq_zero fun n _ => (finiteProfileColumn_other hr (hne n) _ _).1
    · have hA := (finiteProfileColumn_other hr hr0 minorantC0 0).2
      have hB : HasDerivAt (fun s => ∑ n : minorantNodes, finiteProfileColumn n.val (p.c n) (p.d n) s)
          0 r := by
        simpa using HasDerivAt.fun_sum (u := Finset.univ) fun n _ =>
          (finiteProfileColumn_other hr (hne n) (p.c n) (p.d n)).2
      convert hA.add hB using 1
      · funext s; simp [finiteProfile]
      · simp
  have per := (finiteProfile_periodic p).int_mul k
  refine ⟨by simpa [mul_comm] using (per r).trans hbase.1, ?_⟩
  have hg : HasDerivAt (fun s : ℝ => s - k * 36) 1 ((r : ℝ) + 36 * k) := (hasDerivAt_id _).sub_const _
  have hf : HasDerivAt (finiteProfile p) 0 ((r : ℝ) + 36 * k - k * 36) := by
    rw [show (r : ℝ) + 36 * k - k * 36 = r by ring]; exact hbase.2
  have hshift := hf.comp (h := fun s : ℝ => s - k * 36) ((r : ℝ) + 36 * k) hg
  convert hshift using 1
  · funext x
    simpa only [Function.comp_apply, sub_add_cancel] using per (x - k * 36)
  · ring

/-- Exact own-side jet of `weightedFiniteProfile p` at any tail node `m`. -/
theorem weightedFiniteProfile_tail_jet (p : NodeList) (m : minorantTail) :
    let r := m.val % 36
    let e := Real.exp (-(Real.pi * (minorantEta : ℝ)) * m.val)
    let Q := minorantQN r
    let D := minorantDN r
    let c := if h : r ∈ minorantNodes then p.c ⟨r, h⟩ else if r = 0 then (minorantC0 : ℝ) else 0
    let d := if h : r ∈ minorantNodes then p.d ⟨r, h⟩ else 0
    weightedFiniteProfile p m.val = e * Q * c ∧
      HasDerivAt (weightedFiniteProfile p) (e * Q * (d + (D - Real.pi * (minorantEta : ℝ)) * c))
        m.val := by
  intro r e Q D c d
  have hm_eq : (m.val : ℝ) = (r : ℝ) + 36 * ((m.val / 36 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div m.val 36).symm
  have hfun : weightedFiniteProfile p = fun s =>
      Real.exp (-(Real.pi * (minorantEta : ℝ)) * s) * finiteProfile p s := by
    funext s; exact weightedFiniteProfile_eq p s
  have hbase : finiteProfile p m.val = Q * c ∧
      HasDerivAt (finiteProfile p) (Q * (d + D * c)) m.val := by
    by_cases hrf : r ∈ minorantNodes
    · have hc : c = p.c ⟨r, hrf⟩ := dif_pos hrf
      have hd : d = p.d ⟨r, hrf⟩ := dif_pos hrf
      rw [hc, hd, hm_eq]
      simpa [mul_comm, Q, D] using finiteProfile_jet_copy p ⟨r, hrf⟩ ((m.val / 36 : ℕ) : ℤ)
    · by_cases hr0 : r = 0
      · have hc : c = (minorantC0 : ℝ) := by
          dsimp only [c]; rw [dif_neg hrf, if_pos hr0]
        have hd : d = 0 := dif_neg hrf
        rw [hc, hd, hm_eq]
        have h0 := finiteProfile_at_zero_copy p ((m.val / 36 : ℕ) : ℤ)
        simpa [hr0, Q, D] using h0
      · have hc : c = 0 := by
          dsimp only [c]; rw [dif_neg hrf, if_neg hr0]
        have hd : d = 0 := dif_neg hrf
        rw [hc, hd, hm_eq]
        simpa [Q, D] using finiteProfile_at_other_residue p m.property.1.2 hr0 hrf
          ((m.val / 36 : ℕ) : ℤ)
  constructor
  · rw [weightedFiniteProfile_eq, hbase.1]; ring
  · rw [hfun]
    have h := damped_hasDerivAt hbase.2 (v := (minorantEta : ℝ))
    rw [hbase.1] at h
    exact h.congr_deriv (by ring)

/-! ### 7. First and second `s`-derivatives of the spectral formula for `𝓕 (nodeInput p C)` -/

/-- Spectral RHS for `e^{π v s} (𝓕 (nodeInput p C) (radiusPoint s)).re`, valid on all `ℝ`. -/
noncomputable def fourierSpectral (p : NodeList) (C v s : ℝ) : ℝ :=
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
        cexp (I * Real.pi * waveZeta minorantH v t * s)).re

lemma fourierSpectral_eq (p : NodeList) (C v s : ℝ) (hs : 0 ≤ s) :
    Real.exp (Real.pi * v * s) * (𝓕 (nodeInput p C) (radiusPoint s)).re =
      fourierSpectral p C v s :=
  fourier_nodeInput_spectral p C v s hs

/-- `k`-th `s`-derivative of `fourierSpectral p C v`. -/
noncomputable def fourierSpectralDeriv (p : NodeList) (C v : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range 16,
    ((minorantC0 : ℂ) * columnCsc (j : ℤ) 0) *
      waveLambda minorantHH (minorantAtom (j : ℤ)) *
      (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ))) ^ k *
      cexp (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ)) * s)).re +
  ∑ n : minorantNodes,
    (∑ j ∈ Finset.range 16,
      ((p.c n : ℂ) * columnCsc (j : ℤ) n + (p.d n : ℂ) * columnCot (j : ℤ) n) *
        waveLambda minorantHH (minorantAtom (j : ℤ)) *
        (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ))) ^ k *
        cexp (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ)) * s)).re +
  (∑ j ∈ Finset.range 16,
    ((C : ℂ) * foldWeight (j : ℤ) * minorantPCoeff (j : ℤ)) *
      waveLambda minorantH (minorantAtom (j : ℤ)) *
      (I * Real.pi * waveZeta minorantH v (minorantAtom (j : ℤ))) ^ k *
      cexp (I * Real.pi * waveZeta minorantH v (minorantAtom (j : ℤ)) * s)).re +
  ∑ j ∈ Finset.Icc (1 : ℤ) 15,
    (∫ t in minorantAtom (j - 1)..minorantAtom j,
      slotDensity p j t * waveLambda minorantH t *
        (I * Real.pi * waveZeta minorantH v t) ^ k *
        cexp (I * Real.pi * waveZeta minorantH v t * s)).re

lemma fourierSpectralDeriv_zero (p : NodeList) (C v s : ℝ) :
    fourierSpectralDeriv p C v 0 s = fourierSpectral p C v s := by
  simp [fourierSpectralDeriv, fourierSpectral]

private lemma continuous_waveLambda_h : Continuous (waveLambda minorantH) := by
  have hk : (0 : ℝ) < minorantH := by norm_num [minorantH]
  have hden : ∀ t : ℝ, ((minorantH : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := fun t h => by
    have h' : (minorantH : ℝ) ^ 2 + t ^ 2 = 0 := by exact_mod_cast h
    nlinarith [sq_pos_of_ne_zero hk.ne', sq_nonneg t]
  unfold waveLambda
  exact (continuous_const.add (continuous_const.mul continuous_ofReal)).div
    (continuous_const.mul (continuous_const.add (continuous_ofReal.pow 2)))
    (fun t => mul_ne_zero (by exact_mod_cast triB_ne_zero) (hden t))

private lemma continuous_waveZeta_h (v : ℝ) : Continuous (waveZeta minorantH v) := by
  have hk : (0 : ℝ) < minorantH := by norm_num [minorantH]
  have hdenR : ∀ t : ℝ, (minorantH : ℝ) ^ 2 + t ^ 2 ≠ 0 := fun t => by
    nlinarith [sq_pos_of_ne_zero hk.ne', sq_nonneg t]
  have hX : Continuous (waveX minorantH) := by
    unfold waveX; exact continuous_const.div (by fun_prop) hdenR
  unfold waveZeta
  exact ((continuous_ofReal.neg).mul (continuous_ofReal.comp hX)).add
    (continuous_const.mul ((continuous_const.mul (continuous_ofReal.comp hX)).sub continuous_const))

lemma fourierSpectralDeriv_hasDerivAt (p : NodeList) (C v : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (fourierSpectralDeriv p C v k) (fourierSpectralDeriv p C v (k + 1) s) s := by
  have hexp_d (a w : ℂ) : HasDerivAt (fun r : ℝ => (a * cexp (w * r)).re)
      (a * w * cexp (w * s)).re s := by
    have h1 : HasDerivAt (fun r : ℝ => w * (r : ℂ)) w s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul w
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (h1.cexp.const_mul a)).congr_deriv (by
      simp only [Complex.reCLM_apply]; congr 1; ring)
  unfold fourierSpectralDeriv
  have hA : HasDerivAt (fun (r : ℝ) => (∑ j ∈ Finset.range 16,
      ((minorantC0 : ℂ) * columnCsc (j : ℤ) 0) * waveLambda minorantHH (minorantAtom (j : ℤ)) *
        (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ))) ^ k *
        cexp (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ)) * r)).re)
      (∑ j ∈ Finset.range 16,
      ((minorantC0 : ℂ) * columnCsc (j : ℤ) 0) * waveLambda minorantHH (minorantAtom (j : ℤ)) *
        (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ))) ^ (k + 1) *
        cexp (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ)) * s)).re s := by
    simp_rw [Complex.re_sum]
    refine HasDerivAt.fun_sum fun j _ => ?_
    convert hexp_d _ _ using 2; rw [pow_succ]; ring
  have hB : HasDerivAt (fun (r : ℝ) => ∑ n : minorantNodes, (∑ j ∈ Finset.range 16,
      ((p.c n : ℂ) * columnCsc (j : ℤ) n + (p.d n : ℂ) * columnCot (j : ℤ) n) *
        waveLambda minorantHH (minorantAtom (j : ℤ)) *
        (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ))) ^ k *
        cexp (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ)) * r)).re)
      (∑ n : minorantNodes, (∑ j ∈ Finset.range 16,
      ((p.c n : ℂ) * columnCsc (j : ℤ) n + (p.d n : ℂ) * columnCot (j : ℤ) n) *
        waveLambda minorantHH (minorantAtom (j : ℤ)) *
        (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ))) ^ (k + 1) *
        cexp (I * Real.pi * waveZeta minorantHH v (minorantAtom (j : ℤ)) * s)).re) s := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    simp_rw [Complex.re_sum]
    refine HasDerivAt.fun_sum fun j _ => ?_
    convert hexp_d _ _ using 2; rw [pow_succ]; ring
  have hC : HasDerivAt (fun (r : ℝ) => (∑ j ∈ Finset.range 16,
      ((C : ℂ) * foldWeight (j : ℤ) * minorantPCoeff (j : ℤ)) *
        waveLambda minorantH (minorantAtom (j : ℤ)) *
        (I * Real.pi * waveZeta minorantH v (minorantAtom (j : ℤ))) ^ k *
        cexp (I * Real.pi * waveZeta minorantH v (minorantAtom (j : ℤ)) * r)).re)
      (∑ j ∈ Finset.range 16,
      ((C : ℂ) * foldWeight (j : ℤ) * minorantPCoeff (j : ℤ)) *
        waveLambda minorantH (minorantAtom (j : ℤ)) *
        (I * Real.pi * waveZeta minorantH v (minorantAtom (j : ℤ))) ^ (k + 1) *
        cexp (I * Real.pi * waveZeta minorantH v (minorantAtom (j : ℤ)) * s)).re s := by
    simp_rw [Complex.re_sum]
    refine HasDerivAt.fun_sum fun j _ => ?_
    convert hexp_d _ _ using 2; rw [pow_succ]; ring
  have hD : HasDerivAt (fun (r : ℝ) => ∑ j ∈ Finset.Icc (1 : ℤ) 15,
      (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity p j t * waveLambda minorantH t *
          (I * Real.pi * waveZeta minorantH v t) ^ k *
          cexp (I * Real.pi * waveZeta minorantH v t * r)).re)
      (∑ j ∈ Finset.Icc (1 : ℤ) 15,
      (∫ t in minorantAtom (j - 1)..minorantAtom j,
        slotDensity p j t * waveLambda minorantH t *
          (I * Real.pi * waveZeta minorantH v t) ^ (k + 1) *
          cexp (I * Real.pi * waveZeta minorantH v t * s)).re) s := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hab : minorantAtom (j - 1) ≤ minorantAtom j := by unfold minorantAtom; push_cast; linarith
    have hg : Continuous fun t => slotDensity p j t * waveLambda minorantH t *
        (I * Real.pi * waveZeta minorantH v t) ^ k :=
      ((slotDensity_continuous p j).mul continuous_waveLambda_h).mul
        ((continuous_const.mul (continuous_waveZeta_h v)).pow k)
    have hw : Continuous fun t => I * Real.pi * waveZeta minorantH v t :=
      continuous_const.mul (continuous_waveZeta_h v)
    have h := intervalIntegral_wave_hasDerivAt_re _ hg _ hw _ _ hab s
    convert h using 2
    refine intervalIntegral.integral_congr fun t _ => by rw [pow_succ]; ring
  exact ((hA.fun_add hB).fun_add hC).fun_add hD

lemma fourier_nodeInput_hasDerivAt (p : NodeList) (C v : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r => Real.exp (Real.pi * v * r) * (𝓕 (nodeInput p C) (radiusPoint r)).re)
      (fourierSpectralDeriv p C v 1 s) s := by
  have heq : (fun r => Real.exp (Real.pi * v * r) * (𝓕 (nodeInput p C) (radiusPoint r)).re) =ᶠ[𝓝 s]
      fourierSpectral p C v := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact fourierSpectral_eq p C v r hr.le
  have h := fourierSpectralDeriv_hasDerivAt p C v 0 s
  simp only [show fourierSpectralDeriv p C v 0 = fourierSpectral p C v from
    funext (fourierSpectralDeriv_zero p C v), zero_add] at h
  exact h.congr_of_eventuallyEq heq

lemma fourier_nodeInput_iteratedDeriv_two (p : NodeList) (C v : ℝ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv 2 (fun r => Real.exp (Real.pi * v * r) * (𝓕 (nodeInput p C) (radiusPoint r)).re) s =
      fourierSpectralDeriv p C v 2 s := by
  have heq : (fun r => Real.exp (Real.pi * v * r) * (𝓕 (nodeInput p C) (radiusPoint r)).re) =ᶠ[𝓝 s]
      fourierSpectral p C v := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact fourierSpectral_eq p C v r hr.le
  rw [heq.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fourierSpectral p C v) = fourierSpectralDeriv p C v 1 := by
    funext r
    have h := fourierSpectralDeriv_hasDerivAt p C v 0 r
    simp only [show fourierSpectralDeriv p C v 0 = fourierSpectral p C v from
      funext (fourierSpectralDeriv_zero p C v), zero_add] at h
    exact h.deriv
  rw [hd1]
  exact (fourierSpectralDeriv_hasDerivAt p C v 1 s).deriv

end Hyperu.Minorant
