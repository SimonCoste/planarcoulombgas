module

public import Hyperu.Minorant.Spectral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# The nodal constant as a limit of `P`.

Around a shell residue `n`, the factor `(2 sin(κ u))²` contributes `(2κ)²`, and
every other factor stays positive. The resulting limit is the sine product
`minorantQN`.
-/

open Filter Topology Finset
open scoped Topology

namespace Hyperu.Minorant

/-- Second-order coefficient `Q_n = lim_{u → 0} P(n + u) / u²`. -/
noncomputable def minorantQN (n : ℕ) : ℝ :=
  Real.pi ^ 2 * ((2 : ℝ) ^ 26 / 81) *
    ∏ a ∈ shellResidues.erase n,
      Real.sin (Real.pi * (Int.natAbs ((n : ℤ) - (a : ℤ))) / 36) ^ 2

lemma shellResidues_card : shellResidues.card = 15 := by decide

lemma minorantKappa_ne_zero : minorantKappa ≠ 0 := by
  unfold minorantKappa
  positivity

lemma minorantKappa_sq : minorantKappa ^ 2 = Real.pi ^ 2 / 1296 := by
  unfold minorantKappa
  ring

/-- Splitting off the vanishing factor at a shell residue. -/
lemma minorantP_split {n : ℕ} (hn : n ∈ shellResidues) (u : ℝ) :
    minorantP ((n : ℝ) + u) =
      (2 * Real.sin (minorantKappa * u)) ^ 2 *
        ∏ a ∈ shellResidues.erase n,
          (2 * Real.sin (minorantKappa * ((n : ℝ) - a + u))) ^ 2 := by
  unfold minorantP
  have hprod := (Finset.mul_prod_erase shellResidues
    (fun a => (2 * Real.sin (minorantKappa * ((n : ℝ) + u - a))) ^ 2) hn).symm
  rw [hprod]
  congr 1
  · have : minorantKappa * ((n : ℝ) + u - n) = minorantKappa * u := by ring
    rw [this]
  · refine Finset.prod_congr rfl ?_
    intro a _
    have : (n : ℝ) + u - a = (n : ℝ) - a + u := by ring
    rw [this]

lemma sin_sq_natAbs (n a : ℕ) :
    Real.sin (minorantKappa * ((n : ℝ) - a)) ^ 2 =
      Real.sin (Real.pi * (Int.natAbs ((n : ℤ) - (a : ℤ))) / 36) ^ 2 := by
  set z : ℤ := (n : ℤ) - a
  have hz : ((n : ℝ) - a) = (z : ℝ) := by
    simp only [z]
    norm_cast
  have hκ : minorantKappa * ((n : ℝ) - a) = Real.pi * (z : ℝ) / 36 := by
    rw [hz]
    unfold minorantKappa
    ring
  rw [hκ]
  have hnat : (z.natAbs : ℝ) = |(z : ℝ)| := by
    cases z with
    | ofNat k =>
      simp only [Int.natAbs, Int.ofNat_eq_natCast]
      exact (abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)).symm
    | negSucc k =>
      simp only [Int.natAbs, Int.cast_negSucc, abs_neg, Nat.cast_succ]
      exact (abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)).symm
  rw [hnat]
  rcases le_total (0 : ℝ) (z : ℝ) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    have : Real.pi * (-(z : ℝ)) / 36 = -(Real.pi * (z : ℝ) / 36) := by ring
    rw [this, Real.sin_neg]
    ring

/-- The sine product equals `(2κ)²` times the remaining squared factors. -/
theorem minorantQN_eq_factors {n : ℕ} (hn : n ∈ shellResidues) :
    minorantQN n =
      (2 * minorantKappa) ^ 2 *
        ∏ a ∈ shellResidues.erase n,
          (2 * Real.sin (minorantKappa * ((n : ℝ) - a))) ^ 2 := by
  have hcard : (shellResidues.erase n).card = 14 := by
    rw [Finset.card_erase_of_mem hn, shellResidues_card]
  have hfactor : ∀ a ∈ shellResidues.erase n,
      (2 * Real.sin (minorantKappa * ((n : ℝ) - a))) ^ 2 =
        4 * Real.sin (minorantKappa * ((n : ℝ) - a)) ^ 2 := by
    intro a _
    ring
  have hprod : ∏ a ∈ shellResidues.erase n,
        (2 * Real.sin (minorantKappa * ((n : ℝ) - a))) ^ 2 =
      4 ^ 14 * ∏ a ∈ shellResidues.erase n,
        Real.sin (minorantKappa * ((n : ℝ) - a)) ^ 2 := by
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hsin : ∏ a ∈ shellResidues.erase n,
        Real.sin (minorantKappa * ((n : ℝ) - a)) ^ 2 =
      ∏ a ∈ shellResidues.erase n,
        Real.sin (Real.pi * (Int.natAbs ((n : ℤ) - (a : ℤ))) / 36) ^ 2 := by
    refine Finset.prod_congr rfl ?_
    intro a _
    exact sin_sq_natAbs n a
  rw [hprod, hsin]
  have hcoef : (2 * minorantKappa) ^ 2 * (4 : ℝ) ^ 14 =
      Real.pi ^ 2 * ((2 : ℝ) ^ 26 / 81) := by
    have hsq : (2 * minorantKappa) ^ 2 = 4 * minorantKappa ^ 2 := by ring
    rw [hsq, minorantKappa_sq]
    have hπ : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp [hπ]
    norm_num
  unfold minorantQN
  rw [← hcoef]
  ring

lemma tendsto_sin_kappa_div :
    Tendsto (fun u : ℝ => Real.sin (minorantKappa * u) / u) (𝓝[≠] (0 : ℝ)) (𝓝 minorantKappa) := by
  have hmap : Tendsto (fun u : ℝ => minorantKappa * u) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun u : ℝ => minorantKappa * u :=
        continuous_const.mul continuous_id
      show Tendsto (fun u : ℝ => minorantKappa * u) (𝓝 0 ⊓ 𝓟 ({0} : Set ℝ)ᶜ) (𝓝 0)
      simpa using (hcont.tendsto 0).mono_left inf_le_left
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_ne_zero minorantKappa_ne_zero hu
  have hcomp := Real.tendsto_sin_div_nhdsNE_zero.comp hmap
  have hmul : Tendsto (fun u : ℝ => minorantKappa * (Real.sin (minorantKappa * u) / (minorantKappa * u)))
      (𝓝[≠] (0 : ℝ)) (𝓝 minorantKappa) := by
    simpa using (tendsto_const_nhds.mul hcomp)
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hκu : minorantKappa * u ≠ 0 := mul_ne_zero minorantKappa_ne_zero hu
  field_simp [hκu, minorantKappa_ne_zero]

lemma tendsto_local_factor :
    Tendsto (fun u : ℝ => (2 * Real.sin (minorantKappa * u) / u) ^ 2) (𝓝[≠] (0 : ℝ))
      (𝓝 ((2 * minorantKappa) ^ 2)) := by
  have hsq := (tendsto_sin_kappa_div.const_mul 2).pow 2
  have hfun : (fun u : ℝ => (2 * Real.sin (minorantKappa * u) / u) ^ 2) =
      fun u : ℝ => (2 * (Real.sin (minorantKappa * u) / u)) ^ 2 := by
    funext u
    ring
  simpa [hfun] using hsq

lemma tendsto_other_factors (n : ℕ) :
    Tendsto (fun u : ℝ => ∏ a ∈ shellResidues.erase n,
        (2 * Real.sin (minorantKappa * ((n : ℝ) - a + u))) ^ 2) (𝓝 (0 : ℝ))
      (𝓝 (∏ a ∈ shellResidues.erase n,
        (2 * Real.sin (minorantKappa * ((n : ℝ) - a))) ^ 2)) := by
  refine tendsto_finsetProd _ ?_
  intro a _
  have hcont : Continuous fun u : ℝ =>
      (2 * Real.sin (minorantKappa * ((n : ℝ) - a + u))) ^ 2 := by
    continuity
  simpa using hcont.tendsto 0

/-- `Q_n` is the second-order coefficient of `P` at the residue `n`. -/
theorem minorantQN_tendsto {n : ℕ} (hn : n ∈ shellResidues) :
    Tendsto (fun u : ℝ => minorantP ((n : ℝ) + u) / u ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (minorantQN n)) := by
  have hloc := tendsto_local_factor
  have hother := (tendsto_other_factors n).mono_left (inf_le_left : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have hmul := hloc.mul hother
  rw [← minorantQN_eq_factors hn] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hsplit := minorantP_split hn u
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  rw [hsplit]
  field_simp [hu2]

end Hyperu.Minorant
