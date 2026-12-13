module

public import Hyperu.Minorant.WaveTaylor
public import Hyperu.Minorant.SignCertificate
public import Hyperu.Minorant.SineBound
public import Hyperu.Minorant.CellCover
public import Hyperu.Minorant.CurvatureTransfer

@[expose] public section

/-!
# Global sign comparison for the unmodified Fourier pair

The finite rows bound divided Taylor polynomials, not the profiles themselves.
The lemmas here separate the node identities and approximation errors from the
pointwise conclusions; in particular taking a minimum or maximum of a profile
would not preserve its Fourier identity.
-/

open Set

namespace Hyperu.Minorant

/-- The geometric cover uses exactly the verifier's nodes, widths and order. -/
theorem halfCellRows_eq_cert : halfCellRows = cells := rfl

/-- On an ordinary half-cell, the certified Taylor margins dominate both errors. -/
theorem signs_of_jet_margins {G J₁ J₂ : ℝ → ℝ} {m s T₁ T₂ E g : ℝ}
    (hval : J₁ m = G m) (hslope : deriv J₁ m = deriv G m)
    (hz : J₂ m = 0) (hdz : deriv J₂ m = 0)
    (hG : g ≤ jetQuot G m s)
    (h₁ : |jetQuot J₁ m s - T₁| ≤ E) (h₂ : |jetQuot J₂ m s - T₂| ≤ E)
    (hm₁ : E ≤ g - T₁) (hm₂ : E ≤ T₂) : J₁ s ≤ G s ∧ 0 ≤ J₂ s := by
  have hcmp : jetQuot J₁ m s ≤ jetQuot G m s := by linarith [(abs_le.mp h₁).2]
  have hpos : 0 ≤ jetQuot J₂ m s := by linarith [(abs_le.mp h₂).1]
  have h := mul_le_mul_of_nonneg_left hcmp (sq_nonneg (s-m))
  have h' := mul_nonneg (sq_nonneg (s-m)) hpos
  rw [jetQuot_identity, jetQuot_identity, hval, hslope] at h
  rw [jetQuot_identity, hz, hdz] at h'
  constructor <;> linarith

/-- The left half-cell at one can use the uniform Gaussian floor `Q₁/(2Z)`. -/
theorem gaussian_floor_one_left {z v : ℝ} (hz : 0 < z) (hzZ : z ≤ SignCertificate.Z) (hv : v < 0) :
    minorantQN 1 / (2 * SignCertificate.Z) ≤ jetQuot (minorantGz z) 1 (1+v) := by
  rw [gauss_jetQuot_eq hz hv.ne]
  have hg := deletedJet_gauss_of_nonpos (m := (1 : ℝ)) minorantQN_one_pos hz hv.le
  simp only [sub_self, zero_div, Real.exp_zero, mul_one] at hg
  exact (div_le_div_of_nonneg_left minorantQN_one_pos.le (by positivity) (by linarith)).trans hg

/-- In the cell of three the left step can be as large as `-1`.
Only the positive step is restricted to `1/2`. -/
theorem gaussian_floor_three {z v : ℝ} (hz : 0 < z) (hzZ : z ≤ SignCertificate.Z)
    (hv : v ≠ 0) (hhalf : v ≤ 1/2) :
    0.8 * minorantQN 1 * Real.exp ((1-3)/z) ≤ jetQuot (minorantGz z) 3 (3+v) := by
  rw [gauss_jetQuot_eq hz hv]
  have hQ : 0 ≤ minorantQN 1 * Real.exp ((1-3)/z) :=
    mul_nonneg minorantQN_one_pos.le (Real.exp_pos _).le
  dsimp [SignCertificate.Z] at hzZ
  rcases le_or_gt v 0 with hneg | hpos
  · refine le_trans ?_ (deletedJet_gauss_of_nonpos minorantQN_one_pos hz hneg)
    rw [le_div_iff₀ (by positivity : 0 < 2*z)]
    have h := mul_le_mul_of_nonneg_right (by linarith : 0.8*(2*z) ≤ 1) hQ
    linarith only [h]
  · refine le_trans ?_ (deletedJet_gauss_of_pos minorantQN_one_pos hz hpos)
    rw [le_div_iff₀ (by positivity : 0 < 6*z^2+4*z*v+v^2)]
    have h₀ : 0.8 * (6*z^2 + 4*z*v + v^2) ≤ 3*z+v := by
      nlinarith only [hz.le,hpos.le,mul_nonneg (sub_nonneg.mpr hzZ) hz.le,
        mul_nonneg (sub_nonneg.mpr hhalf) hz.le, mul_nonneg (sub_nonneg.mpr hzZ) hpos.le,
        mul_nonneg (sub_nonneg.mpr hhalf) hpos.le]
    linarith only [mul_le_mul_of_nonneg_left h₀ hQ]

/-- The exceptional half-cell: make the four Bernstein coefficients in `z/Z`
nonnegative after subtracting the `0.003` accuracy radius. The first coefficient
is multiplied by `v`; the argument also works at `v=0`. -/
theorem exceptional_gaussian_comparison {z v A D Q : ℝ} (hz : 0 < z)
    (hzZ : z ≤ SignCertificate.Z) (hv : v ∈ Icc 0 1)
    (h₀ : 0.046 ≤ Q+v*A)
    (h₁ : 0.056 ≤ Q*(v+SignCertificate.Z) +
      (2*(v^2+2*SignCertificate.Z*v)*A+v^2*D)/3)
    (h₂ : 0.024 ≤ Q*(v+2*SignCertificate.Z) +
      ((v^2+4*SignCertificate.Z*v+6*SignCertificate.Z^2)*A+
       2*(v^2+2*SignCertificate.Z*v)*D)/3)
    (h₃ : 0.027 ≤ Q*(v+3*SignCertificate.Z) +
      (v^2+4*SignCertificate.Z*v+6*SignCertificate.Z^2)*D) :
    0.003 ≤ Q*(v+3*z)/(v^2+4*z*v+6*z^2) +
      (1-z/SignCertificate.Z)*A+(z/SignCertificate.Z)*D := by
  let Z := SignCertificate.Z
  let b₀ := v^2
  let b₁ := v^2+2*Z*v
  let b₂ := v^2+4*Z*v+6*Z^2
  let c₀ := v*(Q+v*A) - 0.003*b₀
  let c₁ := Q*(v+Z)+(2*b₁*A+b₀*D)/3 - 0.003*(2*b₁+b₀)/3
  let c₂ := Q*(v+2*Z)+(b₂*A+2*b₁*D)/3 - 0.003*(b₂+2*b₁)/3
  let c₃ := Q*(v+3*Z)+b₂*D - 0.003*b₂
  have hv₂ : v^2 ≤ 1 := by nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hv.2), hv.2]
  have h₀' : 0 ≤ c₀ := by
    dsimp [c₀,b₀]
    nlinarith only [mul_nonneg hv.1 (sub_nonneg.mpr h₀), mul_nonneg hv.1 (sub_nonneg.mpr hv.2), hv.1]
  have hb₀ : b₀ ≤ 3.5 := by dsimp [b₀]; linarith
  have hb₁ : b₁ ≤ 3.5 := by dsimp [b₁,Z,SignCertificate.Z]; linarith [hv.2]
  have hb₂ : b₂ ≤ 3.5 := by dsimp [b₂,Z,SignCertificate.Z]; linarith [hv.2]
  change 0.056 ≤ Q*(v+Z) + (2*b₁*A+b₀*D)/3 at h₁
  change 0.024 ≤ Q*(v+2*Z) + (b₂*A+2*b₁*D)/3 at h₂
  change 0.027 ≤ Q*(v+3*Z) + b₂*D at h₃
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith only [hb₀,hb₁,h₁]
  have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith only [hb₁,hb₂,h₂]
  have hc₃ : 0 ≤ c₃ := by dsimp only [c₃]; linarith only [hb₂,h₃]
  let t := z/Z
  have ht : 0 ≤ t := div_nonneg hz.le (by norm_num)
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one (by norm_num : 0 < Z)).mpr hzZ)
  have hsum : 0 ≤ (1-t)^3*c₀ + 3*t*(1-t)^2*c₁ + 3*t^2*(1-t)*c₂ + t^3*c₃ := by positivity
  have hden : 0 < v^2+4*z*v+6*z^2 := by positivity [hv.1]
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hden]
  dsimp [t,c₀,c₁,c₂,c₃,b₀,b₁,b₂,Z,SignCertificate.Z] at hsum ⊢
  linarith only [hsum]

/-- The far tail uses `0.000081` (not `0.00081`) for the nonperiodic error. -/
theorem signs_on_tail_far {G J₁ J₂ : ℝ → ℝ} {s m : ℝ}
    (hm : isMinorantZero m) (hnear : ∀ t, isMinorantZero t → |s-m| ≤ |s-t|)
    (hs : s ≠ m)
    (h₁ : J₁ s ≤ G s - (3/500) * minorantP s + 0.000081 * (s-m)^2)
    (h₂ : (3/500) * minorantP s - 0.000081 * (s-m)^2 ≤ J₂ s) :
    J₁ s < G s ∧ 0 < J₂ s := by
  have h := sine_barrier hm hnear hs
  norm_num at h
  constructor <;> linarith [sq_nonneg (s-m)]

theorem signs_on_tail_mid {G J₁ J₂ : ℝ → ℝ} {s : ℝ} {m : ℕ}
    (hI : s ∈ Icc 14.5 23) (hm : m = 16 ∨ m = 19 ∨ m = 21)
    (hnear : ∀ t, isMinorantZero t → |s-m| ≤ |s-t|) (hs : s ≠ (m : ℝ))
    (h₁ : J₁ s ≤ G s - (3/500) * minorantP s + 0.0138 * (s-m)^2)
    (h₂ : (3/500) * minorantP s - 0.0138 * (s-m)^2 ≤ J₂ s) :
    J₁ s < G s ∧ 0 < J₂ s := by
  have h := sine_barrier_large hI hm hnear hs
  constructor <;> linarith [sq_nonneg (s-(m : ℝ))]

/-- The regional analytic estimates needed to use the finite rows and the sine
barrier. `finite` involves the *actual* divided jets, not profiles with their
values clipped. The curvature bounds concern only the nonperiodic defects. -/
structure RegionEstimates (p : CoefficientPair) (z : ℝ) : Prop where
  finite : ∀ (m : ℕ) Y, (m,Y) ∈ halfCellRows → ∀ y, Y.holds y → ∀ t ∈ Icc 0 1,
    let s := (m : ℝ) + y*t
    s ≠ m → ∃ g T₁ T₂ E : ℝ,
      g ≤ jetQuot (minorantGz z) m s ∧ |jetQuot (J1 p) m s - T₁| ≤ E ∧
      |jetQuot (J2 p) m s - T₂| ≤ E ∧ E ≤ g-T₁ ∧ E ≤ T₂
  middle : ∀ t ∈ Icc 14.5 23,
    -2 * 0.0138 ≤ iteratedDeriv 2 (lowerDefect p z) t ∧
    -2 * 0.0138 ≤ iteratedDeriv 2 (upperDefect p) t
  far : ∀ t ∈ Ici 23,
    -2 * 0.000081 ≤ iteratedDeriv 2 (lowerDefect p z) t ∧
    -2 * 0.000081 ≤ iteratedDeriv 2 (upperDefect p) t

theorem signs_of_region_estimates {p : CoefficientPair} {z : ℝ}
    (hj : MatchesJets p z) (h : RegionEstimates p z) {s : ℝ} (hs : s ∈ Ici 0) :
    J1 p s ≤ minorantGz z s ∧ 0 ≤ J2 p s := by
  have node (n : ℕ) (hn : n ∈ shellN) (he : s = n) :
      J1 p s ≤ minorantGz z s ∧ 0 ≤ J2 p s := by
    rw [he, hj.value₁ n hn, hj.value₂ n hn]
    exact ⟨le_rfl, le_rfl⟩
  by_cases hsmall : s ≤ 14.5
  · obtain ⟨m, Y, y, t, hrow, hm, hy, ht, he⟩ := finite_cells_cover ⟨hs, hsmall⟩
    by_cases hn : s = m
    · exact node m hm hn
    obtain ⟨g, A, B, E, hg, ha, hb, hA, hB⟩ := h.finite m Y hrow y hy t ht (he ▸ hn)
    rw [← he] at hg ha hb
    exact signs_of_jet_margins (hj.value₁ m hm) (hj.slope₁ m hm) (hj.value₂ m hm)
      (hj.slope₂ m hm) hg ha hb hA hB
  by_cases hmid : s ≤ 23
  · have hsI : s ∈ Icc 14.5 23 := ⟨le_of_not_ge hsmall, hmid⟩
    obtain ⟨n, hn, hm, hnear⟩ := nearest_middle hsI
    by_cases he : s = n
    · exact node n hn he
    have hnI : (n : ℝ) ∈ Icc 14.5 23 := by rcases hm with rfl|rfl|rfl <;> norm_num
    have hz : isMinorantZero n := by
      apply zero_of_residue
      rcases hm with rfl|rfl|rfl <;> decide
    have hi {t : ℝ} (ht : t ∈ uIoo (n : ℝ) s) : t ∈ Icc 14.5 23 :=
      ⟨(le_min hnI.1 hsI.1).trans ht.1.le, ht.2.le.trans (max_le hnI.2 hsI.2)⟩
    have e := defect_lower_bounds p hj hn hz (by linarith : 0 < s)
      (fun t ht => (h.middle t (hi ht)).1) (fun t ht => (h.middle t (hi ht)).2)
    have H := signs_on_tail_mid (G := minorantGz z) (J₁ := J1 p) (J₂ := J2 p)
      hsI hm hnear he (by convert e.1 using 1) (by convert e.2 using 1)
    exact ⟨H.1.le, H.2.le⟩
  · obtain ⟨n, hn, hn25, hz, hnear⟩ := nearest_far (lt_of_not_ge hmid)
    by_cases he : s = n
    · exact node n hn he
    have hn' : 23 ≤ (n : ℝ) := by exact_mod_cast (show 23 ≤ n by omega)
    have hi {t : ℝ} (ht : t ∈ uIoo (n : ℝ) s) : t ∈ Ici 23 :=
      (le_min hn' (le_of_not_ge hmid)).trans ht.1.le
    have e := defect_lower_bounds p hj hn hz (by linarith : 0 < s)
      (fun t ht => (h.far t (hi ht)).1) (fun t ht => (h.far t (hi ht)).2)
    have H := signs_on_tail_far (G := minorantGz z) (J₁ := J1 p) (J₂ := J2 p)
      hz hnear he (by convert e.1 using 1) (by convert e.2 using 1)
    exact ⟨H.1.le, H.2.le⟩

theorem j1_le_gz {p : CoefficientPair} {z : ℝ} (hj : MatchesJets p z) (h : RegionEstimates p z)
    {s : ℝ} (hs : s ∈ Ici 0) : J1 p s ≤ minorantGz z s := (signs_of_region_estimates hj h hs).1

theorem j2_nonneg {p : CoefficientPair} {z : ℝ} (hj : MatchesJets p z) (h : RegionEstimates p z)
    {s : ℝ} (hs : s ∈ Ici 0) : 0 ≤ J2 p s := (signs_of_region_estimates hj h hs).2

end Hyperu.Minorant