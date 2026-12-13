module

public import Hyperu.Minorant.CertSign
public import Hyperu.Minorant.Profiles
public import Hyperu.Minorant.Bernstein
public import Hyperu.Minorant.OwnSideFactor

@[expose] public section

/-! # Real semantics of the half-cell sign certificate

The integer comparisons are made once in `CertSign`. Here they bound polynomials
with *arbitrary real coefficients* in the corresponding enclosures, throughout
the parameter polytope and the closed unit interval. No identification of those
coefficients with derivatives of the infinite interpolant is implicit. -/

open Hyperu.Minorant.Enclosure Finset

noncomputable section
namespace Hyperu.Minorant.SignCertificate

abbrev Z : ℝ := 391 / 1000
abbrev W : ℝ := 61 / 10000
abbrev Δ : ℝ := 18 / 100000
abbrev U : ℝ := 48 / 100000
abbrev P : ℝ := 3 / 10000000

/-- The parametrization of the eight columns in (appB-poly). -/
structure Parameters where
  z : ℝ
  w : ℝ
  δ : ℝ
  a : ℝ
  u : ℝ
  r : ℝ
  p : ℝ
  hz : z ∈ Set.Icc 0 Z
  hw : w ∈ Set.Icc 0 W
  hδ : δ ∈ Set.Icc 0 Δ
  hu : u ∈ Set.Icc 0 U
  ha : a ∈ Set.Icc 0 (Z * u)
  hr : r ∈ Set.Icc 0 P
  hp : p ∈ Set.Icc 0 P

def Parameters.coord (e : Parameters) : Fin 8 → ℝ :=
  ![e.z, 1, Z * e.w - e.δ, e.w, e.a, e.u, e.r, e.p]

/-- The Gaussian parameter is in the certified range for every `α ≥ 1`. -/
theorem gaussian_z_lt {α : ℝ} (hα : 1 ≤ α) : minorantZ α hα < Z := by
  have hb : triB < 0.8661 := by nlinarith [triB_sq, triB_pos]
  have hdiv : (1 / 0.8661 : ℝ) < α / triB :=
    (div_lt_div_of_pos_left one_pos triB_pos hb).trans_le (div_le_div_of_nonneg_right hα triB_pos.le)
  have hden := mul_lt_mul_of_pos_left (sub_lt_sub_right hdiv (minorantH : ℝ)) Real.pi_pos
  have hpi := mul_lt_mul_of_pos_right Real.pi_gt_d2
    (by norm_num [minorantH] : 0 < 1 / 0.8661 - (minorantH : ℝ))
  apply (div_lt_iff₀ (mul_pos Real.pi_pos (sub_pos.mpr (alpha_over_triB_gt_h hα)))).mpr
  norm_num [minorantH, Z] at hpi hden ⊢
  linarith

theorem gaussian_w_le {z : ℝ} (hz : 0 < z) (hzZ : z ≤ Z) : Real.exp (-2/z) ≤ W := by
  have hb : Real.exp (-2 / Z) ≤ W := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)/Z) 12
    rw [neg_div, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    norm_num [Z, W, sum_range_succ, Nat.factorial] at hsum ⊢
    linarith only [hsum]
  have h2z : 2 / Z ≤ 2 / z := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hz hzZ
  have hm : -(2 / z) ≤ -(2 / Z) := neg_le_neg h2z
  exact ((Real.exp_le_exp).mpr (by simpa [neg_div] using hm)).trans hb

/-- A tangent at `6` gives a quadratic bound on `(Z-z) exp(-2/z)`; no numerical
optimization of this expression, or evaluation at its critical point, is needed. -/
theorem gaussian_delta_lt {z : ℝ} (hz : 0 < z) (hzZ : z ≤ Z) :
    (Z-z) * Real.exp (-2/z) < 15/100000 := by
  have he : (400 : ℝ) < Real.exp 6 := by
    have h := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide : 6 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have hx : 0 ≤ 2/z - 5 := by
    have : 5 ≤ 2/z := (le_div_iff₀ hz).mpr (by dsimp [Z] at hzZ; linarith)
    linarith
  have htan : 2/z - 5 ≤ Real.exp (2/z - 6) := by linarith [Real.add_one_le_exp (2/z-6)]
  have hprod := mul_le_mul he.le htan hx (Real.exp_pos _).le
  rw [← Real.exp_add, add_sub_cancel] at hprod
  have hzprod := mul_le_mul_of_nonneg_right hprod hz.le
  have hc : (2/z - 5)*z = 2-5*z := by field_simp
  rw [mul_assoc, hc] at hzprod
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  apply lt_of_mul_lt_mul_right (a := z) _ hz.le
  dsimp [Z]
  nlinarith only [hzprod, sq_nonneg (z - 0.3455)]

/-- The actual target vector `(z,1,zw,w,zu,u,zp,p)` lies in the polytope.
Its third coordinate is expressed as `Z w - (Z-z) w`. -/
def gaussianParameters {α : ℝ} (hα : 1 ≤ α) : Parameters := by
  let z := minorantZ α hα
  let w := Real.exp (-2/z)
  let u := Real.exp (-3/z)
  let p := Real.exp (-6/z)
  have hz : 0 < z := minorantZ_pos hα
  have hzZ : z ≤ Z := (gaussian_z_lt hα).le
  have hw : w ≤ W := gaussian_w_le hz hzZ
  have hu₂ : u^2 = w^3 := by
    dsimp [u,w]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hp₂ : p = u^2 := by
    dsimp [p,u]
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hu : u ≤ U := by
    apply (sq_le_sq₀ (Real.exp_pos _).le (by norm_num : 0 ≤ U)).mp
    rw [hu₂]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hw 3).trans (by norm_num)
  have hp : p ≤ P := by
    rw [hp₂]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hu 2).trans (by norm_num)
  refine ⟨z,w,(Z-z)*w,z*u,u,z*p,p,⟨hz.le,hzZ⟩,⟨(Real.exp_pos _).le,hw⟩,
    ⟨mul_nonneg (sub_nonneg.mpr hzZ) (Real.exp_pos _).le,
      (gaussian_delta_lt hz hzZ).le.trans (by norm_num)⟩,
    ⟨(Real.exp_pos _).le,hu⟩,⟨mul_nonneg hz.le (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_right hzZ (Real.exp_pos _).le⟩,
    ⟨mul_nonneg hz.le (Real.exp_pos _).le,?_⟩,⟨(Real.exp_pos _).le,hp⟩⟩
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (hzZ.trans (by norm_num))).trans hp

def rowValue (e : Parameters) (c : Fin 8 → ℝ) : ℝ :=
  ∑ j, c j * e.coord j

def RowHolds (row : List Enclosure) (c : Fin 8 → ℝ) : Prop :=
  ∀ j, (row.getD j.val (ofInt 0)).holds (c j)

private theorem box {x b : ℝ} (hx : x ∈ Set.Icc 0 b) (k : ℝ) :
    b * min k 0 ≤ k * x := by
  rcases le_total k 0 with h | h
  · rw [min_eq_left h, mul_comm b]
    exact mul_le_mul_of_nonpos_left hx.2 h
  · rw [min_eq_right h, mul_zero]
    exact mul_nonneg h hx.1

private theorem triangle (e : Parameters) (k j : ℝ) :
    U * min (min 0 j) (j + Z * k) ≤ k * e.a + j * e.u := by
  rcases le_total k 0 with hk | hk
  · have h₁ := mul_le_mul_of_nonpos_left e.ha.2 hk
    have h₂ := box e.hu (j + Z * k)
    have h₃ : min (min 0 j) (j + Z * k) ≤ min (j + Z * k) 0 :=
      le_min (min_le_right _ _) ((min_le_left _ _).trans (min_le_left _ _))
    have h₄ := mul_le_mul_of_nonneg_left h₃ (by norm_num : 0 ≤ U)
    linarith only [h₁, h₂, h₄]
  · have h := mul_nonneg hk e.ha.1
    have hm : min (min 0 j) (j + Z * k) ≤ min j 0 :=
      (min_le_left _ _).trans_eq (min_comm _ _)
    linarith only [h, box e.hu j, mul_le_mul_of_nonneg_left hm (by norm_num : 0 ≤ U)]

private theorem zH : zEnc.holds Z := by simpa [zEnc] using ofRat_holds 391 1000 (by decide)
private theorem wH : wStar.holds W := by simpa [wStar] using ofRat_holds 61 10000 (by decide)
private theorem δH : deltaStar.holds Δ := by simpa [deltaStar] using ofRat_holds 18 100000 (by decide)
private theorem uH : uStar.holds U := by simpa [uStar] using ofRat_holds 48 100000 (by decide)
private theorem pH : pStar.holds P := by simpa [pStar] using ofRat_holds 3 10000000 (by decide)

theorem polyMinOnE_le (e : Parameters) {row : List Enclosure} {c : Fin 8 → ℝ}
    (hc : RowHolds row c) : ((polyMinOnE row).lo : ℝ) / scale ≤ rowValue e c := by
  have zeroH : (ofInt 0).holds (0 : ℝ) := by simpa using ofInt_holds 0
  have H := add_holds (add_holds (add_holds (add_holds (add_holds (hc 1)
    (mul_holds zH (minWith_holds (hc 0) zeroH)))
    (mul_holds wH (minWith_holds (add_holds (hc 3) (mul_holds zH (hc 2))) zeroH)))
    (mul_holds δH (minWith_holds (neg_holds (hc 2)) zeroH)))
    (mul_holds uH (minWith_holds (minWith_holds zeroH (hc 5))
      (add_holds (hc 5) (mul_holds zH (hc 4))))))
    (mul_holds pH (add_holds (minWith_holds (hc 6) zeroH) (minWith_holds (hc 7) zeroH)))
  apply H.1.trans
  simp [rowValue, Parameters.coord, Fin.sum_univ_succ]
  linarith only [box e.hz (c 0), box e.hw (c 3 + Z * c 2), box e.hδ (-(c 2)),
    triangle e (c 4) (c 5), box e.hr (c 6), box e.hp (c 7)]

private theorem foldMin_le (xs : List ℕ) (f : ℕ → Enclosure) (init : Enclosure) :
    (xs.foldl (fun b i => b.minWith (f i)) init).lo ≤ init.lo ∧
      ∀ i ∈ xs, (xs.foldl (fun b i => b.minWith (f i)) init).lo ≤ (f i).lo := by
  induction xs generalizing init with
  | nil => simp
  | cons n xs ih =>
    obtain ⟨h, h'⟩ := ih (init.minWith (f n))
    exact ⟨h.trans (min_le_left _ _), fun i hi => by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h.trans (min_le_right _ _)
      · exact h' i hi⟩

private lemma bernCoeff_holds {d i r : ℕ} (hr : r ≤ d) :
    (bernCoeff i r d).holds ((i.choose r : ℝ) / d.choose r) := by
  have hd := Nat.choose_pos hr
  simpa [bernCoeff, hd] using ofRat_holds (i.choose r) (d.choose r) (by exact_mod_cast hd)

/-- The `r`-th real coefficient of the scalar polynomial is `rowValue e (c r)`. -/
def PowersHold (rows : List (List Enclosure)) (d : ℕ) (c : ℕ → Fin 8 → ℝ) : Prop :=
  ∀ r ≤ d, RowHolds (rows.getD r []) (c r)

def bernRow (c : ℕ → Fin 8 → ℝ) (d i : ℕ) (j : Fin 8) : ℝ :=
  ∑ r ∈ range (i+1), c r j * ((i.choose r : ℝ) / d.choose r)

private lemma foldRange_holds {f : ℕ → Enclosure} {g : ℕ → ℝ} (n : ℕ)
    (h : ∀ i < n, (f i).holds (g i)) :
    ((List.range n).foldl (fun acc i => acc.add (f i)) (ofInt 0)).holds (∑ i ∈ range n, g i) := by
  induction n with
  | zero => simpa using ofInt_holds 0
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, sum_range_succ]
    exact add_holds (ih fun i hi => h i (by omega)) (h n (by omega))

private lemma ratComb_holds {rows d c} (hc : PowersHold rows d c) {i : ℕ} (hi : i ≤ d) :
    RowHolds (ratComb rows i d) (bernRow c d i) := by
  intro j
  have hj := j.isLt
  simp only [ratComb, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]
  apply foldRange_holds
  intro r hr
  have hrd : r ≤ d := by omega
  exact mul_holds (hc r hrd j) (bernCoeff_holds hrd)

def bernValue (e : Parameters) (c : ℕ → Fin 8 → ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (d+1), weight d i t * rowValue e (bernRow c d i)

theorem bernValue_eq_power (e : Parameters) (c : ℕ → Fin 8 → ℝ) (d : ℕ) (t : ℝ) :
    bernValue e c d t = ∑ r ∈ range (d+1), t^r * rowValue e (c r) := by
  have h (i : ℕ) : rowValue e (bernRow c d i) =
      ∑ r ∈ range (i+1), rowValue e (c r) * ((i.choose r : ℝ) / d.choose r) := by
    simp only [rowValue, bernRow, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro j _
    ring
  simp only [bernValue, h]
  exact bernstein_change_basis (fun r => rowValue e (c r)) d t

/-- Lower bound at every point of the half-cell, including both endpoints. -/
theorem bernsteinMinE_le (e : Parameters) {rows d c} (hc : PowersHold rows d c)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ((bernsteinMinE rows d).lo : ℝ) / scale ≤ bernValue e c d t := by
  let b := ((bernsteinMinE rows d).lo : ℝ) / scale
  calc
    b = (∑ i ∈ range (d+1), weight d i t) * b := by rw [weight_sum, one_mul]
    _ = ∑ i ∈ range (d+1), weight d i t * b := sum_mul ..
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg ht _ _)
      have h := (foldMin_le (List.range (d+1))
        (fun i => polyMinOnE (ratComb rows i d)) (ofInt (10^9))).2 i
        (List.mem_range.mpr (mem_range.mp hi))
      exact (div_le_div_of_nonneg_right (by exact_mod_cast h) (by exact_mod_cast scale_pos.le)).trans
        (polyMinOnE_le e (ratComb_holds hc (by simpa using hi)))

private lemma signParts : taylorCellsOk = true ∧ ordinaryCellsOk = true ∧ exceptionalOk = true := by
  simpa only [signOk, Bool.and_eq_true, and_assoc] using sign_ok

private lemma real_lt_of_separated {a b : Enclosure} (h : a.hi < b.lo) {x : ℝ} (hx : a.holds x) :
    x < (b.lo : ℝ) / scale :=
  hx.2.trans_lt (div_lt_div_of_pos_right (by exact_mod_cast h) (by exact_mod_cast scale_pos))

theorem taylor_lt {m y} (hy : (m,y) ∈ cells) {x l : ℝ}
    (hx : (trem m y).holds x) (hl : (taylorLim m).holds l) : x < l := by
  have h := List.all_eq_true.mp signParts.1 (m,y) hy
  change taylorOk m y = true at h
  simp only [taylorOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (real_lt_of_separated h.1 hx).trans_le hl.1

theorem taylor_denominators_positive {m y k} (hy : (m,y) ∈ cells)
    (hk : k = hLarge ∨ k = hSmall) {j : ℕ} (hj : j < 16) :
    let (_, da, db, _, _) := envParams k hSmall (tFreq j)
    0 < ((ofInt 1).sub ((y.abs.mul da).mul inv24)).lo ∧
      0 < ((ofInt 1).sub ((y.abs.mul db).mul inv24)).lo := by
  have h := List.all_eq_true.mp signParts.1 (m,y) hy
  change taylorOk m y = true at h
  simp only [taylorOk, Bool.and_eq_true] at h
  have hden : taylorDenomsOk k y = true := by rcases hk with rfl | rfl; exact h.2.1; exact h.2.2
  exact of_decide_eq_true (List.all_eq_true.mp hden j (List.mem_range.mpr hj))

/-- Ordinary side two, for every certified cell. -/
theorem ordinary₂ (e : Parameters) {m y} (hy : (m,y) ∈ cells) {c : ℕ → Fin 8 → ℝ}
    (hc : PowersHold (buildT1T2 m y).2 20 c) {t l : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hl : (ordTgt2 m (ySignZ y)).holds l) : l < bernValue e c 20 t := by
  have h := List.all_eq_true.mp signParts.2.1 (m,y) hy
  change ordinaryOk m y = true at h
  simp only [ordinaryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (real_lt_of_separated h.1 hl).trans_le (bernsteinMinE_le e hc ht)

/-- Ordinary side one: the certified rows already include the Gaussian lower term. -/
theorem ordinary₁ (e : Parameters) {m y tgt} (hy : (m,y) ∈ cells)
    (htgt : ordTgt1 m (ySignZ y) = some tgt) {c : ℕ → Fin 8 → ℝ}
    (hc : PowersHold (patchNegT1 m (ySignZ y) (negRows (buildT1T2 m y).1)) 20 c)
    {t l : ℝ} (ht : t ∈ Set.Icc 0 1) (hl : tgt.holds l) : l < bernValue e c 20 t := by
  have h := List.all_eq_true.mp signParts.2.1 (m,y) hy
  change ordinaryOk m y = true at h
  simp only [ordinaryOk, htgt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (real_lt_of_separated h.2 hl).trans_le (bernsteinMinE_le e hc ht)

/-- The four exceptional rows, uniformly on `[0,1]`. -/
theorem exceptional (e : Parameters) {i : ℕ} (hi : i < 4) {c : ℕ → Fin 8 → ℝ}
    (hc : PowersHold (excPoly i) 22 c) {t l : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hl : (excTgt i).holds l) : l < bernValue e c 22 t := by
  have h := List.all_eq_true.mp signParts.2.2 i (List.mem_range.mpr hi)
  exact (real_lt_of_separated (of_decide_eq_true h) hl).trans_le (bernsteinMinE_le e hc ht)

end Hyperu.Minorant.SignCertificate
