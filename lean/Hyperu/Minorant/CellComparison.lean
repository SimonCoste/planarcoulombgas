module

public import Hyperu.Minorant.SignsGlobal

@[expose] public section

/-! # From enclosed Taylor coefficients to the analytic half-cell comparison

The inputs below are coefficient enclosures and the accuracy estimates
(appB-acc). The inequalities between the Gaussian and the Taylor polynomials
are conclusions, including on the exceptional cell. -/

open Set Hyperu.Minorant.Enclosure
namespace Hyperu.Minorant
namespace SignCertificate

noncomputable section

def CellValue (rows : List (List Enclosure)) (d : ℕ) (e : Parameters) (t x : ℝ) : Prop :=
  ∃ c : ℕ → Fin 8 → ℝ, PowersHold rows d c ∧
    ∑ r ∈ Finset.range (d+1), t^r * rowValue e (c r) = x

private lemma CellValue.bern {rows d e t x} (h : CellValue rows d e t x) :
    ∃ c, PowersHold rows d c ∧ bernValue e c d t = x := by
  obtain ⟨c,hc,hx⟩ := h
  exact ⟨c,hc,(bernValue_eq_power e c d t).trans hx⟩

def accuracyEnc (m : ℕ) (Y : Enclosure) : Enclosure :=
  if m = 1 then
    if 0 < Y.lo then ofRat 3 1000 (by decide) else ofRat 18 1000 (by decide)
  else ofRat 16 100000 (by decide)

def cellAccuracy (m : ℕ) (Y : Enclosure) : ℝ := ((accuracyEnc m Y).hi : ℝ) / scale

def ordinaryFloor (z : ℝ) (m : ℕ) : ℝ :=
  if m = 1 then minorantQN 1 / (2*Z)
  else if m = 3 then 0.8 * minorantQN 1 * Real.exp ((1-3)/z) else 0

def exceptionalRow (v A D : ℝ) : ℕ → ℝ
  | 0 => minorantQN 1 + v*A
  | 1 => minorantQN 1*(v+Z)+(2*(v^2+2*Z*v)*A+v^2*D)/3
  | 2 => minorantQN 1*(v+2*Z)+((v^2+4*Z*v+6*Z^2)*A+2*(v^2+2*Z*v)*D)/3
  | _ => minorantQN 1*(v+3*Z)+(v^2+4*Z*v+6*Z^2)*D

private def rowCheck (m : ℕ) (Y : Enclosure) : Bool :=
  decide ((accuracyEnc m Y).hi ≤ (ordTgt2 m (ySignZ Y)).lo) &&
    match ordTgt1 m (ySignZ Y) with
    | none => decide (m = 1 ∧ Y.lo = scale ∧ Y.hi = scale)
    | some tgt => decide ((accuracyEnc m Y).hi ≤ tgt.lo ∧
        (m = 1 → Y.hi ≤ 0) ∧ (m = 3 → 2 * Y.hi ≤ scale))

private lemma rowsCheck : cells.all (fun r => rowCheck r.1 r.2) = true := by decide

private lemma lo_holds (I : Enclosure) : I.holds ((I.lo : ℝ) / scale) :=
  ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast I.lo_le_hi) (by exact_mod_cast scale_pos.le)⟩

private lemma accuracy_le {m : ℕ} {Y tgt : Enclosure} (h : (accuracyEnc m Y).hi ≤ tgt.lo) :
    cellAccuracy m Y ≤ (tgt.lo : ℝ)/scale :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by exact_mod_cast scale_pos.le)

/-- No target inequality is assumed: only the power coefficients represented by
the arithmetic rows and the exact exceptional affine dependence. -/
structure CellPolynomials (e : Parameters) (z : ℝ) (m : ℕ) (Y : Enclosure) (t T₁ T₂ : ℝ) : Prop where
  side₂ : CellValue (buildT1T2 m Y).2 20 e t T₂
  side₁ : match ordTgt1 m (ySignZ Y) with
    | some _ => CellValue (patchNegT1 m (ySignZ Y) (negRows (buildT1T2 m Y).1)) 20 e t
        (ordinaryFloor z m - T₁)
    | none => ∃ A D, -T₁ = (1-z/Z)*A+(z/Z)*D ∧
        ∀ i < 4, CellValue (excPoly i) 22 e t (exceptionalRow t A D i)

theorem cell_margins {z : ℝ} (hz : 0 < z) (hzZ : z ≤ Z) {m Y} (hrow : (m,Y) ∈ cells)
    {e : Parameters} {y t T₁ T₂ : ℝ} (hy : Y.holds y) (ht : t ∈ Icc 0 1)
    (hv : y*t ≠ 0) (hpol : CellPolynomials e z m Y t T₁ T₂) :
    ∃ g, g ≤ jetQuot (minorantGz z) m (m+y*t) ∧
      cellAccuracy m Y ≤ g-T₁ ∧ cellAccuracy m Y ≤ T₂ := by
  have htable := List.all_eq_true.mp rowsCheck (m,Y) hrow
  change rowCheck m Y = true at htable
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at htable
  obtain ⟨c,hc,heval⟩ := hpol.side₂.bern
  have h₂ := (accuracy_le htable.1).trans (ordinary₂ e hrow hc ht (lo_holds _)).le
  rw [heval] at h₂
  have h₁ := hpol.side₁
  cases hcase : ordTgt1 m (ySignZ Y) with
  | some tgt =>
    simp only [hcase, decide_eq_true_eq] at htable h₁
    obtain ⟨c,hc,heval⟩ := h₁.bern
    have h₁' := (accuracy_le htable.2.1).trans (ordinary₁ e hrow hcase hc ht (lo_holds _)).le
    refine ⟨ordinaryFloor z m, ?_, heval ▸ h₁', h₂⟩
    by_cases hm : m = 1
    · subst m
      have hY : (Y.hi : ℝ) ≤ 0 := by exact_mod_cast htable.2.2.1 rfl
      have hy' := (hy.2.trans (div_nonpos_of_nonpos_of_nonneg hY (by exact_mod_cast scale_pos.le)))
      simpa [ordinaryFloor] using gaussian_floor_one_left hz hzZ
        (lt_of_le_of_ne (mul_nonpos_of_nonpos_of_nonneg hy' ht.1) hv)
    by_cases hm' : m = 3
    · subst m
      have hY : (2 : ℝ) * Y.hi ≤ scale := by exact_mod_cast htable.2.2.2 rfl
      have hy' : y ≤ 1/2 := hy.2.trans ((div_le_iff₀ (by exact_mod_cast scale_pos)).mpr (by linarith))
      have hv' : y*t ≤ 1/2 := (mul_le_mul_of_nonneg_right hy' ht.1).trans (by linarith [ht.2])
      simpa [ordinaryFloor] using gaussian_floor_three hz hzZ hv hv'
    simpa [ordinaryFloor,hm,hm'] using gauss_jetQuot_nonneg (m := (m : ℝ)) (v := y*t) hz
  | none =>
    simp only [hcase, decide_eq_true_eq] at htable h₁
    obtain ⟨hm,hlo,hhi⟩ := htable.2
    subst m
    obtain ⟨A,D,hT,hex⟩ := h₁
    have hs : (scale : ℝ) ≠ 0 := by exact_mod_cast scale_pos.ne'
    have hy' : y=1 := by
      rcases hy with ⟨hl,hu⟩
      rw [hlo,div_self hs] at hl
      rw [hhi,div_self hs] at hu
      exact le_antisymm hu hl
    subst y
    simp only [one_mul, Nat.cast_one] at hv ⊢
    have hg := deletedJet_gauss_of_pos (m := 1) minorantQN_one_pos hz (lt_of_le_of_ne ht.1 hv.symm)
    simp only [sub_self,zero_div,Real.exp_zero,mul_one] at hg
    have gbound := hg.trans_eq (gauss_jetQuot_eq hz hv).symm
    have ex (i : ℕ) (hi : i < 4) (l : ℝ) (hl : (excTgt i).holds l) :
        l ≤ exceptionalRow t A D i := by
      obtain ⟨c,hc,hv⟩ := (hex i hi).bern
      exact (exceptional e hi hc ht hl).le.trans_eq hv
    have h := exceptional_gaussian_comparison (Q := minorantQN 1) (A := A) (D := D) hz hzZ ht
      (ex 0 (by decide) 0.046 (by norm_num [excTgt, holds, ofRat, scale]))
      (ex 1 (by decide) 0.056 (by norm_num [excTgt, holds, ofRat, scale]))
      (ex 2 (by decide) 0.024 (by norm_num [excTgt, holds, ofRat, scale]))
      (ex 3 (by decide) 0.027 (by norm_num [excTgt, holds, ofRat, scale]))
    have hε : cellAccuracy 1 Y = 0.003 := by
      norm_num [cellAccuracy,accuracyEnc,hlo, scale, ofRat]
    refine ⟨_, gbound, ?_, h₂⟩
    rw [hε]
    rw [show 6*z^2+4*z*t+t^2 = t^2+4*z*t+6*z^2 by ring,
      show 3*z+t = t+3*z by ring]
    linarith only [h,hT]

end
end SignCertificate

/-- This interface asks for wave/Taylor accuracy and coefficient enclosures,
not any pointwise comparison between a profile and its target. -/
structure ProfileAccuracy {α : ℝ} (hα : 1 ≤ α) (p : CoefficientPair) : Prop where
  finite : ∀ (m : ℕ) Y, (m,Y) ∈ cells → ∀ y, Y.holds y → ∀ t ∈ Icc 0 1, y*t ≠ 0 →
    ∃ T₁ T₂, SignCertificate.CellPolynomials (SignCertificate.gaussianParameters hα)
      (minorantZ α hα) m Y t T₁ T₂ ∧
      |jetQuot (J1 p) m (m+y*t) - T₁| ≤ SignCertificate.cellAccuracy m Y ∧
      |jetQuot (J2 p) m (m+y*t) - T₂| ≤ SignCertificate.cellAccuracy m Y
  middle : ∀ t ∈ Icc 14.5 23,
    -2 * 0.0138 ≤ iteratedDeriv 2 (lowerDefect p (minorantZ α hα)) t ∧
    -2 * 0.0138 ≤ iteratedDeriv 2 (upperDefect p) t
  far : ∀ t ∈ Ici 23,
    -2 * 0.000081 ≤ iteratedDeriv 2 (lowerDefect p (minorantZ α hα)) t ∧
    -2 * 0.000081 ≤ iteratedDeriv 2 (upperDefect p) t

theorem ProfileAccuracy.regionEstimates {α : ℝ} {hα : 1 ≤ α} {p : CoefficientPair}
    (h : ProfileAccuracy hα p) : RegionEstimates p (minorantZ α hα) := by
  refine ⟨?_,h.middle,h.far⟩
  intro m Y hrow y hy t ht
  dsimp only
  intro hs
  have hv : y*t ≠ 0 := fun hzero => hs (by rw [hzero, add_zero])
  obtain ⟨T₁,T₂,hpol,h₁,h₂⟩ := h.finite m Y hrow y hy t ht hv
  obtain ⟨g,hg,hG,hT⟩ := SignCertificate.cell_margins (minorantZ_pos hα)
    (SignCertificate.gaussian_z_lt hα).le hrow hy ht hv hpol
  exact ⟨g,T₁,T₂,_,hg,h₁,h₂,hG,hT⟩

end Hyperu.Minorant
