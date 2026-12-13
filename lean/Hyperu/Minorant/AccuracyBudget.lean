module

public import Hyperu.Minorant.CellComparison

@[expose] public section

/-! # Error budgets for the fourteen half-cells and the two exterior regions

Use the certified endpoints themselves in the analytic estimates. In particular
the middle region needs the constant-column entry `0.00122`: rounding it to
`0.002` before adding the errors would exceed the stated `0.0138` bound.
-/

open Hyperu.Minorant.Enclosure Set
noncomputable section
namespace Hyperu.Minorant.SignCertificate

def upper (I : Enclosure) : ℝ := (I.hi : ℝ) / scale
def lower (I : Enclosure) : ℝ := (I.lo : ℝ) / scale

private theorem separated {a b : Enclosure} (h : a.hi < b.lo) : upper a < lower b :=
  div_lt_div_of_pos_right (by exact_mod_cast h) (by exact_mod_cast scale_pos)

def threshold (i : ℕ) := sPts.getD i (ofInt 0)
def finiteCurv (i : ℕ) := upper (valL (threshold i))
def constCurv (i : ℕ) := upper (valC (threshold i))
def tailCurv (i : ℕ) := upper (valT (threshold i))

theorem curvature_bounds {i : ℕ} (hi : i < 5) :
    finiteCurv i < lower (lLim.getD i (ofInt 0)) ∧
    constCurv i < lower (cLim.getD i (ofInt 0)) ∧
    tailCurv i < lower (tLim.getD i (ofInt 0)) := by
  let r := (threshold i, lLim.getD i (ofInt 0), cLim.getD i (ofInt 0), tLim.getD i (ofInt 0))
  have hr : r ∈ curvStepsZip := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have h := List.all_eq_true.mp curv_ok r hr
  change curvAt _ _ _ _ = true at h
  simp only [curvAt,decide_eq_true_eq] at h
  exact ⟨separated h.1,separated h.2.1,separated h.2.2⟩

/-- Select `s₀ = 0,1,2` according to the leftmost point of the half-cell. -/
def cellStep (m : ℕ) (Y : Enclosure) : ℕ :=
  if m = 1 then if 0 < Y.lo then 1 else 0 else 2

def nodeBudget (i : ℕ) := finiteCurv i / 10^5 + 3 * tailCurv i / 10^9
def exteriorBudget (i : ℕ) := 3.01 * finiteCurv i + 3 * tailCurv i / 10^9 + 0.006 * constCurv i

theorem cell_budget_lt {m Y} (hrow : (m,Y) ∈ cells) :
    nodeBudget (cellStep m Y) + upper (trem m Y) < cellAccuracy m Y := by
  have hall : taylorCellsOk = true ∧ ordinaryCellsOk = true ∧ exceptionalOk = true := by
    simpa only [signOk,Bool.and_eq_true,and_assoc] using sign_ok
  have h := List.all_eq_true.mp hall.1 (m,Y) hrow
  change taylorOk m Y = true at h
  simp only [taylorOk,Bool.and_eq_true,decide_eq_true_eq] at h
  have ht := separated h.1
  by_cases hm : m = 1
  · subst m
    by_cases hY : 0 < Y.lo
    · obtain ⟨hl,_,hw⟩ := curvature_bounds (i := 1) (by decide)
      norm_num [cellAccuracy,accuracyEnc,cellStep,hY,nodeBudget,taylorLim,lower,lLim,tLim,ofInt,ofRat,scale]
        at ht hl hw ⊢
      linarith
    · obtain ⟨hl,_,hw⟩ := curvature_bounds (i := 0) (by decide)
      norm_num [cellAccuracy,accuracyEnc,cellStep,hY,nodeBudget,taylorLim,lower,lLim,tLim,ofInt,ofRat,scale]
        at ht hl hw ⊢
      linarith
  · obtain ⟨hl,_,hw⟩ := curvature_bounds (i := 2) (by decide)
    norm_num [cellAccuracy,accuracyEnc,cellStep,hm,nodeBudget,taylorLim,lower,lLim,tLim,ofInt,ofRat,scale]
      at ht hl hw ⊢
    linarith

theorem middle_budget_lt : exteriorBudget 3 < 0.0138 := by
  obtain ⟨hl,hc,hw⟩ := curvature_bounds (i := 3) (by decide)
  norm_num [lower,lLim,cLim,tLim,scale,ofInt,ofRat,exteriorBudget] at hl hc hw ⊢
  linarith

theorem far_budget_lt : exteriorBudget 4 < 0.000081 := by
  obtain ⟨hl,hc,hw⟩ := curvature_bounds (i := 4) (by decide)
  norm_num [lower,lLim,cLim,tLim,scale,ofInt,ofRat,exteriorBudget] at hl hc hw ⊢
  linarith

theorem defect_middle_of_budget {f : ℝ → ℝ} {t : ℝ}
    (ht : -2 * exteriorBudget 3 ≤ iteratedDeriv 2 f t) :
    -2 * 0.0138 ≤ iteratedDeriv 2 f t := by
  linarith [middle_budget_lt, ht]

theorem defect_far_of_budget {f : ℝ → ℝ} {t : ℝ}
    (ht : -2 * exteriorBudget 4 ≤ iteratedDeriv 2 f t) :
    -2 * 0.000081 ≤ iteratedDeriv 2 f t := by
  linarith [far_budget_lt, ht]

end Hyperu.Minorant.SignCertificate

namespace Hyperu.Minorant
open SignCertificate

/-- `qᵢ` are the untruncated comparator jets. The four finite errors are the
perturbation of the coefficient lists and the geometric Taylor tail, separately.
No numerical comparison with a sign margin is a premise. -/
theorem ProfileAccuracy.of_envelopes {α : ℝ} {hα : 1 ≤ α} {p : CoefficientPair}
    (finite : ∀ (m : ℕ) Y, (m,Y) ∈ cells → ∀ y, Y.holds y → ∀ t ∈ Icc 0 1, y*t ≠ 0 →
      ∃ T₁ T₂ q₁ q₂, CellPolynomials (gaussianParameters hα) (minorantZ α hα) m Y t T₁ T₂ ∧
        |jetQuot (J1 p) m (m+y*t) - q₁| ≤ nodeBudget (cellStep m Y) ∧
        |jetQuot (J2 p) m (m+y*t) - q₂| ≤ nodeBudget (cellStep m Y) ∧
        |q₁-T₁| ≤ upper (trem m Y) ∧ |q₂-T₂| ≤ upper (trem m Y))
    (exterior : ∀ i ∈ ({3,4} : Finset ℕ), ∀ s, (threshold i).holds s → ∀ t ∈ Ici s,
      -2 * exteriorBudget i ≤ iteratedDeriv 2 (lowerDefect p (minorantZ α hα)) t ∧
      -2 * exteriorBudget i ≤ iteratedDeriv 2 (upperDefect p) t) : ProfileAccuracy hα p := by
  refine ⟨?_,?_,?_⟩
  · intro m Y hrow y hy t ht hv
    obtain ⟨T₁,T₂,q₁,q₂,hp,h₁,h₂,h₃,h₄⟩ := finite m Y hrow y hy t ht hv
    have h := (cell_budget_lt hrow).le
    exact ⟨_,_,hp,(abs_sub_le _ q₁ _).trans ((add_le_add h₁ h₃).trans h),
      (abs_sub_le _ q₂ _).trans ((add_le_add h₂ h₄).trans h)⟩
  · intro t ht
    obtain ⟨h₁,h₂⟩ := exterior 3 (by decide) 14.5
      (by norm_num [threshold,sPts,holds,ofRat,scale]) t ht.1
    constructor <;> linarith only [h₁,h₂,middle_budget_lt]
  · intro t ht
    obtain ⟨h₁,h₂⟩ := exterior 4 (by decide) 23
      (by norm_num [threshold,sPts,holds,ofInt,scale]) t ht
    constructor <;> linarith only [h₁,h₂,far_budget_lt]

/-- Profile accuracy from the cell envelopes and the two exterior curvature budgets. -/
theorem ProfileAccuracy.of_region_curvature {α : ℝ} {hα : 1 ≤ α} {p : CoefficientPair}
    (finite : ∀ (m : ℕ) Y, (m,Y) ∈ cells → ∀ y, Y.holds y → ∀ t ∈ Icc 0 1, y*t ≠ 0 →
      ∃ T₁ T₂ q₁ q₂, CellPolynomials (gaussianParameters hα) (minorantZ α hα) m Y t T₁ T₂ ∧
        |jetQuot (J1 p) m (m+y*t) - q₁| ≤ nodeBudget (cellStep m Y) ∧
        |jetQuot (J2 p) m (m+y*t) - q₂| ≤ nodeBudget (cellStep m Y) ∧
        |q₁-T₁| ≤ upper (trem m Y) ∧ |q₂-T₂| ≤ upper (trem m Y))
    (middle : ∀ t ∈ Icc 14.5 23,
      -2 * exteriorBudget 3 ≤ iteratedDeriv 2 (lowerDefect p (minorantZ α hα)) t ∧
      -2 * exteriorBudget 3 ≤ iteratedDeriv 2 (upperDefect p) t)
    (far : ∀ t ∈ Ici 23,
      -2 * exteriorBudget 4 ≤ iteratedDeriv 2 (lowerDefect p (minorantZ α hα)) t ∧
      -2 * exteriorBudget 4 ≤ iteratedDeriv 2 (upperDefect p) t) : ProfileAccuracy hα p := by
  refine ⟨?_, ?_, ?_⟩
  · intro m Y hrow y hy t ht hv
    obtain ⟨T₁,T₂,q₁,q₂,hp,h₁,h₂,h₃,h₄⟩ := finite m Y hrow y hy t ht hv
    have h := (cell_budget_lt hrow).le
    exact ⟨_,_,hp,(abs_sub_le _ q₁ _).trans ((add_le_add h₁ h₃).trans h),
      (abs_sub_le _ q₂ _).trans ((add_le_add h₂ h₄).trans h)⟩
  · intro t ht
    obtain ⟨h₁,h₂⟩ := middle t ht
    exact ⟨defect_middle_of_budget h₁, defect_middle_of_budget h₂⟩
  · intro t ht
    obtain ⟨h₁,h₂⟩ := far t ht
    exact ⟨defect_far_of_budget h₁, defect_far_of_budget h₂⟩

end Hyperu.Minorant
