module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic

@[expose] public section

/-! # Schur elimination on a Banach tail

Here `L` is the finite-block inverse, and the signs are incorporated in `B`, `C`,
and `D`. No finiteness assumption is made on the tail space `W`. -/

namespace Hyperu.Minorant

section
variable {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

def schurFeedback (L : U →L[ℝ] U) (B : W →L[ℝ] U) (C : U →L[ℝ] W)
    (D : W →L[ℝ] W) : W →L[ℝ] W := D + C.comp (L.comp B)

omit [CompleteSpace W] in
lemma schurFeedback_norm (L : U →L[ℝ] U) (B : W →L[ℝ] U) (C : U →L[ℝ] W)
    (D : W →L[ℝ] W) :
    ‖schurFeedback L B C D‖ ≤ ‖D‖ + ‖C‖ * (‖L‖ * ‖B‖) := by
  refine (norm_add_le D _).trans (add_le_add_right ?_ _)
  exact (C.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (L.opNorm_comp_le B) (norm_nonneg C))

/-- Invert `1 - E` by its Neumann series. -/
theorem neumann_unique (E : W →L[ℝ] W) (hE : ‖E‖ < 1) (t : W) :
    ∃! w : W, w - E w = t := by
  let e := Units.oneSub E hE
  have hcoe : (↑e : W →L[ℝ] W) = 1 - E := rfl
  have left (w : W) : (↑e⁻¹ : W →L[ℝ] W) (w - E w) = w := by
    change (↑e⁻¹ : W →L[ℝ] W) ((1 - E : W →L[ℝ] W) w) = w
    rw [← hcoe]
    exact DFunLike.congr_fun e.inv_mul w
  have right (w : W) : (↑e : W →L[ℝ] W) ((↑e⁻¹ : W →L[ℝ] W) w) = w :=
    DFunLike.congr_fun e.mul_inv w
  exact ⟨(↑e⁻¹ : W →L[ℝ] W) t, right t, fun w hw => hw ▸ (left w).symm⟩

/-- The two block equations have a unique simultaneous solution. -/
theorem schur_unique (L : U →L[ℝ] U) (B : W →L[ℝ] U) (C : U →L[ℝ] W)
    (D : W →L[ℝ] W) (h : ‖D‖ + ‖C‖ * (‖L‖ * ‖B‖) < 1) (r : U) (s : W) :
    ∃! p : U × W, p.1 = L (r + B p.2) ∧ p.2 = s + C p.1 + D p.2 := by
  let E := schurFeedback L B C D
  have hE : ‖E‖ < 1 := (schurFeedback_norm L B C D).trans_lt h
  obtain ⟨w, hw, huniq⟩ := neumann_unique E hE (s + C (L r))
  have hEq (v : W) : v - E v = s + C (L r) ↔ v = s + C (L (r + B v)) + D v := by
    simp only [E, schurFeedback, add_apply, ContinuousLinearMap.comp_apply,
      map_add, sub_eq_iff_eq_add]
    abel_nf
  refine ⟨(L (r + B w), w), ⟨rfl, (hEq w).mp hw⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  change u = L (r + B v) at hu
  subst u
  have hvw := huniq v ((hEq v).mpr hv)
  subst v
  rfl

omit [CompleteSpace W] in
/-- Quantitative residual estimate for the same solve; the residual can be taken about
any approximate finite vector by linearity. -/
theorem schur_error (L : U →L[ℝ] U) (B : W →L[ℝ] U) (C : U →L[ℝ] W)
    (D : W →L[ℝ] W) {r u : U} {s w : W} (hu : u = L (r + B w))
    (hw : w = s + C u + D w) {N b β δ df ds : ℝ} (hN : ‖L‖ ≤ N)
    (hb : ‖B‖ ≤ b) (hβ : ‖C‖ ≤ β) (hδ : ‖D‖ ≤ δ)
    (hr : ‖r‖ ≤ df) (hs : ‖s‖ ≤ ds) (hg : δ + β * N * b < 1) :
    let e := (ds + β * N * df) / (1 - δ - β * N * b)
    ‖w‖ ≤ e ∧ ‖u‖ ≤ N * (df + b * e) := by
  have hN0 := (norm_nonneg L).trans hN
  have hb0 := (norm_nonneg B).trans hb
  have hβ0 := (norm_nonneg C).trans hβ
  have hu' : ‖u‖ ≤ N * (df + b * ‖w‖) := calc
    ‖u‖ = ‖L (r + B w)‖ := congrArg norm hu
    _ ≤ ‖L‖ * ‖r + B w‖ := L.le_opNorm _
    _ ≤ N * (df + b * ‖w‖) := by
      gcongr
      exact (norm_add_le _ _).trans (add_le_add hr ((B.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))))
  have hw' : ‖w‖ ≤ ds + β * ‖u‖ + δ * ‖w‖ := calc
    ‖w‖ = ‖s + C u + D w‖ := congrArg norm hw
    _ ≤ ‖s‖ + ‖C u‖ + ‖D w‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ _ := by
      exact add_le_add (add_le_add hs ((C.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hβ (norm_nonneg _)))) ((D.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hδ (norm_nonneg _)))
  have hw'' := hw'.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hu' hβ0) ds) (δ * ‖w‖))
  dsimp only
  have he : ‖w‖ ≤ (ds + β * N * df) / (1 - δ - β * N * b) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 - δ - β * N * b)).mpr
    linarith only [hw'']
  exact ⟨he, hu'.trans (by gcongr)⟩

end
end Hyperu.Minorant
