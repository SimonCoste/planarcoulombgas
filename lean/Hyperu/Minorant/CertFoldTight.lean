module

public import Hyperu.Minorant.CertQD
public import Hyperu.Minorant.FourierP

@[expose] public section

/-!
# Soundness of the tight coefficient window (`foldTight` / `coeffList`).

Mirrors `foldW_holds` and `expPair_holds` in `CertW`, with `expPairT` and
`sinCosPi36` at Machin precision `30 / 8`.
-/

open Complex
open Hyperu.Minorant.Enclosure

namespace Hyperu.Minorant

lemma quarterTight_le {m : ℕ} (hhi : (quarterAngle m 30 8).hi * 4 ≤ scale) :
    Real.pi * m / 576 ≤ 1 / 4 := by
  have hx := quarterAngle_holds m 30 8
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hcast : ((quarterAngle m 30 8).hi : ℝ) * 4 ≤ scale := by exact_mod_cast hhi
  have hbound : ((quarterAngle m 30 8).hi : ℝ) / scale ≤ 1 / 4 := by
    rw [div_le_iff₀ hs]
    linarith
  exact hx.2.trans hbound

def memT2 : 2 ∈ tightAngles := by decide
def memT6 : 6 ∈ tightAngles := by decide
def memT8 : 8 ∈ tightAngles := by decide
def memT14 : 14 ∈ tightAngles := by decide
def memT18 : 18 ∈ tightAngles := by decide
def memT20 : 20 ∈ tightAngles := by decide
def memT24 : 24 ∈ tightAngles := by decide
def memT26 : 26 ∈ tightAngles := by decide
def memT32 : 32 ∈ tightAngles := by decide

lemma pairDirectT_holds {m a : ℕ} (hm : m ∈ tightAngles) (hang : (m : ℝ) = 2 * (a : ℝ)) :
    (pairDirectT m hm).1.holds (exp (-I * Real.pi * (a : ℝ) / 18)) ∧
      (pairDirectT m hm).2.holds (exp (I * Real.pi * (a : ℝ) / 18)) := by
  have hready := tightReady m hm
  have hx4 := quarterTight_le hready.2
  have hmpos : 0 < m := tightAngles_pos m hm
  have hsc := sinCosPi36_holds (k5 := 30) (k239 := 8) (k := 8) hready.1 hx4 hmpos
  have hangle : Real.pi * (m : ℝ) / 36 = Real.pi * (a : ℝ) / 18 := by rw [hang]; ring
  have hcos := hsc.2
  have hsin := hsc.1
  rw [hangle] at hcos hsin
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [re_neg]
    simpa [pairDirectT] using hcos
  · rw [im_neg]
    simpa [pairDirectT] using neg_holds hsin
  · rw [re_pos]
    simpa [pairDirectT] using hcos
  · rw [im_pos]
    simpa [pairDirectT] using hsin

lemma pairShiftT_holds {m a b : ℕ} (hm : m ∈ tightAngles) (hb : a = 18 + b)
    (hang : (m : ℝ) = 2 * (b : ℝ)) :
    (pairShiftT m hm).1.holds (exp (-I * Real.pi * (a : ℝ) / 18)) ∧
      (pairShiftT m hm).2.holds (exp (I * Real.pi * (a : ℝ) / 18)) := by
  have hready := tightReady m hm
  have hx4 := quarterTight_le hready.2
  have hmpos : 0 < m := tightAngles_pos m hm
  have hsc := sinCosPi36_holds (k5 := 30) (k239 := 8) (k := 8) hready.1 hx4 hmpos
  have hθ : Real.pi * (a : ℝ) / 18 = Real.pi + Real.pi * (b : ℝ) / 18 := by
    rw [show (a : ℝ) = 18 + b from by exact_mod_cast hb]; ring
  have hφ : Real.pi * (m : ℝ) / 36 = Real.pi * (b : ℝ) / 18 := by rw [hang]; ring
  have hcosθ : Real.cos (Real.pi * (a : ℝ) / 18) =
      -Real.cos (Real.pi * (b : ℝ) / 18) := by
    rw [hθ, add_comm, Real.cos_add_pi]
  have hsinθ : Real.sin (Real.pi * (a : ℝ) / 18) =
      -Real.sin (Real.pi * (b : ℝ) / 18) := by
    rw [hθ, add_comm, Real.sin_add_pi]
  have hcos := neg_holds hsc.2
  have hsin := hsc.1
  have hsinNeg := neg_holds hsc.1
  rw [hφ] at hcos hsin hsinNeg
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [re_neg, hcosθ]
    simpa [pairShiftT] using hcos
  · rw [im_neg, hsinθ, neg_neg]
    simpa [pairShiftT] using hsin
  · rw [re_pos, hcosθ]
    simpa [pairShiftT] using hcos
  · rw [im_pos, hsinθ]
    simpa [pairShiftT] using hsinNeg

lemma expPairT_zero :
    (expPairT 0).1.holds (exp (-I * Real.pi * ((0 : ℕ) : ℝ) / 18)) ∧
      (expPairT 0).2.holds (exp (I * Real.pi * ((0 : ℕ) : ℝ) / 18)) := by
  have h0 : exp (-I * Real.pi * ((0 : ℕ) : ℝ) / 18) = 1 := by
    have : -I * Real.pi * ((0 : ℕ) : ℝ) / 18 = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  have h1 : exp (I * Real.pi * ((0 : ℕ) : ℝ) / 18) = 1 := by
    have : I * Real.pi * ((0 : ℕ) : ℝ) / 18 = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  simp [expPairT, h0, h1]
  exact oneC_holds

lemma expPairT_holds {a : ℕ} (ha : a ∈ residueList) :
    (expPairT a).1.holds (exp (-I * Real.pi * (a : ℝ) / 18)) ∧
      (expPairT a).2.holds (exp (I * Real.pi * (a : ℝ) / 18)) := by
  simp only [residueList, List.mem_cons] at ha
  rcases ha with rfl | ha
  · exact expPairT_zero
  rcases ha with rfl | ha
  · exact pairDirectT_holds memT2 (by norm_num)
  rcases ha with rfl | ha
  · exact pairDirectT_holds memT6 (by norm_num)
  rcases ha with rfl | ha
  · exact pairDirectT_holds memT8 (by norm_num)
  rcases ha with rfl | ha
  · exact pairDirectT_holds memT14 (by norm_num)
  rcases ha with rfl | ha
  · exact pairDirectT_holds memT18 (by norm_num)
  rcases ha with rfl | ha
  · exact pairDirectT_holds memT24 (by norm_num)
  rcases ha with rfl | ha
  · exact pairDirectT_holds memT26 (by norm_num)
  rcases ha with rfl | ha
  · exact pairDirectT_holds memT32 (by norm_num)
  rcases ha with rfl | ha
  · exact pairShiftT_holds memT2 (b := 1) (by decide) (by norm_num)
  rcases ha with rfl | ha
  · exact pairShiftT_holds memT6 (b := 3) (by decide) (by norm_num)
  rcases ha with rfl | ha
  · exact pairShiftT_holds memT14 (b := 7) (by decide) (by norm_num)
  rcases ha with rfl | ha
  · exact pairShiftT_holds memT18 (b := 9) (by decide) (by norm_num)
  rcases ha with rfl | ha
  · exact pairShiftT_holds memT20 (b := 10) (by decide) (by norm_num)
  rcases ha with rfl | ha
  · exact pairShiftT_holds memT26 (b := 13) (by decide) (by norm_num)
  simp only [List.mem_nil_iff] at ha

lemma foldTight_holds (L : List ℕ) (hL : L.length ≤ 15) (hmem : ∀ a ∈ L, a ∈ residueList) :
    ∀ j, (readW (foldTight L) j).holds (foldCoeff L j) := by
  induction L with
  | nil =>
    intro j
    simpa [foldTight, foldCoeff] using read_unit j
  | cons a as ih =>
    intro j
    have htail : as.length ≤ 15 := by simp at hL; omega
    have hc := ih htail (fun b hb => hmem b (List.mem_cons_of_mem a hb))
    by_cases hj : -15 ≤ j ∧ j ≤ 15
    · have hemp := expPairT_holds (hmem a List.mem_cons_self)
      have hstep := conv_step_holds (expPairT a).1 (expPairT a).2
        (exp (-I * Real.pi * (a : ℝ) / 18)) (exp (I * Real.pi * (a : ℝ) / 18))
        (foldTight as) (foldCoeff as) hemp.1 hemp.2 hc j hj.1 hj.2
      rw [foldTight, foldCoeff, conv_factor]
      convert hstep using 1
      ring_nf
      simp
    · have hout : j < -15 ∨ 15 < j := by
        by_cases h1 : j < -15
        · exact Or.inl h1
        · refine Or.inr ?_
          have hle : -15 ≤ j := by omega
          have hgt : ¬ j ≤ 15 := fun hj' => hj ⟨hle, hj'⟩
          omega
      rw [readW_out hout]
      have hzero := coeff_out hL (fold_supported (a :: as) hL) hout
      simpa [hzero] using zeroC_holds

lemma getD_ofFn_fin16 {α} (f : Fin 16 → α) (d : α) (j : Fin 16) :
    (List.ofFn f).getD j.val d = f j := by
  fin_cases j <;> rfl

lemma coeffList_getD (j : Fin 16) :
    coeffList.getD j.val zeroC = readW (foldTight residueList) (j : ℤ) := by
  dsimp [coeffList]
  rw [getD_ofFn_fin16 (fun i => readW (foldTight residueList) (i.val : ℤ)) zeroC j]

theorem coeffList_holds (j : Fin 16) :
    (coeffList.getD j.val zeroC).holds (minorantPCoeff (j.val : ℤ)) := by
  have hlen : residueList.length ≤ 15 := by rw [residueList_length]
  have hfold := foldTight_holds residueList hlen (fun a ha => ha) (j : ℤ)
  have hread := (coeffList_getD j).symm ▸ hfold
  simpa [minorantPCoeff, Fin.val_eq_val] using hread

private lemma phase_re (m : ℕ) :
    (exp (I * (Real.pi * (m : ℝ) / 36))).re = Real.cos (Real.pi * (m : ℝ) / 36) := by
  have harg : I * (Real.pi * (m : ℝ) / 36) = ↑(Real.pi * (m : ℝ) / 36) * I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  simp

private lemma phase_im (m : ℕ) :
    (exp (I * (Real.pi * (m : ℝ) / 36))).im = Real.sin (Real.pi * (m : ℝ) / 36) := by
  have harg : I * (Real.pi * (m : ℝ) / 36) = ↑(Real.pi * (m : ℝ) / 36) * I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  simp

/-- The tight phase `e^{i π m / 36}` used by the `Q_n` and `D_n` sums. -/
theorem phase_holds (m : ℕ) :
    (phase m).holds (exp (I * (Real.pi * (m : ℝ) / 36))) := by
  unfold phase cosSinTight
  by_cases h : 0 < angleBase m
  · rw [dite_eq_left h]
    have hready := baseReady (angleBase m) (angleBase_mem m h)
    have hx4 := quarterTight_le (m := angleBase m) hready.2
    have hsc := sinCosPi36_holds (k5 := 30) (k239 := 8) (k := 8) hready.1 hx4 h
    by_cases hneg : angleFlip m
    · rw [ite_eq_left hneg]
      constructor
      · rw [phase_re]
        simpa [cos_angleBase m] using hsc.2
      · rw [phase_im]
        have hsin := neg_holds hsc.1
        have hgoal := sin_angleBase m
        simp only [hneg, ite_true] at hgoal
        simpa [hgoal] using hsin
    · rw [ite_eq_right hneg]
      constructor
      · rw [phase_re]
        simpa [cos_angleBase m] using hsc.2
      · rw [phase_im]
        have hgoal := sin_angleBase m
        simp only [hneg, ite_false, one_mul] at hgoal
        simpa [hgoal] using hsc.1
  · rw [dite_eq_right h]
    have hzero : angleBase m = 0 := by omega
    constructor
    · rw [phase_re]
      have hcos : Real.cos (Real.pi * (m : ℝ) / 36) = 1 := by
        rw [cos_angleBase, hzero]
        simp
      simpa [hcos] using ofInt_holds (1 : ℤ)
    · rw [phase_im]
      have hsin : Real.sin (Real.pi * (m : ℝ) / 36) = 0 := by
        rw [sin_angleBase, hzero]
        simp
      simpa [hsin] using ofInt_holds (0 : ℤ)

end Hyperu.Minorant