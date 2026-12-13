module

public import Hyperu.Minorant.Columns
public import Hyperu.Minorant.TrigEnc

@[expose] public section

/-!
# The tail variation `‖W‖`.

Each Fourier coefficient of `P` is enclosed by convolving the sine-square
factors. The slot bounds `variationC` and `variationD` are weighted sums of
those moduli, and their total mass is strictly less than `119`.
-/

open Complex Finset

namespace Hyperu.Minorant

namespace Enclosure

lemma quarter_small {m : ℕ} (hhi : (quarterAngle m 4 2).hi * 4 ≤ scale) :
    Real.pi * m / 576 ≤ 1 / 4 := by
  have hx := quarterAngle_holds m 4 2
  have hs : 0 < (scale : ℝ) := by exact_mod_cast scale_pos
  have hcast : ((quarterAngle m 4 2).hi : ℝ) * 4 ≤ scale := by exact_mod_cast hhi
  have hbound : ((quarterAngle m 4 2).hi : ℝ) / scale ≤ 1 / 4 := by
    rw [div_le_iff₀ hs]
    linarith
  exact hx.2.trans hbound

end Enclosure

open Enclosure

/-- Numerators `m` for which `π m / 36` is a phase `π a / 18` or its shift. -/
def wAngleList : List ℕ := [2, 6, 8, 14, 18, 20, 24, 26, 32]

set_option maxHeartbeats 0 in
theorem angles_ready : ∀ m ∈ wAngleList,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  intro m hm
  have : m = 2 ∨ m = 6 ∨ m = 8 ∨ m = 14 ∨ m = 18 ∨ m = 20 ∨ m = 24 ∨ m = 26 ∨ m = 32 := by
    simpa [wAngleList] using hm
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

def mem2 : 2 ∈ wAngleList := by decide
def mem6 : 6 ∈ wAngleList := by decide
def mem8 : 8 ∈ wAngleList := by decide
def mem14 : 14 ∈ wAngleList := by decide
def mem18 : 18 ∈ wAngleList := by decide
def mem20 : 20 ∈ wAngleList := by decide
def mem24 : 24 ∈ wAngleList := by decide
def mem26 : 26 ∈ wAngleList := by decide
def mem32 : 32 ∈ wAngleList := by decide

def ready2 := angles_ready 2 mem2
def ready6 := angles_ready 6 mem6
def ready8 := angles_ready 8 mem8
def ready14 := angles_ready 14 mem14
def ready18 := angles_ready 18 mem18
def ready20 := angles_ready 20 mem20
def ready24 := angles_ready 24 mem24
def ready26 := angles_ready 26 mem26
def ready32 := angles_ready 32 mem32

def zeroC : CEnclosure := ⟨ofInt 0, ofInt 0⟩

def oneC : CEnclosure := ⟨ofInt 1, ofInt 0⟩

lemma zeroC_holds : zeroC.holds 0 := by
  constructor
  · simpa [zeroC, Complex.zero_re] using ofInt_holds (0 : ℤ)
  · simpa [zeroC, Complex.zero_im] using ofInt_holds (0 : ℤ)

lemma oneC_holds : oneC.holds 1 := by
  constructor
  · simpa [oneC, Complex.one_re] using ofInt_holds (1 : ℤ)
  · simpa [oneC, Complex.one_im] using ofInt_holds (0 : ℤ)

lemma re_pos (a : ℕ) :
    (exp (I * Real.pi * (a : ℝ) / 18)).re = Real.cos (Real.pi * (a : ℝ) / 18) := by
  have harg : I * Real.pi * (a : ℝ) / 18 = ↑(Real.pi * (a : ℝ) / 18) * I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  simp

lemma im_pos (a : ℕ) :
    (exp (I * Real.pi * (a : ℝ) / 18)).im = Real.sin (Real.pi * (a : ℝ) / 18) := by
  have harg : I * Real.pi * (a : ℝ) / 18 = ↑(Real.pi * (a : ℝ) / 18) * I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  simp

lemma re_neg (a : ℕ) :
    (exp (-I * Real.pi * (a : ℝ) / 18)).re = Real.cos (Real.pi * (a : ℝ) / 18) := by
  have harg : -I * Real.pi * (a : ℝ) / 18 = ↑(-(Real.pi * (a : ℝ) / 18)) * I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Real.cos_neg]
  simp

lemma im_neg (a : ℕ) :
    (exp (-I * Real.pi * (a : ℝ) / 18)).im = -Real.sin (Real.pi * (a : ℝ) / 18) := by
  have harg : -I * Real.pi * (a : ℝ) / 18 = ↑(-(Real.pi * (a : ℝ) / 18)) * I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Real.sin_neg]
  simp

/-- `exp(∓ i π a / 18)` from sine and cosine of `π m / 36`, with `m = 2a`. -/
def pairDirect (m : ℕ) (hlo : 0 ≤ (quarterAngle m 4 2).lo) : CEnclosure × CEnclosure :=
  let sc := sinCosPi36 m 4 2 8 hlo
  (⟨sc.cosEnc, sc.sinEnc.neg⟩, ⟨sc.cosEnc, sc.sinEnc⟩)

/-- The same pair after the shift `π a / 18 = π + π b / 18`. -/
def pairShift (m : ℕ) (hlo : 0 ≤ (quarterAngle m 4 2).lo) : CEnclosure × CEnclosure :=
  let sc := sinCosPi36 m 4 2 8 hlo
  let cn := sc.cosEnc.neg
  (⟨cn, sc.sinEnc⟩, ⟨cn, sc.sinEnc.neg⟩)

lemma pairDirect_holds {m a : ℕ} (hlo : 0 ≤ (quarterAngle m 4 2).lo)
    (hhi : (quarterAngle m 4 2).hi * 4 ≤ scale) (hm : 0 < m)
    (hang : (m : ℝ) = 2 * (a : ℝ)) :
    (pairDirect m hlo).1.holds (exp (-I * Real.pi * (a : ℝ) / 18)) ∧
      (pairDirect m hlo).2.holds (exp (I * Real.pi * (a : ℝ) / 18)) := by
  have hx4 := quarter_small hhi
  have hsc := sinCosPi36_holds (k := 8) hlo hx4 hm
  have hangle : Real.pi * (m : ℝ) / 36 = Real.pi * (a : ℝ) / 18 := by
    rw [hang]
    ring
  have hcos := hsc.2
  have hsin := hsc.1
  rw [hangle] at hcos hsin
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [re_neg]
    simpa [pairDirect] using hcos
  · rw [im_neg]
    simpa [pairDirect] using neg_holds hsin
  · rw [re_pos]
    simpa [pairDirect] using hcos
  · rw [im_pos]
    simpa [pairDirect] using hsin

lemma pairShift_holds {m a b : ℕ} (hlo : 0 ≤ (quarterAngle m 4 2).lo)
    (hhi : (quarterAngle m 4 2).hi * 4 ≤ scale) (hm : 0 < m)
    (hb : a = 18 + b) (hang : (m : ℝ) = 2 * (b : ℝ)) :
    (pairShift m hlo).1.holds (exp (-I * Real.pi * (a : ℝ) / 18)) ∧
      (pairShift m hlo).2.holds (exp (I * Real.pi * (a : ℝ) / 18)) := by
  have hx4 := quarter_small hhi
  have hsc := sinCosPi36_holds (k := 8) hlo hx4 hm
  have hθ : Real.pi * (a : ℝ) / 18 = Real.pi + Real.pi * (b : ℝ) / 18 := by
    have ha : (a : ℝ) = 18 + b := by exact_mod_cast hb
    rw [ha]
    ring
  have hφ : Real.pi * (m : ℝ) / 36 = Real.pi * (b : ℝ) / 18 := by
    rw [hang]
    ring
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
    simpa [pairShift] using hcos
  · rw [im_neg, hsinθ, neg_neg]
    simpa [pairShift] using hsin
  · rw [re_pos, hcosθ]
    simpa [pairShift] using hcos
  · rw [im_pos, hsinθ]
    simpa [pairShift] using hsinNeg

/-- `(exp(-i π a / 18), exp(i π a / 18))` for every shell residue. -/
def expPair (a : ℕ) : CEnclosure × CEnclosure :=
  match a with
  | 0 => (oneC, oneC)
  | 1 => pairDirect 2 ready2.1
  | 3 => pairDirect 6 ready6.1
  | 4 => pairDirect 8 ready8.1
  | 7 => pairDirect 14 ready14.1
  | 9 => pairDirect 18 ready18.1
  | 12 => pairDirect 24 ready24.1
  | 13 => pairDirect 26 ready26.1
  | 16 => pairDirect 32 ready32.1
  | 19 => pairShift 2 ready2.1
  | 21 => pairShift 6 ready6.1
  | 25 => pairShift 14 ready14.1
  | 27 => pairShift 18 ready18.1
  | 28 => pairShift 20 ready20.1
  | 31 => pairShift 26 ready26.1
  | _ => (zeroC, zeroC)

lemma expPair_zero :
    (expPair 0).1.holds (exp (-I * Real.pi * ((0 : ℕ) : ℝ) / 18)) ∧
      (expPair 0).2.holds (exp (I * Real.pi * ((0 : ℕ) : ℝ) / 18)) := by
  have h0 : exp (-I * Real.pi * ((0 : ℕ) : ℝ) / 18) = 1 := by
    have : -I * Real.pi * ((0 : ℕ) : ℝ) / 18 = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  have h1 : exp (I * Real.pi * ((0 : ℕ) : ℝ) / 18) = 1 := by
    have : I * Real.pi * ((0 : ℕ) : ℝ) / 18 = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  simp [expPair, h0, h1]
  exact oneC_holds

lemma expPair_holds {a : ℕ} (ha : a ∈ residueList) :
    (expPair a).1.holds (exp (-I * Real.pi * (a : ℝ) / 18)) ∧
      (expPair a).2.holds (exp (I * Real.pi * (a : ℝ) / 18)) := by
  simp only [residueList, List.mem_cons] at ha
  rcases ha with rfl | ha
  · exact expPair_zero
  rcases ha with rfl | ha
  · exact pairDirect_holds ready2.1 ready2.2.1 ready2.2.2 (by norm_num)
  rcases ha with rfl | ha
  · exact pairDirect_holds ready6.1 ready6.2.1 ready6.2.2 (by norm_num)
  rcases ha with rfl | ha
  · exact pairDirect_holds ready8.1 ready8.2.1 ready8.2.2 (by norm_num)
  rcases ha with rfl | ha
  · exact pairDirect_holds ready14.1 ready14.2.1 ready14.2.2 (by norm_num)
  rcases ha with rfl | ha
  · exact pairDirect_holds ready18.1 ready18.2.1 ready18.2.2 (by norm_num)
  rcases ha with rfl | ha
  · exact pairDirect_holds ready24.1 ready24.2.1 ready24.2.2 (by norm_num)
  rcases ha with rfl | ha
  · exact pairDirect_holds ready26.1 ready26.2.1 ready26.2.2 (by norm_num)
  rcases ha with rfl | ha
  · exact pairDirect_holds ready32.1 ready32.2.1 ready32.2.2 (by norm_num)
  rcases ha with rfl | ha
  · exact pairShift_holds ready2.1 ready2.2.1 ready2.2.2 (b := 1) (by norm_num) (by norm_num)
  rcases ha with rfl | ha
  · exact pairShift_holds ready6.1 ready6.2.1 ready6.2.2 (b := 3) (by norm_num) (by norm_num)
  rcases ha with rfl | ha
  · exact pairShift_holds ready14.1 ready14.2.1 ready14.2.2 (b := 7) (by norm_num) (by norm_num)
  rcases ha with rfl | ha
  · exact pairShift_holds ready18.1 ready18.2.1 ready18.2.2 (b := 9) (by norm_num) (by norm_num)
  rcases ha with rfl | ha
  · exact pairShift_holds ready20.1 ready20.2.1 ready20.2.2 (b := 10) (by norm_num) (by norm_num)
  rcases ha with rfl | ha
  · exact pairShift_holds ready26.1 ready26.2.1 ready26.2.2 (b := 13) (by norm_num) (by norm_num)
  simp only [List.mem_nil_iff] at ha

/-- A frequency window on `-15, …, 15`, stored so each convolution is evaluated once. -/
abbrev Window := List CEnclosure

lemma toNat_lt {j : ℤ} (h : 0 ≤ j + 15 ∧ j + 15 < 31) : (j + 15).toNat < 31 := by
  have hcast := Int.toNat_of_nonneg h.1
  omega

def readW (w : Window) (j : ℤ) : CEnclosure :=
  if 0 ≤ j + 15 ∧ j + 15 < 31 then w.getD (j + 15).toNat zeroC else zeroC

def unitW : Window :=
  List.ofFn (fun i : Fin 31 => if i.val = 15 then oneC else zeroC)

def convWindow (em ep : CEnclosure) (w : Window) : Window :=
  List.ofFn (fun i : Fin 31 =>
    let j : ℤ := (i : ℤ) - 15
    ((readW w j).smul (ofInt 2)).sub
      (((readW w (j - 1)).mul em).add ((readW w (j + 1)).mul ep)))

def foldW : List ℕ → Window
  | [] => unitW
  | a :: as => convWindow (expPair a).1 (expPair a).2 (foldW as)

lemma getD_ofFn (f : Fin 31 → CEnclosure) (j : ℤ) (hj0 : -15 ≤ j) (hj1 : j ≤ 15) :
    (List.ofFn f).getD (j + 15).toNat zeroC =
      f ⟨(j + 15).toNat, toNat_lt (by constructor <;> omega)⟩ := by
  have hlt : (j + 15).toNat < 31 := toNat_lt (by constructor <;> omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hlt]

lemma read_in (w : Window) (j : ℤ) (hj0 : -15 ≤ j) (hj1 : j ≤ 15) :
    readW w j = w.getD (j + 15).toNat zeroC := by
  have h : 0 ≤ j + 15 ∧ j + 15 < 31 := by constructor <;> omega
  simp [readW, h]

lemma read_unit (j : ℤ) : (readW unitW j).holds (unitCoeff j) := by
  by_cases h : -15 ≤ j ∧ j ≤ 15
  · rw [read_in unitW j h.1 h.2, unitW, getD_ofFn _ j h.1 h.2]
    by_cases h0 : j = 0
    · subst h0
      have hidx : ((0 : ℤ) + 15).toNat = 15 := by decide
      simp [unitCoeff, hidx]
      exact oneC_holds
    · have hidx : (j + 15).toNat ≠ 15 := by
        intro h15
        have hcast := Int.toNat_of_nonneg (show 0 ≤ j + 15 by omega)
        have : j + 15 = 15 := by
          have hnat : ((j + 15).toNat : ℤ) = 15 := by exact_mod_cast h15
          rw [hcast] at hnat
          exact hnat
        omega
      simp [unitCoeff, hidx, h0]
      exact zeroC_holds
  · have hout : j < -15 ∨ 15 < j := by
      by_cases h1 : j < -15
      · exact Or.inl h1
      · refine Or.inr ?_
        have hle : -15 ≤ j := by omega
        have hgt : ¬ j ≤ 15 := by
          intro hj
          exact h ⟨hle, hj⟩
        omega
    have hread : readW unitW j = zeroC := by
      have hnot : ¬(0 ≤ j + 15 ∧ j + 15 < 31) := by
        intro hin
        rcases hout with hout | hout <;> omega
      simp [readW, hnot]
    rw [hread]
    have h0 : j ≠ 0 := by
      intro h0
      exact h ⟨by simp [h0], by simp [h0]⟩
    simp [unitCoeff, h0]
    exact zeroC_holds

lemma read_conv (em ep : CEnclosure) (w : Window) (j : ℤ) (hj0 : -15 ≤ j) (hj1 : j ≤ 15) :
    readW (convWindow em ep w) j =
      ((readW w j).smul (ofInt 2)).sub
        (((readW w (j - 1)).mul em).add ((readW w (j + 1)).mul ep)) := by
  rw [read_in (convWindow em ep w) j hj0 hj1, convWindow, getD_ofFn _ j hj0 hj1]
  have hfin : ((⟨(j + 15).toNat, toNat_lt (by constructor <;> omega)⟩ : Fin 31) : ℤ) = j + 15 := by
    change ((j + 15).toNat : ℤ) = j + 15
    exact Int.toNat_of_nonneg (by omega)
  have hsub : (j + 15) - 15 = j := by ring
  have hpred : (j + 15) - 15 - 1 = j - 1 := by ring
  have hsucc : (j + 15) - 15 + 1 = j + 1 := by ring
  simp only [hfin, hsub, hpred, hsucc]

lemma conv_step_holds (em ep : CEnclosure) (eNeg ePos : ℂ) (w : Window) (c : ℤ → ℂ)
    (hem : em.holds eNeg) (hep : ep.holds ePos)
    (hc : ∀ j, (readW w j).holds (c j)) (j : ℤ) (hj0 : -15 ≤ j) (hj1 : j ≤ 15) :
    (readW (convWindow em ep w) j).holds
      (((2 : ℝ) : ℂ) * c j - (c (j - 1) * eNeg + c (j + 1) * ePos)) := by
  rw [read_conv em ep w j hj0 hj1]
  refine CEnclosure.sub_holds ?_ (CEnclosure.add_holds ?_ ?_)
  · exact CEnclosure.smul_holds (ofInt_holds 2) (hc j)
  · exact CEnclosure.mul_holds (hc (j - 1)) hem
  · exact CEnclosure.mul_holds (hc (j + 1)) hep

lemma coeff_out {c : ℤ → ℂ} {N : ℕ} (hN : N ≤ 15) (hc : supported c N) {j : ℤ}
    (hj : j < -15 ∨ 15 < j) : c j = 0 := by
  apply hc
  by_contra hle
  push_neg at hle
  have hnat : j.natAbs ≤ 15 := by omega
  have habs : |j| ≤ 15 := by
    have hcast : (j.natAbs : ℤ) = |j| := by
      cases j with
      | ofNat n => simp
      | negSucc n =>
        simp only [Int.natAbs_negSucc, Int.negSucc_eq, abs_neg]
        rw [abs_of_nonneg (by exact_mod_cast (Nat.zero_le (n + 1) : 0 ≤ n + 1))]
        norm_cast
    exact_mod_cast hcast ▸ (by exact_mod_cast hnat : (j.natAbs : ℤ) ≤ 15)
  have hin : -15 ≤ j ∧ j ≤ 15 := abs_le.mp habs
  omega

lemma readW_out {w : Window} {j : ℤ} (hj : j < -15 ∨ 15 < j) : readW w j = zeroC := by
  have h : ¬(0 ≤ j + 15 ∧ j + 15 < 31) := by
    intro h
    rcases hj with hj | hj <;> omega
  simp [readW, h]

lemma foldW_holds (L : List ℕ) (hL : L.length ≤ 15) (hmem : ∀ a ∈ L, a ∈ residueList) :
    ∀ j, (readW (foldW L) j).holds (foldCoeff L j) := by
  induction L with
  | nil =>
    intro j
    simpa [foldW, foldCoeff] using read_unit j
  | cons a as ih =>
    intro j
    have htail : as.length ≤ 15 := by
      simp at hL
      omega
    have hc := ih htail (fun b hb => hmem b (List.mem_cons_of_mem a hb))
    by_cases hj : -15 ≤ j ∧ j ≤ 15
    · have hemp := expPair_holds (hmem a List.mem_cons_self)
      have hstep := conv_step_holds (expPair a).1 (expPair a).2
        (exp (-I * Real.pi * (a : ℝ) / 18)) (exp (I * Real.pi * (a : ℝ) / 18))
        (foldW as) (foldCoeff as) hemp.1 hemp.2 hc j hj.1 hj.2
      rw [foldW, foldCoeff, conv_factor]
      convert hstep using 1
      ring_nf
      simp
    · have hout : j < -15 ∨ 15 < j := by
        by_cases h1 : j < -15
        · exact Or.inl h1
        · refine Or.inr ?_
          have hle : -15 ≤ j := by omega
          have hgt : ¬ j ≤ 15 := by
            intro hj'
            exact hj ⟨hle, hj'⟩
          omega
      rw [readW_out hout]
      have hzero : foldCoeff (a :: as) j = 0 :=
        coeff_out hL (fold_supported (a :: as) hL) hout
      simpa [hzero] using zeroC_holds

/-- Modulus of the enclosed coefficient `P_ℓ`. -/
def absCoeff (ℓ : ℕ) : Enclosure :=
  (readW (foldW residueList) (ℓ : ℤ)).norm

lemma absCoeff_holds {ℓ : ℕ} (hℓ : ℓ ≤ 15) : (absCoeff ℓ).holds ‖minorantPCoeff ℓ‖ := by
  have h := foldW_holds residueList (by simp [residueList_length]) (fun _ ha => ha) (ℓ : ℤ)
  unfold absCoeff minorantPCoeff
  exact CEnclosure.norm_holds h

def weightEnc (k : ℕ) : Enclosure := ofRat (2 * (k : ℤ) + 1) 2 (by decide)

lemma weightEnc_holds (k : ℕ) : (weightEnc k).holds ((k : ℝ) + 1 / 2) := by
  have h := ofRat_holds (2 * (k : ℤ) + 1) 2 (by decide)
  have heq : ((2 * (k : ℤ) + 1 : ℤ) : ℝ) / 2 = (k : ℝ) + 1 / 2 := by
    push_cast
    ring
  rw [← heq]
  simpa [weightEnc] using h

def termC (j ℓ : ℕ) : Enclosure := (weightEnc (ℓ - j)).mul (absCoeff ℓ)

lemma termC_holds {j ℓ : ℕ} (hj : j ≤ ℓ) (hℓ : ℓ ≤ 15) :
    (termC j ℓ).holds ((((ℓ - j : ℕ) : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖) := by
  unfold termC
  exact mul_holds (weightEnc_holds (ℓ - j)) (absCoeff_holds hℓ)

def sumList (xs : List ℕ) (f : ℕ → Enclosure) : Enclosure :=
  xs.foldl (fun acc n => acc.add (f n)) (ofInt 0)

lemma foldl_holds (xs : List ℕ) (f : ℕ → Enclosure) (g : ℕ → ℝ) (acc : Enclosure) (s : ℝ)
    (hs : acc.holds s) (hf : ∀ n ∈ xs, (f n).holds (g n)) :
    (xs.foldl (fun acc n => acc.add (f n)) acc).holds (s + (xs.map g).sum) := by
  induction xs generalizing acc s with
  | nil =>
    simp
    exact hs
  | cons n xs ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact ih (acc.add (f n)) (s + g n) (add_holds hs (hf n List.mem_cons_self))
      (fun m hm => hf m (List.mem_cons_of_mem n hm))

lemma sumList_holds {xs : List ℕ} {f : ℕ → Enclosure} {g : ℕ → ℝ}
    (hf : ∀ n ∈ xs, (f n).holds (g n)) : (sumList xs f).holds ((xs.map g).sum) := by
  have hzero : (ofInt 0).holds (0 : ℝ) := by
    have h := ofInt_holds (0 : ℤ)
    rwa [show ((0 : ℤ) : ℝ) = (0 : ℝ) by norm_num] at h
  have h := foldl_holds xs f g (ofInt 0) 0 hzero hf
  simpa [sumList] using h

lemma sum_shift (s n : ℕ) (g : ℕ → ℝ) :
    g s + ∑ i ∈ Finset.range n, g (s + 1 + i) =
      ∑ i ∈ Finset.range n, g (s + i) + g (s + n) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h := ih s
    rw [← add_assoc, h]
    ring

lemma range'_sum (s n : ℕ) (g : ℕ → ℝ) :
    ((List.range' s n).map g).sum = ∑ i ∈ Finset.range n, g (s + i) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, sum_shift, Finset.sum_range_succ]

lemma sum_range_Icc {j k : ℕ} (hk : 0 < k) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range k, g (j + i) = ∑ n ∈ Finset.Icc j (j + k - 1), g n := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hk' : 0 < k := by omega
      rw [Finset.sum_range_succ, ih hk']
      have hend : j + (k + 1) - 1 = j + k := by omega
      rw [hend]
      have hI : Finset.Icc j (j + k) = insert (j + k) (Finset.Icc j (j + k - 1)) := by
        ext n
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot : j + k ∉ Finset.Icc j (j + k - 1) := by
        simp [Finset.mem_Icc]
        omega
      rw [hI, Finset.sum_insert hnot, add_comm]

def ells (j : ℕ) : List ℕ := List.range' j (16 - j)

def totalJs : List ℕ := List.range' 1 15

def innerC (j : ℕ) : Enclosure := sumList (ells j) (termC j)

def totalC : Enclosure := sumList totalJs innerC

lemma innerC_holds {j : ℕ} (hj : j ≤ 15) :
    (innerC j).holds (∑ ℓ ∈ Finset.Icc j 15,
      (((ℓ - j : ℕ) : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖) := by
  let g : ℕ → ℝ := fun ℓ => (((ℓ - j : ℕ) : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖
  have hlist := sumList_holds (xs := ells j) (f := termC j) (g := g) (fun ℓ hℓ => by
    have hmem : j ≤ ℓ ∧ ℓ < j + (16 - j) := by simpa [ells] using hℓ
    exact termC_holds (j := j) (ℓ := ℓ) hmem.1 (by omega))
  have hrange := range'_sum j (16 - j) g
  have hIcc := sum_range_Icc (j := j) (k := 16 - j) (by omega : 0 < 16 - j) g
  have hend : j + (16 - j) - 1 = 15 := by omega
  rw [innerC]
  rw [show ((ells j).map g).sum = ∑ ℓ ∈ Finset.Icc j 15, g ℓ by
    unfold ells
    rw [hrange, hIcc, hend]] at hlist
  exact hlist

lemma totalC_holds :
    totalC.holds (∑ j ∈ Finset.Icc 1 15, ∑ ℓ ∈ Finset.Icc j 15,
      (((ℓ - j : ℕ) : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖) := by
  let g : ℕ → ℝ := fun j => ∑ ℓ ∈ Finset.Icc j 15,
    (((ℓ - j : ℕ) : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖
  have hlist := sumList_holds (xs := totalJs) (f := innerC) (g := g) (fun j hj => by
    have hmem : 1 ≤ j ∧ j < 1 + 15 := by simpa [totalJs] using hj
    simpa [g] using innerC_holds (j := j) (by omega))
  have hrange := range'_sum 1 15 g
  have hIcc := sum_range_Icc (j := 1) (k := 15) (by omega : 0 < 15) g
  have hend : 1 + 15 - 1 = 15 := by omega
  rw [totalC]
  rw [show (totalJs.map g).sum = ∑ j ∈ Finset.Icc 1 15, g j by
    unfold totalJs
    rw [hrange, hIcc, hend]] at hlist
  exact hlist

lemma denom324 : 0 < (ofInt (324 : ℤ)).lo := by
  simpa [ofInt] using mul_pos (by decide : (0 : ℤ) < 324) scale_pos

lemma denom9 : 0 < (ofInt (9 : ℤ)).lo := by
  simpa [ofInt] using mul_pos (by decide : (0 : ℤ) < 9) scale_pos

def factorC : Enclosure :=
  ((ofInt 2).mul ((piEnclosure 4 2).mul (piEnclosure 4 2))).div (ofInt 324) (Or.inl denom324)

lemma factorC_holds : factorC.holds (2 * (Real.pi / 18) ^ 2) := by
  have hπ := piEnclosure_holds 4 2
  have hdiv := div_holds (Or.inl denom324) (mul_holds (ofInt_holds 2) (mul_holds hπ hπ))
    (ofInt_holds 324)
  have heq : 2 * (Real.pi * Real.pi) / 324 = 2 * (Real.pi / 18) ^ 2 := by ring
  unfold factorC
  rw [← heq]
  exact hdiv

def wC : Enclosure := factorC.mul totalC

lemma wC_holds :
    wC.holds (2 * (Real.pi / 18) ^ 2 * ∑ j ∈ Finset.Icc 1 15, ∑ ℓ ∈ Finset.Icc j 15,
      (((ℓ - j : ℕ) : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖) := by
  unfold wC
  exact mul_holds factorC_holds totalC_holds

def innerD (j : ℕ) : Enclosure := sumList (ells j) absCoeff

def totalD : Enclosure := sumList totalJs innerD

lemma innerD_holds {j : ℕ} (hj : j ≤ 15) :
    (innerD j).holds (∑ ℓ ∈ Finset.Icc j 15, ‖minorantPCoeff ℓ‖) := by
  let g : ℕ → ℝ := fun ℓ => ‖minorantPCoeff ℓ‖
  have hlist := sumList_holds (xs := ells j) (f := absCoeff) (g := g) (fun ℓ hℓ => by
    have hmem : j ≤ ℓ ∧ ℓ < j + (16 - j) := by simpa [ells] using hℓ
    exact absCoeff_holds (by omega))
  have hrange := range'_sum j (16 - j) g
  have hIcc := sum_range_Icc (j := j) (k := 16 - j) (by omega : 0 < 16 - j) g
  have hend : j + (16 - j) - 1 = 15 := by omega
  rw [innerD]
  rw [show ((ells j).map g).sum = ∑ ℓ ∈ Finset.Icc j 15, g ℓ by
    unfold ells
    rw [hrange, hIcc, hend]] at hlist
  exact hlist

lemma totalD_holds :
    totalD.holds (∑ j ∈ Finset.Icc 1 15, ∑ ℓ ∈ Finset.Icc j 15, ‖minorantPCoeff ℓ‖) := by
  let g : ℕ → ℝ := fun j => ∑ ℓ ∈ Finset.Icc j 15, ‖minorantPCoeff ℓ‖
  have hlist := sumList_holds (xs := totalJs) (f := innerD) (g := g) (fun j hj => by
    have hmem : 1 ≤ j ∧ j < 1 + 15 := by simpa [totalJs] using hj
    simpa [g] using innerD_holds (j := j) (by omega))
  have hrange := range'_sum 1 15 g
  have hIcc := sum_range_Icc (j := 1) (k := 15) (by omega : 0 < 15) g
  have hend : 1 + 15 - 1 = 15 := by omega
  rw [totalD]
  rw [show (totalJs.map g).sum = ∑ j ∈ Finset.Icc 1 15, g j by
    unfold totalJs
    rw [hrange, hIcc, hend]] at hlist
  exact hlist

def factorD : Enclosure := (piEnclosure 4 2).div (ofInt 9) (Or.inl denom9)

lemma factorD_holds : factorD.holds (2 * Real.pi / 18) := by
  have hπ := piEnclosure_holds 4 2
  have hdiv := div_holds (Or.inl denom9) hπ (ofInt_holds 9)
  have heq : Real.pi / 9 = 2 * Real.pi / 18 := by ring
  unfold factorD
  rw [← heq]
  exact hdiv

def wD : Enclosure := factorD.mul totalD

lemma wD_holds :
    wD.holds ((2 * Real.pi / 18) *
      ∑ j ∈ Finset.Icc 1 15, ∑ ℓ ∈ Finset.Icc j 15, ‖minorantPCoeff ℓ‖) := by
  unfold wD
  exact mul_holds factorD_holds totalD_holds

set_option maxHeartbeats 0 in
theorem wC_bound : wC.hi < 119 * scale := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem wD_bound : wD.hi < 119 * scale := by
  decide +kernel

lemma sub_nat (j ℓ : ℕ) (h : j ≤ ℓ) :
    ((ℓ : ℤ) - (j : ℤ) : ℝ) = ((ℓ - j : ℕ) : ℝ) := by
  have hZ : ((ℓ - j : ℕ) : ℤ) = (ℓ : ℤ) - (j : ℤ) := Nat.cast_sub h
  rw [← Int.cast_sub, ← hZ]
  norm_cast

lemma sum_Icc_toNat {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (a : ℤ) (b : ℤ), g k.toNat = ∑ n ∈ Finset.Icc a b, g n := by
  induction b generalizing a with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    by_cases h : a ≤ b
    · have hZ : Finset.Icc (a : ℤ) ((b + 1 : ℕ) : ℤ) =
          insert ((b + 1 : ℕ) : ℤ) (Finset.Icc (a : ℤ) (b : ℤ)) := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hN : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext n
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnotZ : ((b + 1 : ℕ) : ℤ) ∉ Finset.Icc (a : ℤ) (b : ℤ) := by
        simp [Finset.mem_Icc]
      have hnotN : b + 1 ∉ Finset.Icc a b := by
        simp [Finset.mem_Icc]
      rw [hZ, hN, Finset.sum_insert hnotZ, Finset.sum_insert hnotN, ih h]
      simp
    · have ha : a = b + 1 := by omega
      subst ha
      simp

lemma inner_cast (j : ℕ) (hj : j ≤ 15) :
    ∑ ℓ ∈ Finset.Icc (j : ℤ) 15, ((ℓ - (j : ℤ) : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖ =
      ∑ ℓ ∈ Finset.Icc j 15, (((ℓ - j : ℕ) : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖ := by
  have hcongr : ∑ ℓ ∈ Finset.Icc (j : ℤ) 15,
      ((ℓ - (j : ℤ) : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖ =
      ∑ ℓ ∈ Finset.Icc (j : ℤ) 15,
        (((ℓ.toNat - j : ℕ) : ℝ) + 1 / 2) * ‖minorantPCoeff (ℓ.toNat : ℤ)‖ := by
    refine Finset.sum_congr rfl ?_
    intro ℓ hℓ
    have hℓn : (j : ℤ) ≤ ℓ ∧ ℓ ≤ 15 := by simpa [Finset.mem_Icc] using hℓ
    have hnn : 0 ≤ ℓ := by omega
    have hcast : (ℓ.toNat : ℤ) = ℓ := Int.toNat_of_nonneg hnn
    have hle : j ≤ ℓ.toNat := by
      have : (j : ℤ) ≤ (ℓ.toNat : ℤ) := by
        rw [hcast]
        exact hℓn.1
      exact_mod_cast this
    have hsub := sub_nat j ℓ.toNat hle
    have hdiff : (ℓ - (j : ℤ) : ℝ) = ((ℓ.toNat - j : ℕ) : ℝ) := by
      rw [← hcast]
      exact hsub
    have hP : ‖minorantPCoeff ℓ‖ = ‖minorantPCoeff (ℓ.toNat : ℤ)‖ := by
      conv_lhs => rw [← hcast]
    rw [hdiff, hP]
  have h15 : (15 : ℤ) = ((15 : ℕ) : ℤ) := by norm_num
  rw [hcongr, h15]
  exact sum_Icc_toNat hj (fun n => (((n - j : ℕ) : ℝ) + 1 / 2) * ‖minorantPCoeff n‖)

lemma innerD_cast (j : ℕ) (hj : j ≤ 15) :
    ∑ ℓ ∈ Finset.Icc (j : ℤ) 15, ‖minorantPCoeff ℓ‖ =
      ∑ ℓ ∈ Finset.Icc j 15, ‖minorantPCoeff ℓ‖ := by
  have hcongr : ∑ ℓ ∈ Finset.Icc (j : ℤ) 15, ‖minorantPCoeff ℓ‖ =
      ∑ ℓ ∈ Finset.Icc (j : ℤ) 15, ‖minorantPCoeff (ℓ.toNat : ℤ)‖ := by
    refine Finset.sum_congr rfl ?_
    intro ℓ hℓ
    have hnn : 0 ≤ ℓ := by
      have hℓn : (j : ℤ) ≤ ℓ ∧ ℓ ≤ 15 := by simpa [Finset.mem_Icc] using hℓ
      omega
    have hP : ‖minorantPCoeff ℓ‖ = ‖minorantPCoeff (ℓ.toNat : ℤ)‖ := by
      conv_lhs => rw [← Int.toNat_of_nonneg hnn]
    exact hP
  have h15 : (15 : ℤ) = ((15 : ℕ) : ℤ) := by norm_num
  rw [hcongr, h15]
  exact sum_Icc_toNat hj (fun n => ‖minorantPCoeff n‖)

lemma variationC_sum_eq :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationC j =
      2 * (Real.pi / 18) ^ 2 * ∑ j ∈ Finset.Icc (1 : ℕ) (15 : ℕ), ∑ ℓ ∈ Finset.Icc j 15,
        (((ℓ - j : ℕ) : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖ := by
  have hpull : ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationC j =
      2 * (Real.pi / 18) ^ 2 * ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        ∑ ℓ ∈ Finset.Icc j 15, ((ℓ - j : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖ := by
    unfold variationC
    rw [← Finset.mul_sum]
  rw [hpull]
  refine congrArg (fun t => 2 * (Real.pi / 18) ^ 2 * t) ?_
  have hcongr : ∑ j ∈ Finset.Icc (1 : ℤ) 15,
      ∑ ℓ ∈ Finset.Icc j 15, ((ℓ - j : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖ =
      ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        ∑ ℓ ∈ Finset.Icc j.toNat 15,
          (((ℓ - j.toNat : ℕ) : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖ := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjn : (1 : ℤ) ≤ j ∧ j ≤ 15 := by simpa [Finset.mem_Icc] using hj
    have hnn : 0 ≤ j := by omega
    have hle : j.toNat ≤ 15 := by
      have : (j.toNat : ℤ) ≤ 15 := by
        rw [Int.toNat_of_nonneg hnn]
        exact hjn.2
      exact_mod_cast this
    have hcast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hnn
    have hIj : Finset.Icc j 15 = Finset.Icc (j.toNat : ℤ) 15 := by rw [hcast]
    have hfun : (fun ℓ : ℤ => ((ℓ - j : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖) =
        (fun ℓ : ℤ => ((ℓ - (j.toNat : ℤ) : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖) := by
      funext ℓ
      rw [hcast]
    rw [hIj, hfun, inner_cast j.toNat hle]
  have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := by norm_num
  have h15 : (15 : ℤ) = ((15 : ℕ) : ℤ) := by norm_num
  rw [hcongr, h1, h15]
  exact sum_Icc_toNat (by omega : (1 : ℕ) ≤ 15) (fun n => ∑ ℓ ∈ Finset.Icc n 15,
    (((ℓ - n : ℕ) : ℝ) + 1 / 2) * ‖minorantPCoeff ℓ‖)

lemma variationD_sum_eq :
    ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationD j =
      (2 * Real.pi / 18) * ∑ j ∈ Finset.Icc (1 : ℕ) (15 : ℕ),
        ∑ ℓ ∈ Finset.Icc j 15, ‖minorantPCoeff ℓ‖ := by
  have hpull : ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationD j =
      (2 * Real.pi / 18) * ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        ∑ ℓ ∈ Finset.Icc j 15, ‖minorantPCoeff ℓ‖ := by
    unfold variationD
    rw [← Finset.mul_sum]
  rw [hpull]
  refine congrArg (fun t => (2 * Real.pi / 18) * t) ?_
  have hcongr : ∑ j ∈ Finset.Icc (1 : ℤ) 15, ∑ ℓ ∈ Finset.Icc j 15, ‖minorantPCoeff ℓ‖ =
      ∑ j ∈ Finset.Icc (1 : ℤ) 15,
        ∑ ℓ ∈ Finset.Icc j.toNat 15, ‖minorantPCoeff ℓ‖ := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjn : (1 : ℤ) ≤ j ∧ j ≤ 15 := by simpa [Finset.mem_Icc] using hj
    have hnn : 0 ≤ j := by omega
    have hle : j.toNat ≤ 15 := by
      have : (j.toNat : ℤ) ≤ 15 := by
        rw [Int.toNat_of_nonneg hnn]
        exact hjn.2
      exact_mod_cast this
    have hcast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hnn
    have hIj : Finset.Icc j 15 = Finset.Icc (j.toNat : ℤ) 15 := by rw [hcast]
    rw [hIj, innerD_cast j.toNat hle]
  have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := by norm_num
  have h15 : (15 : ℤ) = ((15 : ℕ) : ℤ) := by norm_num
  rw [hcongr, h1, h15]
  exact sum_Icc_toNat (by omega : (1 : ℕ) ≤ 15)
    (fun n => ∑ ℓ ∈ Finset.Icc n 15, ‖minorantPCoeff ℓ‖)

/-- Mass of the tail variation, the maximum of the two folded columns. -/
noncomputable def minorantWNorm : ℝ :=
  max (∑ j ∈ Finset.Icc (1 : ℤ) 15, variationC j)
    (∑ j ∈ Finset.Icc (1 : ℤ) 15, variationD j)

theorem variationC_sum_lt : ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationC j < 119 := by
  rw [variationC_sum_eq]
  exact lt_of_hi_lt wC_holds wC_bound

theorem variationD_sum_lt : ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationD j < 119 := by
  rw [variationD_sum_eq]
  exact lt_of_hi_lt wD_holds wD_bound

theorem minorantWNorm_lt : minorantWNorm < 119 := by
  unfold minorantWNorm
  exact max_lt variationC_sum_lt variationD_sum_lt

/-- Constant weight `1` recovers the total variation majorant. -/
theorem spectralBracket_one_lt :
    spectralBracket (fun _ => (1 : ℝ)) < 119 := by
  unfold spectralBracket
  simp only [one_mul]
  exact max_lt variationC_sum_lt variationD_sum_lt

open scoped intervalIntegral

/-- Uniformly in the tail node, the cosine density has total variation less than 119. -/
theorem tailDensityC_total_lt (n : ℝ) :
    ∑ j ∈ Icc (1 : ℤ) 15,
        ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j n t‖ < 119 := by
  refine lt_of_le_of_lt ?_ variationC_sum_lt
  refine sum_le_sum ?_
  intro j _
  exact tailDensityC_variation j n

/-- Uniformly in the tail node, the cotangent density has total variation less than 119. -/
theorem tailDensityD_total_lt (n : ℝ) :
    ∑ j ∈ Icc (1 : ℤ) 15,
        ∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j n t‖ < 119 := by
  refine lt_of_le_of_lt ?_ variationD_sum_lt
  refine sum_le_sum ?_
  intro j _
  exact tailDensityD_variation j n

/-- Uniformly in the node, the discrete cosine masses sum to less than 119. -/
theorem columnCsc_sum_lt (n : ℝ) :
    ∑ j ∈ Icc (1 : ℤ) 15, ‖columnCsc j n‖ < 119 := by
  refine lt_of_le_of_lt ?_ variationC_sum_lt
  refine sum_le_sum ?_
  intro j hj
  have hj0 : j ∈ Finset.Icc (0 : ℤ) 15 := by
    exact Finset.mem_Icc.mpr ⟨le_trans (by norm_num : (0 : ℤ) ≤ 1) (Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2⟩
  exact columnCsc_norm_le_variation hj0 n

/-- Uniformly in the node, the discrete cotangent masses sum to less than 119. -/
theorem columnCot_sum_lt (n : ℝ) :
    ∑ j ∈ Icc (1 : ℤ) 15, ‖columnCot j n‖ < 119 := by
  refine lt_of_le_of_lt ?_ variationD_sum_lt
  refine sum_le_sum ?_
  intro j hj
  have hj0 : j ∈ Finset.Icc (0 : ℤ) 15 := by
    exact Finset.mem_Icc.mpr ⟨le_trans (by norm_num : (0 : ℤ) ≤ 1) (Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2⟩
  exact columnCot_norm_le_variation hj0 n

private lemma sum_range_Icc_zero_fifteen (f : ℤ → ℝ) :
    ∑ j ∈ Finset.range 16, f (j : ℤ) = ∑ j ∈ Finset.Icc (0 : ℤ) 15, f j := by
  refine Finset.sum_bij (fun j _ => (j : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Icc.mpr ⟨Nat.cast_nonneg _, by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩
  · intro a _ b _ h
    exact_mod_cast h
  · intro j hj
    refine ⟨j.toNat, ?_, ?_⟩
    · have hj0 : 0 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj15 : j ≤ 15 := (Finset.mem_Icc.mp hj).2
      have : j.toNat ≤ 15 := by
        have := Int.toNat_le_toNat hj15
        simpa [Int.toNat_of_nonneg (by norm_num : (0 : ℤ) ≤ 15)] using this
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le this)
    · exact Int.toNat_of_nonneg (Finset.mem_Icc.mp hj).1
  · intro j _
    rfl

/-- All sixteen discrete cosine atoms, including the origin, sit under the slot variations. -/
theorem columnCsc_sum_range_le (n : ℝ) :
    ∑ j ∈ Finset.range 16, ‖columnCsc (j : ℤ) n‖ ≤
      ∑ j ∈ Finset.Icc (0 : ℤ) 15, variationC j := by
  rw [sum_range_Icc_zero_fifteen fun j => ‖columnCsc j n‖]
  refine Finset.sum_le_sum fun j hj => columnCsc_norm_le_variation hj n

/-- All sixteen discrete cotangent atoms sit under the slot variations. -/
theorem columnCot_sum_range_le (n : ℝ) :
    ∑ j ∈ Finset.range 16, ‖columnCot (j : ℤ) n‖ ≤
      ∑ j ∈ Finset.Icc (0 : ℤ) 15, variationD j := by
  rw [sum_range_Icc_zero_fifteen fun j => ‖columnCot j n‖]
  refine Finset.sum_le_sum fun j hj => columnCot_norm_le_variation hj n

end Hyperu.Minorant
