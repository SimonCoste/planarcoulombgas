module

public import Hyperu.Minorant.DeletedJet
public import Hyperu.Minorant.Transcendental

@[expose] public section

/-! # The geometric Taylor bound for one damped Fourier wave

After deleting the value and slope, the degree-twenty polynomial contains
terms through degree twenty-two of the exponential. The geometric ratio of
the remaining terms is at most `|v| ‖w‖ / 24`.
-/

open Finset Hyperu.Minorant.Enclosure
noncomputable section
namespace Hyperu.Minorant

theorem exp_geometric_remainder (x : ℂ) (n : ℕ) (hr : ‖x‖ / (n+1) < 1) :
    ‖Complex.exp x - ∑ j ∈ range n, x^j / j.factorial‖ ≤
      expTerm ‖x‖ n / (1 - ‖x‖/(n+1)) := by
  have hr₀ : 0 ≤ ‖x‖ / (n+1) := by positivity
  have hs : Summable (expTerm ‖x‖) := Real.summable_pow_div_factorial _
  have hg := (summable_geometric_of_lt_one hr₀ hr).mul_left (expTerm ‖x‖ n)
  have h := (hs.comp_injective (add_left_injective n)).tsum_le_tsum
    (fun k => by simpa only [Function.comp_apply, Nat.add_comm k n] using
      expTerm_le_geometric (norm_nonneg x) n k) hg
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr, ← div_eq_mul_inv] at h
  apply (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum x n).trans
  change Real.exp ‖x‖ - ∑ j ∈ range n, expTerm ‖x‖ j ≤ _
  rw [exp_eq_series, ← hs.sum_add_tsum_nat_add n, add_comm, add_sub_cancel_right]
  exact h

def waveReal (a w : ℂ) (s : ℝ) : ℝ := (a * Complex.exp (w*s)).re

def waveJetPoly (a w : ℂ) (m v : ℝ) : ℝ :=
  (a * Complex.exp (w*m) * w^2 *
    ∑ r ∈ range 21, (w*v)^r / (r+2).factorial).re

private lemma waveSlope (a w : ℂ) (s : ℝ) :
    HasDerivAt (waveReal a w) (a * Complex.exp (w*s) * w).re s := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul w).cexp.const_mul a
  unfold waveReal
  simpa only [waveReal,Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one,mul_assoc,
    Function.comp_def,Complex.reCLM_apply] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h

private lemma splitTaylor (x : ℂ) :
    ∑ j ∈ range 23, x^j / j.factorial =
      1 + x + x^2 * ∑ r ∈ range 21, x^r / (r+2).factorial := by
  rw [show 23 = 2+21 by decide, sum_range_add, Finset.mul_sum]
  congr 1
  · simp [sum_range_succ]
  · apply sum_congr rfl
    intro r _
    rw [Nat.add_comm 2 r, pow_add]
    ring

private lemma waveJet_residual (a w : ℂ) (m v : ℝ) :
    v^2 * (jetQuot (waveReal a w) m (m+v) - waveJetPoly a w m v) =
      (a * Complex.exp (w*m) *
        (Complex.exp (w*v) - ∑ j ∈ range 23, (w*v)^j / j.factorial)).re := by
  have h := jetQuot_identity (waveReal a w) m (m+v)
  rw [add_sub_cancel_left, (waveSlope a w m).deriv] at h
  rw [mul_sub, h, waveReal, waveReal, Complex.ofReal_add, mul_add, Complex.exp_add, splitTaylor]
  unfold waveJetPoly
  generalize Complex.exp (w*(m:ℂ)) = b
  generalize Complex.exp (w*(v:ℂ)) = c
  generalize (∑ r ∈ range 21, (w*(v:ℂ))^r / (r+2).factorial) = d
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The actual real divided jet of a single wave, with its degree-20
polynomial and first-omitted-term bound. The multiplier can be complex. -/
theorem abs_waveJet_sub_poly (a w : ℂ) (m v : ℝ) (hv : v ≠ 0)
    (hr : |v| * ‖w‖ / 24 < 1) :
    |jetQuot (waveReal a w) m (m+v) - waveJetPoly a w m v| ≤
      ‖a‖ * Real.exp (w.re*m) * ‖w‖^2 * (|v| * ‖w‖)^21 /
        ((Nat.factorial 23 : ℝ) * (1 - |v| * ‖w‖/24)) := by
  let x := w*(v:ℂ)
  have hx : ‖x‖ = |v| * ‖w‖ := by simp [x,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  have h24 : ((23 : ℕ) : ℝ) + 1 = 24 := by norm_num
  have h := exp_geometric_remainder x 23 (by simpa only [hx,h24] using hr)
  rw [hx,h24] at h
  let E := a * Complex.exp (w*m)
  have hE : ‖E‖ = ‖a‖ * Real.exp (w.re*m) := by
    simp [E,Complex.norm_exp,Complex.mul_re]
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hv)
  calc
    v^2 * |jetQuot (waveReal a w) m (m+v) - waveJetPoly a w m v| =
        |(E * (Complex.exp x - ∑ j ∈ range 23, x^j / j.factorial)).re| := by
            rw [← abs_of_nonneg (sq_nonneg v), ← abs_mul, waveJet_residual]
    _ ≤ ‖E * (Complex.exp x - ∑ j ∈ range 23, x^j / j.factorial)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖E‖ * (expTerm (|v| * ‖w‖) 23 / (1 - |v| * ‖w‖/24)) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg E)
    _ = _ := by
      rw [hE,expTerm,show (|v| * ‖w‖)^23 = (|v| * ‖w‖)^21 * (v^2 * ‖w‖^2) by
        rw [← sq_abs v, ← mul_pow]; exact pow_add _ 21 2]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

/-- The finite comparator can contain both the direct and the transformed
waves. Individual complex multipliers need not be real or have matching signs. -/
theorem abs_waveSumJet_sub_poly {ι : Type*} (S : Finset ι) (a w : ι → ℂ) (m v : ℝ)
    (hv : v ≠ 0) (hr : ∀ i ∈ S, |v| * ‖w i‖ / 24 < 1) :
    |jetQuot (fun s => ∑ i ∈ S, waveReal (a i) (w i) s) m (m+v) -
        ∑ i ∈ S, waveJetPoly (a i) (w i) m v| ≤
      ∑ i ∈ S, ‖a i‖ * Real.exp ((w i).re*m) * ‖w i‖^2 * (|v| * ‖w i‖)^21 /
        ((Nat.factorial 23 : ℝ) * (1 - |v| * ‖w i‖/24)) := by
  have hlin : jetQuot (fun s => ∑ i ∈ S, waveReal (a i) (w i) s) m (m+v) =
      ∑ i ∈ S, jetQuot (waveReal (a i) (w i)) m (m+v) := by
    unfold jetQuot
    rw [(HasDerivAt.fun_sum (u := S) (fun i _ => waveSlope (a i) (w i) m)).deriv]
    simp_rw [(waveSlope _ _ _).deriv]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  rw [hlin, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum (fun i hi => abs_waveJet_sub_poly _ _ _ _ hv (hr i hi)))

end Hyperu.Minorant
