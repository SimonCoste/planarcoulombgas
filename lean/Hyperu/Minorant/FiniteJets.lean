module

public import Hyperu.Minorant.SpectralInput
public import Hyperu.Minorant.CertDN

@[expose] public section

/-! # Own-side jets of the removable finite columns -/

namespace Hyperu.Minorant

private noncomputable def angleSlope (a : ℕ) (s : ℝ) :=
  2 * minorantKappa * (Real.cos (minorantKappa * (s-a)) / Real.sin (minorantKappa * (s-a)))

private lemma angle_deriv (a : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => minorantKappa * (t-a)) minorantKappa s := by
  simpa using (((hasDerivAt_id s).sub_const (a:ℝ)).const_mul minorantKappa)

private lemma sineFactor_deriv (a : ℕ) (s : ℝ) :
    HasDerivAt (sineFactor a) (sineFactor a s * angleSlope a s) s := by
  apply (((angle_deriv a s).sin.const_mul 2).pow 2).congr_deriv
  unfold sineFactor angleSlope
  by_cases h : Real.sin (minorantKappa * (s-a)) = 0
  · simp [h]
  · field_simp [h]
    ring

private lemma sineProd_deriv (S : Finset ℕ) (s : ℝ) :
    HasDerivAt (fun t => ∏ a ∈ S, sineFactor a t)
      ((∏ a ∈ S, sineFactor a s) * ∑ a ∈ S, angleSlope a s) s := by
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const s (1:ℝ)
  | @insert a S ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ((sineFactor_deriv a s).mul ih).congr_deriv (by ring)

private lemma sineProd_eq_Q {n : ℕ} (hn : n ∈ shellResidues) :
    (4 * minorantKappa ^ 2) * ∏ a ∈ shellResidues.erase n, sineFactor a n = minorantQN n := by
  rw [minorantQN_eq_factors hn]
  unfold sineFactor
  ring

private lemma slopes_eq_D (n : ℕ) :
    ∑ a ∈ shellResidues.erase n, angleSlope a n = minorantDN n := by
  unfold angleSlope minorantDN minorantKappa
  rw [← Finset.mul_sum]
  simp_rw [div_mul_eq_mul_div]
  ring

theorem finiteProfileColumn_value {n : ℕ} (hn : n ∈ shellResidues) (c d : ℝ) :
    finiteProfileColumn n c d n = minorantQN n * c := by
  rw [finiteProfileColumn, ← sineProd_eq_Q hn]
  simp
  ring

theorem finiteProfileColumn_jet {n : ℕ} (hn : n ∈ shellResidues) (c d : ℝ) :
    HasDerivAt (finiteProfileColumn n c d) (minorantQN n * (d + minorantDN n * c)) n := by
  have ha := angle_deriv n n
  apply ((hasDerivAt_const (n:ℝ) (c * (4 * minorantKappa ^ 2))).add
    ((ha.sin.const_mul (d * (4 * minorantKappa))).mul ha.cos)).mul
      (sineProd_deriv (shellResidues.erase n) n) |>.congr_deriv
  rw [slopes_eq_D, ← sineProd_eq_Q hn]
  simp
  ring

/-- Every other residue is a double zero, including the first derivative. -/
theorem finiteProfileColumn_other {n m : ℕ} (hm : m ∈ shellResidues) (hne : m ≠ n) (c d : ℝ) :
    finiteProfileColumn n c d m = 0 ∧ HasDerivAt (finiteProfileColumn n c d) 0 m := by
  have hz : ∏ a ∈ shellResidues.erase n, sineFactor a m = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hm⟩) (by simp [sineFactor])
  refine ⟨by simp [finiteProfileColumn, hz], ?_⟩
  have ha := angle_deriv n m
  apply ((hasDerivAt_const (m:ℝ) (c * (4 * minorantKappa ^ 2))).add
    ((ha.sin.const_mul (d * (4 * minorantKappa))).mul ha.cos)).mul
      (sineProd_deriv (shellResidues.erase n) m) |>.congr_deriv
  simp [hz]

theorem finiteProfileColumn_periodic (n : ℕ) (c d : ℝ) :
    Function.Periodic (finiteProfileColumn n c d) 36 := by
  intro s
  have h (a : ℕ) : minorantKappa * (s + 36 - a) = minorantKappa * (s-a) + Real.pi := by
    unfold minorantKappa
    ring
  have hf (a : ℕ) : sineFactor a (s+36) = sineFactor a s := by
    rw [sineFactor, sineFactor, h, Real.sin_add_pi]
    ring
  simp only [finiteProfileColumn, h, Real.sin_add_pi, Real.cos_add_pi, hf]
  ring

theorem finiteProfile_periodic (p : NodeList) : Function.Periodic (finiteProfile p) 36 := by
  intro s
  simp only [finiteProfile, finiteProfileColumn_periodic _ _ _ s]

/-- In the actual finite input, all columns except the central one drop out of
both jet coordinates. The input at zero is included in this cancellation. -/
theorem finiteProfile_jet (p : NodeList) (m : minorantNodes) :
    finiteProfile p m = minorantQN m * p.c m ∧
      HasDerivAt (finiteProfile p) (minorantQN m * (p.d m + minorantDN m * p.c m)) m := by
  classical
  have hr := minorantNodes_subset m.property
  have hm0 : m.val ≠ 0 := fun h =>
    (by decide : 0 ∉ minorantNodes) (h ▸ m.property)
  have hz := finiteProfileColumn_other hr hm0 minorantC0 0
  let d := minorantQN m * (p.d m + minorantDN m * p.c m)
  have hd (n : minorantNodes) : HasDerivAt (finiteProfileColumn n (p.c n) (p.d n))
      (if n = m then d else 0) m := by
    split_ifs with h
    · subst n
      exact finiteProfileColumn_jet hr _ _
    · exact (finiteProfileColumn_other hr (fun e => h (Subtype.ext e.symm)) _ _).2
  constructor
  · unfold finiteProfile
    rw [hz.1, zero_add, Finset.sum_eq_single m, finiteProfileColumn_value hr]
    · intro n _ h
      exact (finiteProfileColumn_other hr (fun e => h (Subtype.ext e.symm)) _ _).1
    · simp
  · have H := hz.2.add (HasDerivAt.fun_sum (u := Finset.univ) (fun n _ => hd n))
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_add] at H
    convert H using 1
    funext y
    simp [finiteProfile, Finset.univ_eq_attach]

/-- Translating by any number of periods preserves the value and the slope. -/
theorem finiteProfile_jet_copy (p : NodeList) (m : minorantNodes) (k : ℤ) :
    finiteProfile p ((m:ℝ) + k * 36) = minorantQN m * p.c m ∧
      HasDerivAt (finiteProfile p) (minorantQN m * (p.d m + minorantDN m * p.c m))
        ((m:ℝ) + k * 36) := by
  have h := finiteProfile_jet p m
  have per := (finiteProfile_periodic p).int_mul k
  refine ⟨(per _).trans h.1, ?_⟩
  have hg : HasDerivAt (fun s : ℝ => s-k*36) 1 ((m:ℝ)+k*36) :=
    (hasDerivAt_id _).sub_const _
  have hf : HasDerivAt (finiteProfile p) (minorantQN m * (p.d m + minorantDN m * p.c m))
      (((m:ℝ)+k*36)-k*36) := by
    rw [add_sub_cancel_right]
    exact h.2
  have hshift := hf.comp (h := fun s : ℝ => s-k*36) ((m:ℝ)+k*36) hg
  -- The base point of the composed map simplifies by translation.
  convert hshift using 1
  · funext x
    simpa only [Function.comp_apply, sub_add_cancel] using per (x-k*36)
  · ring

/-- Multiplication by `exp(-π v s)` shifts the slope by `-π v` times the value. -/
theorem damped_hasDerivAt {f : ℝ → ℝ} {s₀ f' v : ℝ} (hf : HasDerivAt f f' s₀) :
    HasDerivAt (fun s => Real.exp (-(Real.pi * v) * s) * f s)
      (Real.exp (-(Real.pi * v) * s₀) * (f' - Real.pi * v * f s₀)) s₀ := by
  have hlin : HasDerivAt (fun t : ℝ => -(Real.pi * v) * t) (-(Real.pi * v)) s₀ := by
    simpa [id] using (hasDerivAt_id s₀).const_mul (-(Real.pi * v))
  have hexp := (Real.hasDerivAt_exp (-(Real.pi * v) * s₀)).comp s₀ hlin
  exact (hexp.mul hf).congr_deriv (by simp [Function.comp_apply]; ring)

/-- A damped local column has jet `e^{-π v n} Q_n (c, d + (D_n - π v) c)`. -/
theorem finiteProfileColumn_damped_jet {n : ℕ} (hn : n ∈ shellResidues) (c d v : ℝ) :
    HasDerivAt (fun s => Real.exp (-(Real.pi * v) * s) * finiteProfileColumn n c d s)
      (Real.exp (-(Real.pi * v) * (n : ℝ)) * minorantQN n *
        (d + (minorantDN n - Real.pi * v) * c)) n := by
  have h := damped_hasDerivAt (finiteProfileColumn_jet hn c d) (v := v)
  rw [finiteProfileColumn_value hn c d] at h
  exact h.congr_deriv (by ring)

/-- The damped finite profile keeps only the central column, shifted by `-π v`. -/
theorem finiteProfile_damped_jet (p : NodeList) (m : minorantNodes) (v : ℝ) :
    HasDerivAt (fun s => Real.exp (-(Real.pi * v) * s) * finiteProfile p s)
      (Real.exp (-(Real.pi * v) * (m : ℝ)) * minorantQN m *
        (p.d m + (minorantDN m - Real.pi * v) * p.c m)) m := by
  have h := finiteProfile_jet p m
  have hd := damped_hasDerivAt h.2 (v := v)
  rw [h.1] at hd
  exact hd.congr_deriv (by ring)

end Hyperu.Minorant
