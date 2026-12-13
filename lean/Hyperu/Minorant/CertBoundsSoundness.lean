module

public import Hyperu.Minorant.CertRSoundness
public import Hyperu.Minorant.CertCurv
public import Hyperu.Minorant.AccuracyBudget

@[expose] public section

/-!
# Soundness of `CertJet`, `CertOmitted`, and `CertCurv`.

Connects the interval-arithmetic certificates in `CertJet`, `CertOmitted`, and `CertCurv`
to the exact real analytic envelopes needed for `JetBlocks.Bounds` and `ProfileAccuracy`:
1. Extended-range `expEnc_holds_10` (up to `2¹⁰ = 1024`, using the `else 12` branch of `findHalves`).
2. Full 5-tuple `envParams` soundness (`ell, da, db, Ea, Eb`).
3. Periodic tail `jetRow` soundness over `minorantTail` (`psiTM`, `psiTW`, `psiTV`).
4. Omitted-target `ℓ¹` envelopes (`omF < 8.1e-8`, `omT < 9.2e-29`) for all `α ≥ 1`.
5. Curvature envelopes (`valL`, `valC`, `valT`) at `s₀ ∈ {0, 1, 2, 14.5, 23}`.
-/

open Hyperu.Minorant.Enclosure
open scoped BigOperators

namespace Hyperu.Minorant

/-! ### 0. Extended-range `expEnc_holds_10` (up to `2¹⁰ = 1024`) -/

private lemma findHalves_four_mul_le_10 (m : ℕ) (hm : m ≤ scale.natAbs * 2 ^ 10) :
    4 * m ≤ scale.natAbs * 2 ^ findHalves m := by
  set s := scale.natAbs
  have hs : findHalves m =
      if m ≤ s then 2
      else if m ≤ s * 2 ^ 2 then 4
      else if m ≤ s * 2 ^ 4 then 6
      else if m ≤ s * 2 ^ 6 then 8
      else if m ≤ s * 2 ^ 8 then 10
      else 12 := by
    simp [findHalves, s]
  rw [hs]
  by_cases h1 : m ≤ s
  · simp only [h1, ↓reduceIte]; calc 4 * m ≤ 4 * s := Nat.mul_le_mul_left _ h1
      _ = s * 2 ^ 2 := by ring
  · by_cases h2 : m ≤ s * 2 ^ 2
    · simp only [h1, h2, ↓reduceIte]; calc 4 * m ≤ 4 * (s * 2 ^ 2) := Nat.mul_le_mul_left _ h2
        _ = s * 2 ^ 4 := by ring
    · by_cases h3 : m ≤ s * 2 ^ 4
      · simp only [h1, h2, h3, ↓reduceIte]; calc 4 * m ≤ 4 * (s * 2 ^ 4) := Nat.mul_le_mul_left _ h3
          _ = s * 2 ^ 6 := by ring
      · by_cases h4 : m ≤ s * 2 ^ 6
        · simp only [h1, h2, h3, h4, ↓reduceIte]; calc 4 * m ≤ 4 * (s * 2 ^ 6) := Nat.mul_le_mul_left _ h4
            _ = s * 2 ^ 8 := by ring
        · by_cases h5 : m ≤ s * 2 ^ 8
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; calc 4 * m ≤ 4 * (s * 2 ^ 8) := Nat.mul_le_mul_left _ h5
              _ = s * 2 ^ 10 := by ring
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            calc 4 * m ≤ 4 * (s * 2 ^ 10) := Nat.mul_le_mul_left _ (by simpa [s] using hm)
              _ = s * 2 ^ 12 := by ring

private lemma findHalves_bound_10 (m : ℕ) (hm : m ≤ scale.natAbs * 2 ^ 10) :
    (m : ℝ) / scale / (2 : ℝ) ^ findHalves m ≤ 1 / 4 := by
  have hpos : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hs : (scale.natAbs : ℝ) = (scale : ℝ) := by
    have h : ((scale.natAbs : ℤ) : ℝ) = (scale : ℝ) := by
      exact_mod_cast Int.natAbs_of_nonneg scale_pos.le
    simpa using h
  have hint := findHalves_four_mul_le_10 m hm
  have hcast : (4 : ℝ) * (m : ℝ) ≤ (scale : ℝ) * (2 : ℝ) ^ findHalves m := by
    have h' : ((4 * m : ℕ) : ℝ) ≤ ((scale.natAbs * 2 ^ findHalves m : ℕ) : ℝ) :=
      Nat.cast_le.mpr hint
    simpa [hs, Nat.cast_mul, Nat.cast_pow] using h'
  have hmain : (m : ℝ) / scale ≤ (2 : ℝ) ^ findHalves m / 4 := by
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
    linarith [hcast]
  calc (m : ℝ) / scale / (2 : ℝ) ^ findHalves m
    _ ≤ ((2 : ℝ) ^ findHalves m / 4) / (2 : ℝ) ^ findHalves m :=
        div_le_div_of_nonneg_right hmain (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    _ = 1 / 4 := by field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma expPoint_nonneg_holds_10 {p : ℤ} (hp0 : 0 ≤ p)
    (hp : p.natAbs ≤ scale.natAbs * 2 ^ 10) :
    (expPoint p).holds (Real.exp ((p : ℝ) / scale)) := by
  unfold expPoint
  simp only [hp0, ↓reduceIte]
  set I := ofRat p scale scale_pos
  set h := findHalves p.natAbs
  have hI : I.holds ((p : ℝ) / scale) := ofRat_holds p scale scale_pos
  have hIlo : 0 ≤ I.lo := Int.ediv_nonneg (mul_nonneg hp0 scale_pos.le) scale_pos.le
  have hlo : 0 ≤ (halved I h).lo := div_lo_nonneg hIlo (ofInt_pow_two_pos h)
  have hx0 : 0 ≤ (p : ℝ) / scale :=
    div_nonneg (by exact_mod_cast hp0) (by exact_mod_cast scale_pos.le)
  have hx4 : ((p : ℝ) / scale) / (2 : ℝ) ^ h ≤ 1 / 4 := by
    have hpR : (p : ℝ) = (p.natAbs : ℝ) := by
      have : ((p.natAbs : ℤ) : ℝ) = (p : ℝ) := by rw [Int.natAbs_of_nonneg hp0]
      simpa using this.symm
    rw [hpR]
    exact findHalves_bound_10 p.natAbs hp
  rw [dite_eq_left hlo]
  have hhalved := halved_holds hI h
  have hsmall := expSmall_holds hlo hhalved
    (div_nonneg hx0 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) h)) hx4 20
  have hpow := expPow2_holds hsmall h
  have hcancel : (2 : ℝ) ^ h * (((p : ℝ) / scale) / (2 : ℝ) ^ h) = (p : ℝ) / scale := by
    field_simp [pow_ne_zero h (by norm_num : (2 : ℝ) ≠ 0)]
  simpa [hcancel] using hpow

/-- `expPoint` for arbitrary `p : ℤ` with `|p| ≤ 2¹⁰ * scale`. -/
theorem expPoint_holds_10 {p : ℤ} (hp : p.natAbs ≤ scale.natAbs * 2 ^ 10) :
    (expPoint p).holds (Real.exp ((p : ℝ) / scale)) := by
  by_cases hp0 : 0 ≤ p
  · exact expPoint_nonneg_holds_10 hp0 hp
  · have hneg0 : 0 ≤ -p := by omega
    unfold expPoint
    simp only [hp0, ↓reduceIte]
    set I := ofRat p scale scale_pos
    set h := findHalves p.natAbs
    have hI : I.holds ((p : ℝ) / scale) := ofRat_holds p scale scale_pos
    have hIn : I.neg.holds (-((p : ℝ) / scale)) := neg_holds hI
    have hIn_lo : 0 ≤ I.neg.lo := by
      dsimp only [I, Enclosure.neg, ofRat]
      rw [neg_neg]
      exact Int.ediv_nonneg (by nlinarith [scale_pos]) scale_pos.le
    have hlo : 0 ≤ (halved I.neg h).lo := div_lo_nonneg hIn_lo (ofInt_pow_two_pos h)
    rw [dite_eq_left hlo]
    have hx0 : 0 ≤ -((p : ℝ) / scale) := by
      have : (p : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hp0)
      have : (p : ℝ) / scale ≤ 0 := div_nonpos_of_nonpos_of_nonneg this (by exact_mod_cast scale_pos.le)
      linarith
    have hx4 : (-((p : ℝ) / scale)) / (2 : ℝ) ^ h ≤ 1 / 4 := by
      have hpR : -(p : ℝ) = (p.natAbs : ℝ) := by
        have h1 : (-p : ℤ) = (p.natAbs : ℤ) := by omega
        have h2 : ((-p : ℤ) : ℝ) = ((p.natAbs : ℤ) : ℝ) := congrArg Int.cast h1
        simpa using h2
      rw [← neg_div, hpR]
      exact findHalves_bound_10 p.natAbs hp
    have hhalved := halved_holds hIn h
    have hsmall := expSmall_holds hlo hhalved
      (div_nonneg hx0 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) h)) hx4 20
    have hpow := expPow2_holds hsmall h
    have hcancel : (2 : ℝ) ^ h * ((-((p : ℝ) / scale)) / (2 : ℝ) ^ h) = -((p : ℝ) / scale) := by
      field_simp [pow_ne_zero h (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hcancel] at hpow
    have hge1 : scale ≤ (expSmall (halved I.neg h) hlo 20).lo := by
      unfold expSmall
      have h1 : scale ≤ (expPartial (halved I.neg h) 20).lo := by
        have hbase_eq : scale ≤ ((ofInt 1).div (ofInt 1) (Or.inl (by simpa [ofInt] using scale_pos))).lo := by
          decide +kernel
        have hgen : ∀ N, scale ≤ (expPartial (halved I.neg h) (N + 1)).lo := by
          intro N
          induction N with
          | zero =>
            simpa [expPartial, expTermEnc, mulPow, ofInt, Enclosure.add] using hbase_eq
          | succ k ih =>
            unfold expPartial
            have hterm : 0 ≤ (expTermEnc (halved I.neg h) (k + 1)).lo := by
              unfold expTermEnc
              have hpow' : ∀ m, 0 ≤ (mulPow (halved I.neg h) m).lo := by
                intro m
                induction m with
                | zero => simpa [mulPow, ofInt] using scale_pos.le
                | succ r ihr => unfold mulPow; exact mul_lo_nonneg ihr hlo
              exact div_lo_nonneg (hpow' (k + 1)) (by
                have hf : (0 : ℤ) < (Nat.factorial (k + 1) : ℤ) := by
                  exact_mod_cast Nat.factorial_pos (k + 1)
                simpa [ofInt] using mul_pos hf scale_pos)
            simp only [Enclosure.add]; omega
        exact hgen 19
      change scale ≤ (expPartial (halved I.neg h) 20).lo + 0
      omega
    have hpow_ge : ∀ n, scale ≤ (expPow2 (expSmall (halved I.neg h) hlo 20) n).lo := by
      intro n
      induction n with
      | zero => exact hge1
      | succ k ih =>
        unfold expPow2
        exact mul_lo_ge_of_ge_scale ih ih
    have he_pos : 0 < (expPow2 (expSmall (halved I.neg h) hlo 20) h).lo :=
      lt_of_lt_of_le scale_pos (hpow_ge h)
    rw [dite_eq_left he_pos]
    have hinv := invPos_holds he_pos hpow
    rwa [Real.exp_neg, inv_inv] at hinv
where
  mul_lo_ge_of_ge_scale {a b : Enclosure} (ha : scale ≤ a.lo) (hb : scale ≤ b.lo) :
      scale ≤ (a.mul b).lo := by
    have ha0 : 0 ≤ a.lo := le_trans scale_pos.le ha
    have hb0 : 0 ≤ b.lo := le_trans scale_pos.le hb
    have hprod : scale * scale ≤ a.lo * b.lo := mul_le_mul ha hb scale_pos.le ha0
    have h1 : a.lo * b.lo ≤ a.lo * b.hi := mul_le_mul_of_nonneg_left b.lo_le_hi ha0
    have h2 : a.lo * b.lo ≤ a.hi * b.lo := mul_le_mul_of_nonneg_right a.lo_le_hi hb0
    have h3 : a.lo * b.lo ≤ a.hi * b.hi := mul_le_mul a.lo_le_hi b.lo_le_hi hb0 (le_trans ha0 a.lo_le_hi)
    have hmin : scale * scale ≤ min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) :=
      le_min (le_min hprod (hprod.trans h1)) (le_min (hprod.trans h2) (hprod.trans h3))
    unfold Enclosure.mul
    dsimp only
    exact (Int.le_ediv_iff_mul_le scale_pos).mpr hmin

theorem expEnc_holds_10 {I : Enclosure} {x : ℝ} (hx : I.holds x)
    (hhi : I.hi.natAbs ≤ scale.natAbs * 2 ^ 10)
    (hlo : I.lo.natAbs ≤ scale.natAbs * 2 ^ 10) :
    (expEnc I).holds (Real.exp x) := by
  have h1 := expPoint_holds_10 hlo
  have h2 := expPoint_holds_10 hhi
  have he1 : Real.exp ((I.lo : ℝ) / scale) ≤ Real.exp x := Real.exp_le_exp.mpr hx.1
  have he2 : Real.exp x ≤ Real.exp ((I.hi : ℝ) / scale) := Real.exp_le_exp.mpr hx.2
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  unfold expEnc
  constructor
  · have hmin : ((min (expPoint I.lo).lo (expPoint I.hi).lo : ℤ) : ℝ) / scale ≤
        ((expPoint I.lo).lo : ℝ) / scale :=
      div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _) hs.le
    exact hmin.trans (h1.1.trans he1)
  · have hmax : ((expPoint I.hi).hi : ℝ) / scale ≤
        ((max (expPoint I.lo).hi (expPoint I.hi).hi : ℤ) : ℝ) / scale :=
      div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) hs.le
    exact (he2.trans h2.2).trans hmax

theorem expNeg_holds_10 {I : Enclosure} {x : ℝ} (hx : I.holds x)
    (hhi : I.neg.hi.natAbs ≤ scale.natAbs * 2 ^ 10)
    (hlo : I.neg.lo.natAbs ≤ scale.natAbs * 2 ^ 10) :
    (expNeg I).holds (Real.exp (-x)) :=
  expEnc_holds_10 (neg_holds hx) hhi hlo

/-! ### 1. Full `envParams` soundness and tail decomposition -/

theorem envParams_da_holds (k v t : Enclosure) {κ τ : ℝ}
    (hk : k.holds κ) (ht : t.holds τ)
    (hlo : 0 ≤ ((t.mul t).add ((k.sub hSmall).mul (k.sub hSmall))).lo) :
    (envParams k v t).2.1.holds (Real.pi * Real.sqrt (τ ^ 2 + (κ - minorantH) ^ 2)) := by
  unfold envParams
  dsimp only
  have hrad := add_holds (mul_holds ht ht) (mul_holds (sub_holds hk hSmall_holds) (sub_holds hk hSmall_holds))
  have hsq := encSqrt_holds_of_lo hlo hrad
  simpa [pow_two] using mul_holds piTight_holds hsq

theorem envParams_Ea_holds (k v t : Enclosure) {κ : ℝ} (hk : k.holds κ) :
    (envParams k v t).2.2.2.1.holds (Real.pi * (κ - minorantH)) := by
  unfold envParams
  dsimp only
  exact mul_holds piTight_holds (sub_holds hk hSmall_holds)

/-- Every tail node `n : minorantTail` uniquely decomposes as `m + 36 * q` with `m ∈ t0Nodes`. -/
lemma t0Nodes_nodup : t0Nodes.Nodup := by decide +kernel

lemma t0Nodes_mem_shellResidues {m : ℕ} (hm : m ∈ t0Nodes) : m % 36 ∈ shellResidues := by
  revert m hm; decide +kernel

lemma t0Nodes_mem_minorantTail {m : ℕ} (hm : m ∈ t0Nodes) : m ∈ minorantTail := by
  have hres : m % 36 ∈ shellResidues := t0Nodes_mem_shellResidues hm
  have hpos : 0 < m := by revert m hm; decide +kernel
  have hnotF : m ∉ minorantNodes := by revert m hm; decide +kernel
  exact ⟨⟨hpos, hres⟩, hnotF⟩

/-- Bijection between `t0Nodes.toFinset × ℕ` and `minorantTail`: `(m, q) ↦ m + 36 * q`. -/
def tailEquiv : {m // m ∈ t0Nodes.toFinset} × ℕ ≃ minorantTail where
  toFun p := ⟨p.1.val + 36 * p.2, by
    have hm : p.1.val ∈ t0Nodes := List.mem_toFinset.mp p.1.property
    have hmt := t0Nodes_mem_minorantTail hm
    have hpos : 0 < p.1.val + 36 * p.2 := by have := hmt.1.1; omega
    have hres : (p.1.val + 36 * p.2) % 36 ∈ shellResidues := by
      rw [Nat.add_mul_mod_self_left]; exact hmt.1.2
    have hnotF : p.1.val + 36 * p.2 ∉ minorantNodes := by
      intro hF
      have h21 : p.1.val + 36 * p.2 ≤ 21 := (by decide +kernel : ∀ x ∈ minorantNodes, x ≤ 21) _ hF
      have h25 : 25 ≤ p.1.val := (by decide +kernel : ∀ x ∈ t0Nodes, 25 ≤ x) _ hm
      omega
    exact ⟨⟨hpos, hres⟩, hnotF⟩⟩
  invFun n :=
    if hlt : n.val % 36 < 25 then
      ⟨⟨n.val % 36 + 36, by
        have hres := n.property.1.2
        have : ∀ r ∈ shellResidues, r < 25 → r + 36 ∈ t0Nodes.toFinset := by decide +kernel
        exact this _ hres hlt⟩, n.val / 36 - 1⟩
    else
      ⟨⟨n.val % 36, by
        have hres := n.property.1.2
        have : ∀ r ∈ shellResidues, ¬ r < 25 → r ∈ t0Nodes.toFinset := by decide +kernel
        exact this _ hres hlt⟩, n.val / 36⟩
  left_inv p := by
    have hm : p.1.val ∈ t0Nodes := List.mem_toFinset.mp p.1.property
    have hmod_add : (p.1.val + 36 * p.2) % 36 = p.1.val % 36 := Nat.add_mul_mod_self_left _ _ _
    have hdiv_add : (p.1.val + 36 * p.2) / 36 = p.1.val / 36 + p.2 := by omega
    by_cases hlt : p.1.val % 36 < 25
    · have hm_eq : p.1.val = p.1.val % 36 + 36 := by
        have : ∀ x ∈ t0Nodes, x % 36 < 25 → x = x % 36 + 36 := by decide +kernel
        exact this _ hm hlt
      have hm_div : p.1.val / 36 = 1 := by omega
      ext
      · dsimp only; rw [dif_pos (by rw [hmod_add]; exact hlt)]; dsimp only; rw [hmod_add]; exact hm_eq.symm
      · dsimp only; rw [dif_pos (by rw [hmod_add]; exact hlt)]; dsimp only; omega
    · have hm_eq : p.1.val = p.1.val % 36 := by
        have : ∀ x ∈ t0Nodes, ¬ x % 36 < 25 → x = x % 36 := by decide +kernel
        exact this _ hm hlt
      have hm_div : p.1.val / 36 = 0 := by omega
      ext
      · dsimp only; rw [dif_neg (by rw [hmod_add]; exact hlt)]; dsimp only; rw [hmod_add]; exact hm_eq.symm
      · dsimp only; rw [dif_neg (by rw [hmod_add]; exact hlt)]; dsimp only; omega
  right_inv n := by
    ext
    have hdiv := Nat.mod_add_div n.val 36
    by_cases hlt : n.val % 36 < 25
    · have hge1 : 1 ≤ n.val / 36 := by
        by_contra h0
        have hdiv0 : n.val / 36 = 0 := by omega
        have hn_lt : n.val < 25 := by omega
        have hres := n.property.1.2
        have hpos := n.property.1.1
        have hnotF := n.property.2
        have hF : n.val ∈ minorantNodes := by
          have : ∀ k < 25, 0 < k → k % 36 ∈ shellResidues → k ∈ minorantNodes := by decide +kernel
          exact this n.val hn_lt hpos hres
        exact hnotF hF
      dsimp only
      rw [dif_pos hlt]
      dsimp only
      omega
    · dsimp only
      rw [dif_neg hlt]
      dsimp only
      omega

/-- Geometric series identity for any `36`-periodic exponentially damped function on `minorantTail`. -/
lemma tsum_minorantTail_periodic (g : ℕ → ℝ) (E : ℝ) (hE : 0 < E) :
    Summable (fun n : minorantTail => g (n.val % 36) * Real.exp (-(E * (n.val : ℝ)))) ∧
    ∑' n : minorantTail, g (n.val % 36) * Real.exp (-(E * (n.val : ℝ))) =
      (∑ m ∈ t0Nodes.toFinset, g (m % 36) * Real.exp (-(E * (m : ℝ)))) /
        (1 - Real.exp (-(36 * E))) := by
  have hr_lt : Real.exp (-(36 * E)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_nn : 0 ≤ Real.exp (-(36 * E)) := (Real.exp_pos _).le
  have hgeom : Summable (fun q : ℕ => (Real.exp (-(36 * E))) ^ q) :=
    summable_geometric_of_lt_one hr_nn hr_lt
  have hterm (m : {m // m ∈ t0Nodes.toFinset}) (q : ℕ) :
      g ((m.val + 36 * q) % 36) * Real.exp (-(E * ((m.val + 36 * q : ℕ) : ℝ))) =
        (g (m.val % 36) * Real.exp (-(E * (m.val : ℝ)))) * (Real.exp (-(36 * E))) ^ q := by
    rw [Nat.add_mul_mod_self_left, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  have hsum_row (m : {m // m ∈ t0Nodes.toFinset}) :
      Summable (fun q : ℕ =>
        g ((tailEquiv (m, q)).val % 36) * Real.exp (-(E * ((tailEquiv (m, q)).val : ℝ)))) := by
    have : (fun q : ℕ => g ((tailEquiv (m, q)).val % 36) *
        Real.exp (-(E * ((tailEquiv (m, q)).val : ℝ)))) =
        fun q => (g (m.val % 36) * Real.exp (-(E * (m.val : ℝ)))) * (Real.exp (-(36 * E))) ^ q := by
      funext q; exact hterm m q
    rw [this]
    exact hgeom.mul_left _
  have hsum_prod : Summable (fun p : {m // m ∈ t0Nodes.toFinset} × ℕ =>
      g ((tailEquiv p).val % 36) * Real.exp (-(E * ((tailEquiv p).val : ℝ)))) := by
    have hnorm : Summable (fun p : {m // m ∈ t0Nodes.toFinset} × ℕ =>
        ‖g ((tailEquiv p).val % 36) * Real.exp (-(E * ((tailEquiv p).val : ℝ)))‖) := by
      rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
      refine ⟨fun m => (hsum_row m).norm, ?_⟩
      exact hasSum_fintype _ |>.summable
    exact hnorm.of_norm
  have hsum_tail : Summable (fun n : minorantTail =>
      g (n.val % 36) * Real.exp (-(E * (n.val : ℝ)))) :=
    tailEquiv.summable_iff.mp hsum_prod
  refine ⟨hsum_tail, ?_⟩
  rw [← tailEquiv.tsum_eq]
  rw [hsum_prod.tsum_prod' hsum_row, tsum_fintype]
  have hinner (m : {m // m ∈ t0Nodes.toFinset}) :
      ∑' q : ℕ, g ((tailEquiv (m, q)).val % 36) * Real.exp (-(E * ((tailEquiv (m, q)).val : ℝ))) =
        (g (m.val % 36) * Real.exp (-(E * (m.val : ℝ)))) / (1 - Real.exp (-(36 * E))) := by
    simp_rw [show ∀ q, g ((tailEquiv (m, q)).val % 36) *
        Real.exp (-(E * ((tailEquiv (m, q)).val : ℝ))) =
        (g (m.val % 36) * Real.exp (-(E * (m.val : ℝ)))) * (Real.exp (-(36 * E))) ^ q
      from fun q => hterm m q]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, div_eq_mul_inv]
  simp_rw [hinner, ← Finset.sum_div]
  rw [Finset.sum_coe_sort t0Nodes.toFinset (fun m => g (m % 36) * Real.exp (-(E * (m : ℝ))))]

/-! ### 2. Periodic `jetRow` soundness and `psiTM`, `psiTW`, `psiTV` bounds -/

/-- Decidable check that all `envParams`, `expNeg`, and `divOr` calls in `jetRow` for `t0Nodes`
at `(H, h)` and `(h, h)` are within valid domains (using the `2¹⁰` range of `expEnc_holds_10`). -/
def tailJetReadyFor (k v : Enclosure) : Bool :=
  (List.range 16).all fun j =>
    let t := tFreq j
    let denom := (k.mul k).add (t.mul t)
    let Xk := divOr bConst denom
    let innerB := (v.mul v).add ((bConst.sub (((ofInt 2).mul k).mul v)).mul Xk)
    let Eb := (envParams k v t).2.2.2.2
    let e36 := (ofInt 36).mul Eb
    let den36 := (ofInt 1).sub (expNeg e36)
    decide (0 < denom.lo ∧ 0 ≤ Xk.lo ∧ 0 ≤ innerB.lo ∧ 0 < Eb.lo ∧
      e36.neg.hi.natAbs ≤ scale.natAbs * 2 ^ 10 ∧ e36.neg.lo.natAbs ≤ scale.natAbs * 2 ^ 10 ∧
      0 < den36.lo) &&
    t0Nodes.all fun n =>
      let I := Eb.mul (ofInt (n : ℤ))
      decide (I.neg.hi.natAbs ≤ scale.natAbs * 2 ^ 10 ∧ I.neg.lo.natAbs ≤ scale.natAbs * 2 ^ 10)

set_option maxHeartbeats 0 in
theorem tailJet_ready_Hh : tailJetReadyFor hLarge hSmall = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem tailJet_ready_hh : tailJetReadyFor hSmall hSmall = true := by decide +kernel

/-- Real tail-row sum `∑'_{n ∈ T} jetEnvelope k v n t_j Q_{n%36} D_{n%36}`. -/
noncomputable def tailJetRowSum (κ ν : ℝ) (j : ℕ) : ℝ :=
  ∑' n : minorantTail,
    jetEnvelope κ ν (n.val : ℝ) (minorantAtom (j : ℤ))
      (minorantQN (n.val % 36) : ℂ) (minorantDN (n.val % 36) : ℂ)

private lemma jetEnvelope_eq_mul_exp (κ ν : ℝ) (n j : ℕ) (hn : n % 36 ∈ shellResidues) :
    jetEnvelope κ ν (n : ℝ) (minorantAtom (j : ℤ))
        (minorantQN (n % 36) : ℂ) (minorantDN (n % 36) : ℂ) =
      ((1 + |minorantDN (n % 36)| + waveDamp κ ν (minorantAtom (j : ℤ))) *
        Real.sqrt (waveX κ (minorantAtom (j : ℤ))) / minorantQN (n % 36)) *
        Real.exp (-(waveE κ ν (minorantAtom (j : ℤ)) * (n : ℝ))) := by
  unfold jetEnvelope
  have hQpos : 0 < minorantQN (n % 36) := by
    rw [← fourierQN_eq_minorantQN hn]
    exact fourierQN_pos_of_mem _ ((by decide +kernel : ∀ r ∈ shellResidues, r ∈ nodesI) _ hn)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQpos, Complex.norm_real, Real.norm_eq_abs]
  ring

theorem jetRow_tail_holds (kEnc vEnc : Enclosure) {κ ν : ℝ}
    (hk : kEnc.holds κ) (hv : vEnc.holds ν)
    (hready : tailJetReadyFor kEnc vEnc = true) (j : ℕ) (hj : j < 16) :
    Summable (fun n : minorantTail =>
      jetEnvelope κ ν (n.val : ℝ) (minorantAtom (j : ℤ))
        (minorantQN (n.val % 36) : ℂ) (minorantDN (n.val % 36) : ℂ)) ∧
    (jetRow piTight coeffList t0Nodes kEnc vEnc j true).holds (tailJetRowSum κ ν j) := by
  have hjr := List.all_eq_true.mp hready j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hjr
  obtain ⟨⟨hden, hXlo, hB, hEb_lo, he36_hi, he36_lo, hden36⟩, hnodes_ok⟩ := hjr
  have hell := envParams_ell_holds kEnc (tFreq j) hk (tFreq_holds j) hden hXlo
  have hdb := envParams_db_holds kEnc vEnc (tFreq j) hk hv (tFreq_holds j) hden hB
  have hEb := envParams_Eb_holds kEnc vEnc (tFreq j) hk hv (tFreq_holds j) hden
  have hEb_pos : 0 < waveE κ ν (minorantAtom (j : ℤ)) := by
    have h0 : (0 : ℝ) < ((envParams kEnc vEnc (tFreq j)).2.2.2.2.lo : ℝ) / scale :=
      div_pos (by exact_mod_cast hEb_lo) (by exact_mod_cast scale_pos)
    exact lt_of_lt_of_le h0 hEb.1
  let g : ℕ → ℝ := fun r =>
    (1 + |minorantDN r| + waveDamp κ ν (minorantAtom (j : ℤ))) *
      Real.sqrt (waveX κ (minorantAtom (j : ℤ))) / minorantQN r
  have hper := tsum_minorantTail_periodic g (waveE κ ν (minorantAtom (j : ℤ))) hEb_pos
  have hrew : (fun n : minorantTail =>
      jetEnvelope κ ν (n.val : ℝ) (minorantAtom (j : ℤ))
        (minorantQN (n.val % 36) : ℂ) (minorantDN (n.val % 36) : ℂ)) =
      fun n : minorantTail => g (n.val % 36) * Real.exp (-(waveE κ ν (minorantAtom (j : ℤ)) * (n.val : ℝ))) := by
    funext n; exact jetEnvelope_eq_mul_exp κ ν n.val j n.property.1.2
  refine ⟨hrew ▸ hper.1, ?_⟩
  have hterm (m : ℕ) (hm : m ∈ t0Nodes) :
      let (ell, _, db, _, Eb) := envParams kEnc vEnc (tFreq j)
      let nm := m % 36
      let q := qAt piTight coeffList nm
      let d := dAt piTight coeffList nm
      let fac := (ofInt 1).add ((d.abs).add db)
      let num := (fac.mul ell).mul (expNeg (Eb.mul (ofInt (m : ℤ))))
      (divOr num q).holds (g (m % 36) * Real.exp (-(waveE κ ν (minorantAtom (j : ℤ)) * (m : ℝ)))) := by
    have hres := t0Nodes_mem_shellResidues hm
    have hmI : m % 36 ∈ nodesI := (by decide +kernel : ∀ r ∈ shellResidues, r ∈ nodesI) _ hres
    have hq := qAt_holds_minorantQN (m % 36) hres
    have hd := abs_holds (dAt_holds_minorantDN hres)
    have hq_pos : 0 < (qAt piTight coeffList (m % 36)).lo :=
      lt_of_lt_of_le Int.zero_lt_one (qAt_lo_ge_one_of_mem _ hmI)
    have hmk := List.all_eq_true.mp hnodes_ok m hm
    simp only [decide_eq_true_eq] at hmk
    have hexp := expNeg_holds_10 (mul_holds hEb (ofInt_holds (m : ℤ))) hmk.1 hmk.2
    have hfac : ((ofInt 1).add ((dAt piTight coeffList (m % 36)).abs.add
        (envParams kEnc vEnc (tFreq j)).2.2.1)).holds
        (1 + |minorantDN (m % 36)| + waveDamp κ ν (minorantAtom (j : ℤ))) := by
      have h1 := add_holds (by simpa using ofInt_holds 1) (add_holds hd hdb)
      simpa [envParams, add_assoc] using h1
    have hnum := mul_holds (mul_holds hfac hell) hexp
    dsimp only [envParams]
    rw [divOr]
    rw [dite_eq_left hq_pos]
    have hdiv := div_holds (Or.inl hq_pos) hnum hq
    have hreal : (1 + |minorantDN (m % 36)| + waveDamp κ ν (minorantAtom (j : ℤ))) *
        Real.sqrt (waveX κ (minorantAtom (j : ℤ))) *
        Real.exp (-(waveE κ ν (minorantAtom (j : ℤ)) * (m : ℝ))) / minorantQN (m % 36) =
        g (m % 36) * Real.exp (-(waveE κ ν (minorantAtom (j : ℤ)) * (m : ℝ))) := by
      dsimp only [g]; ring
    simpa [envParams, hreal] using hdiv
  have hfold : ∀ (ns : List ℕ) (acc : Enclosure) (s : ℝ),
      ns.Nodup → (∀ m ∈ ns, m ∈ t0Nodes) → acc.holds s →
      (ns.foldl (fun a m => jetNodeAcc piTight coeffList kEnc vEnc j m a) acc).holds
        (s + ∑ m ∈ ns.toFinset, g (m % 36) * Real.exp (-(waveE κ ν (minorantAtom (j : ℤ)) * (m : ℝ)))) := by
    intro ns
    induction ns with
    | nil => intro acc s _ _ hacc; simpa using hacc
    | cons m ms ih =>
      intro acc s hnd hmem hacc
      have hm := hmem m (by simp)
      have hms : ∀ x ∈ ms, x ∈ t0Nodes := fun x hx => hmem x (by simp [hx])
      have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      have hacc' : (jetNodeAcc piTight coeffList kEnc vEnc j m acc).holds
          (s + g (m % 36) * Real.exp (-(waveE κ ν (minorantAtom (j : ℤ)) * (m : ℝ)))) :=
        add_holds hacc (hterm m hm)
      have hrec := ih _ _ hnd' hms hacc'
      have hsum_eq : s + ∑ x ∈ (m :: ms).toFinset,
            g (x % 36) * Real.exp (-(waveE κ ν (minorantAtom (j : ℤ)) * (x : ℝ))) =
          (s + g (m % 36) * Real.exp (-(waveE κ ν (minorantAtom (j : ℤ)) * (m : ℝ)))) +
            ∑ x ∈ ms.toFinset, g (x % 36) * Real.exp (-(waveE κ ν (minorantAtom (j : ℤ)) * (x : ℝ))) := by
        rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hnot)]; ring
      rw [hsum_eq]
      exact hrec
  have hbase := hfold t0Nodes (ofInt 0) 0 t0Nodes_nodup (fun _ h => h) (by simpa using ofInt_holds 0)
  rw [zero_add] at hbase
  have he36 := expNeg_holds_10 (mul_holds (ofInt_holds 36) hEb) he36_hi he36_lo
  have hden_holds := sub_holds (by simpa using ofInt_holds 1) he36
  unfold jetRow tailJetRowSum
  rw [hrew, hper.2]
  simp only [↓reduceIte]
  unfold divOr
  simp only [hden36, ↓reduceDIte]
  exact div_holds (Or.inl hden36) hbase hden_holds

/-- Helper: `dotCol` of a 16-element mapped row and a column encloses the `Fin 16` dot product. -/
private lemma dotCol_fin16_holds (rowF : ℕ → Enclosure) (rowR : Fin 16 → ℝ)
    (hrow : ∀ j : Fin 16, (rowF j.val).holds (rowR j))
    (col : List Enclosure) (colR : Fin 16 → ℝ)
    (hcol : ∀ j : Fin 16, (col.getD j.val (ofInt 0)).holds (colR j)) :
    (dotCol ((List.range 16).map rowF) col).holds (∑ j : Fin 16, rowR j * colR j) := by
  have h := foldl_range_add_holds 16
    (fun j => (((List.range 16).map rowF).getD j (ofInt 0)).mul (col.getD j (ofInt 0)))
    (fun j => if hj : j < 16 then rowR ⟨j, hj⟩ * colR ⟨j, hj⟩ else 0)
    (fun j hj => by
      have hget : ((List.range 16).map rowF).getD j (ofInt 0) = rowF j := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
      rw [hget, dif_pos hj]
      exact mul_holds (hrow ⟨j, hj⟩) (hcol ⟨j, hj⟩))
  unfold dotCol
  have hsum : (∑ j ∈ Finset.range 16, if hj : j < 16 then rowR ⟨j, hj⟩ * colR ⟨j, hj⟩ else 0) =
      ∑ j : Fin 16, rowR j * colR j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  rwa [hsum] at h

/-- Helper: `jetEnvSum` upper bound dominates `dotCol` on every member of `cols`. -/
private lemma jetEnvSum_upper (nodes : List ℕ) (k v : Enclosure) (cols : List (List Enclosure))
    (periodic : Bool) (col : List Enclosure) (hcol : col ∈ cols) {x : ℝ}
    (hx : (dotCol ((List.range 16).map fun j => jetRow piTight coeffList nodes k v j periodic) col).holds x) :
    x ≤ ((jetEnvSum nodes k v cols periodic).hi : ℝ) / scale := by
  have hmap : ∀ (xs : List (List Enclosure)) (seed : Enclosure),
      xs.foldl (fun best c => encMax best (dotCol ((List.range 16).map fun j =>
        jetRow piTight coeffList nodes k v j periodic) c)) seed =
      (xs.map (dotCol ((List.range 16).map fun j =>
        jetRow piTight coeffList nodes k v j periodic))).foldl encMax seed := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons c cs ih => intro seed; simp only [List.foldl_cons, List.map_cons]; exact ih _
  unfold jetEnvSum
  rw [hmap]
  have hle := encMax_foldl_hi_le (ofInt 0)
    (cols.map (dotCol ((List.range 16).map fun j => jetRow piTight coeffList nodes k v j periodic)))
    (dotCol ((List.range 16).map fun j => jetRow piTight coeffList nodes k v j periodic) col)
    (List.mem_map_of_mem hcol)
  exact hx.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) (by exact_mod_cast scale_pos.le))

private lemma allColumns_length_gen (pi : Enclosure) (cs : List CEnclosure) (kappa : Enclosure) :
    (allColumns pi cs kappa).length = 22 := by
  unfold allColumns
  have hfold : ∀ (xs : List ℕ) (acc : List (List CEnclosure)),
      (xs.foldl (fun a n => a ++ [(nodeColumns pi cs kappa n).1,
        (nodeColumns pi cs kappa n).2]) acc).length = acc.length + 2 * xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
  have h := hfold lNodes []
  have h11 : lNodes.length = 11 := by decide
  rw [List.length_nil, zero_add, h11] at h
  exact h

private lemma mAbsCols_mem (idx : Fin 22) : mAbsCols.getD idx.val [] ∈ mAbsCols := by
  have hlen : mAbsCols.length = 22 := by
    unfold mAbsCols; rw [List.length_map]; exact allColumns_length_gen _ _ _
  have hlt : idx.val < mAbsCols.length := by rw [hlen]; exact idx.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  exact List.getElem_mem hlt

/-- Certified bound `Ψ_{T,H,h}(M) < 7 × 10⁻¹⁵`. -/
theorem psiTM_bound (idx : Fin 22) :
    ∑ j : Fin 16, tailJetRowSum (minorantHH : ℝ) (minorantH : ℝ) j.val * ‖realLCol idx j‖ <
      (7 : ℝ) / 10 ^ 15 := by
  have hdot := dotCol_fin16_holds
    (fun j => jetRow piTight coeffList t0Nodes hLarge hSmall j true)
    (fun j => tailJetRowSum (minorantHH : ℝ) (minorantH : ℝ) j.val)
    (fun j => (jetRow_tail_holds hLarge hSmall hLarge_holds hSmall_holds tailJet_ready_Hh j.val j.isLt).2)
    (mAbsCols.getD idx.val [])
    (fun j => ‖realLCol idx j‖)
    (fun j => mAbsCols_holds idx j)
  exact lt_of_le_of_lt (jetEnvSum_upper t0Nodes hLarge hSmall mAbsCols true _ (mAbsCols_mem idx) hdot) psi_TM_lt

/-- Certified bound `Ψ_{T,h,h}(W) < 2.3 × 10⁻⁸` for both `variationC` and `variationD`. -/
theorem psiTW_bound :
    (∑ j ∈ Finset.Icc (1 : ℤ) 15,
      tailJetRowSum (minorantH : ℝ) (minorantH : ℝ) j.toNat * variationC j) < (23 : ℝ) / 10 ^ 9 ∧
    (∑ j ∈ Finset.Icc (1 : ℤ) 15,
      tailJetRowSum (minorantH : ℝ) (minorantH : ℝ) j.toNat * variationD j) < (23 : ℝ) / 10 ^ 9 := by
  have hsum_eq (W : ℤ → ℝ) :
      ∑ j ∈ Finset.Icc (1 : ℤ) 15, tailJetRowSum (minorantH : ℝ) (minorantH : ℝ) j.toNat * W j =
        ∑ j : Fin 16, tailJetRowSum (minorantH : ℝ) (minorantH : ℝ) j.val *
          (if j.val = 0 then 0 else W (j.val : ℤ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => tailJetRowSum (minorantH : ℝ) (minorantH : ℝ) j *
      (if j = 0 then 0 else W (j : ℤ)))]
    have hset : Finset.range 16 = insert 0 (Finset.Icc 1 15) := by
      ext k; simp [Finset.mem_range, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by decide : (0 : ℕ) ∉ Finset.Icc 1 15)]
    simp only [↓reduceIte, mul_zero, zero_add]
    have hIcc : Finset.Icc (1 : ℤ) 15 = (Finset.Icc (1 : ℕ) 15).image (fun k : ℕ => (k : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [hk0]
  have hdotC := dotCol_fin16_holds
    (fun j => jetRow piTight coeffList t0Nodes hSmall hSmall j true)
    (fun j => tailJetRowSum (minorantH : ℝ) (minorantH : ℝ) j.val)
    (fun j => (jetRow_tail_holds hSmall hSmall hSmall_holds hSmall_holds tailJet_ready_hh j.val j.isLt).2)
    wColC (fun j => if j.val = 0 then 0 else variationC (j.val : ℤ))
    (fun j => wColC_holds_variation j.val j.isLt)
  have hdotD := dotCol_fin16_holds
    (fun j => jetRow piTight coeffList t0Nodes hSmall hSmall j true)
    (fun j => tailJetRowSum (minorantH : ℝ) (minorantH : ℝ) j.val)
    (fun j => (jetRow_tail_holds hSmall hSmall hSmall_holds hSmall_holds tailJet_ready_hh j.val j.isLt).2)
    wColD (fun j => if j.val = 0 then 0 else variationD (j.val : ℤ))
    (fun j => wColD_holds_variation j.val j.isLt)
  constructor
  · rw [hsum_eq]
    exact lt_of_le_of_lt (jetEnvSum_upper t0Nodes hSmall hSmall wCols true wColC (by simp [wCols]) hdotC)
      psi_TW_lt
  · rw [hsum_eq]
    exact lt_of_le_of_lt (jetEnvSum_upper t0Nodes hSmall hSmall wCols true wColD (by simp [wCols]) hdotD)
      psi_TW_lt

/-- Certified bound `Ψ_{T,h,h}(V) < 1.27 × 10⁻⁷`. -/
theorem psiTV_bound :
    ∑ j : Fin 16, tailJetRowSum (minorantH : ℝ) (minorantH : ℝ) j.val *
      ‖foldWeight (j.val : ℤ) * minorantPCoeff (j.val : ℤ)‖ < (127 : ℝ) / 10 ^ 9 := by
  have hdot := dotCol_fin16_holds
    (fun j => jetRow piTight coeffList t0Nodes hSmall hSmall j true)
    (fun j => tailJetRowSum (minorantH : ℝ) (minorantH : ℝ) j.val)
    (fun j => (jetRow_tail_holds hSmall hSmall hSmall_holds hSmall_holds tailJet_ready_hh j.val j.isLt).2)
    vAbsCol (fun j => ‖foldWeight (j.val : ℤ) * minorantPCoeff (j.val : ℤ)‖)
    vAbsCol_holds
  exact lt_of_le_of_lt (jetEnvSum_upper t0Nodes hSmall hSmall [vAbsCol] true vAbsCol (by simp) hdot)
    psi_TV_lt

/-! ### 3. Omitted target envelopes (`CertOmitted`) -/

def omittedReady : Bool :=
  let zPos := 0 < zEnc.lo
  let negArg := (ofInt (-36)).mul (divOr (ofInt 1) zEnc)
  let den := (ofInt 1).sub (expEnc negArg)
  decide (zPos ∧ negArg.hi.natAbs ≤ scale.natAbs * 2 ^ 10 ∧
    negArg.lo.natAbs ≤ scale.natAbs * 2 ^ 10 ∧ 0 < den.lo) &&
  omFNodes.all (fun n =>
    let arg := (piTight.mul etaEnc).mul (ofInt (n : ℤ)) |>.add (divOr (ofInt (1 - n : ℤ)) zEnc)
    decide (arg.hi.natAbs ≤ scale.natAbs * 2 ^ 10 ∧ arg.lo.natAbs ≤ scale.natAbs * 2 ^ 10)) &&
  t0Nodes.all (fun n =>
    let arg := divOr (ofInt (1 - n : ℤ)) zEnc
    decide (arg.hi.natAbs ≤ scale.natAbs * 2 ^ 10 ∧ arg.lo.natAbs ≤ scale.natAbs * 2 ^ 10))

set_option maxHeartbeats 0 in
theorem omitted_ready : omittedReady = true := by decide +kernel

private lemma zEnc_holds : zEnc.holds SignCertificate.Z := ofRat_holds 391 1000 (by decide)

private lemma etaEnc_holds : etaEnc.holds (minorantEta : ℝ) := by
  unfold etaEnc minorantEta; simpa using ofRat_holds 1 5 (by decide)

private lemma minorantQN_pos_of_res {r : ℕ} (hr : r ∈ shellResidues) : 0 < minorantQN r := by
  rw [← fourierQN_eq_minorantQN hr]
  exact fourierQN_pos_of_mem r ((by decide +kernel : ∀ x ∈ shellResidues, x ∈ nodesI) r hr)

private lemma omFNodes_ge_9 {n : ℕ} (hn : n ∈ omFNodes) : 9 ≤ n := by
  revert n hn; decide +kernel

private lemma omFNodes_mem_shell {n : ℕ} (hn : n ∈ omFNodes) : n ∈ shellResidues := by
  revert n hn; decide +kernel

/-- Certified upper bound on the finite omitted-target envelope (`< 8.1 × 10⁻⁸`). -/
theorem omF_bound {z : ℝ} (hz0 : 0 < z) (hzZ : z ≤ SignCertificate.Z) :
    ∑ n ∈ omFNodes.toFinset,
      (minorantQN 1 / minorantQN n) *
        (1 + z + z * |Real.pi * (minorantEta : ℝ) - minorantDN n|) *
        Real.exp (Real.pi * (minorantEta : ℝ) * n + (1 - (n : ℝ)) / z) <
      (81 : ℝ) / 10 ^ 9 := by
  have hQ1pos : 0 < minorantQN 1 := minorantQN_pos_of_res (by decide)
  have hnode_le (n : ℕ) (hn : n ∈ omFNodes) :
      (minorantQN 1 / minorantQN n) *
        (1 + z + z * |Real.pi * (minorantEta : ℝ) - minorantDN n|) *
        Real.exp (Real.pi * (minorantEta : ℝ) * n + (1 - (n : ℝ)) / z) ≤
      (minorantQN 1 / minorantQN n) *
        (1 + SignCertificate.Z + SignCertificate.Z * |Real.pi * (minorantEta : ℝ) - minorantDN n|) *
        Real.exp (Real.pi * (minorantEta : ℝ) * n + (1 - (n : ℝ)) / SignCertificate.Z) := by
    have hres : n ∈ shellResidues := omFNodes_mem_shell hn
    have hQnpos : 0 < minorantQN n := minorantQN_pos_of_res hres
    have hn9 : 9 ≤ n := omFNodes_ge_9 hn
    have h1n : 1 - (n : ℝ) ≤ 0 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hdiv_le : (1 - (n : ℝ)) / z ≤ (1 - (n : ℝ)) / SignCertificate.Z := by
      have hinv : (SignCertificate.Z)⁻¹ ≤ z⁻¹ := inv_anti₀ hz0 hzZ
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_left hinv h1n
    have hexp_le := Real.exp_le_exp.mpr
      (add_le_add (le_refl (Real.pi * (minorantEta : ℝ) * (n : ℝ))) hdiv_le)
    have hbr_le : 1 + z + z * |Real.pi * (minorantEta : ℝ) - minorantDN n| ≤
        1 + SignCertificate.Z + SignCertificate.Z * |Real.pi * (minorantEta : ℝ) - minorantDN n| := by
      have hmul := mul_le_mul_of_nonneg_right hzZ (abs_nonneg (Real.pi * (minorantEta : ℝ) - minorantDN n))
      linarith
    have hbr_nn : 0 ≤ 1 + z + z * |Real.pi * (minorantEta : ℝ) - minorantDN n| := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hbr_le (div_nonneg hQ1pos.le hQnpos.le))
      hexp_le (Real.exp_pos _).le (mul_nonneg (div_nonneg hQ1pos.le hQnpos.le) (by linarith))
  have hready := omitted_ready
  simp only [omittedReady, Bool.and_eq_true, decide_eq_true_eq] at hready
  have hzPos := hready.1.1.1
  have hf_ok := List.all_eq_true.mp hready.1.2
  have hq1 := qAt_holds_minorantQN 1 (by decide)
  have hnode_holds (n : ℕ) (hn : n ∈ omFNodes) :
      (omFNode piTight coeffList n).holds
        ((minorantQN 1 / minorantQN n) *
          (1 + SignCertificate.Z + SignCertificate.Z * |Real.pi * (minorantEta : ℝ) - minorantDN n|) *
          Real.exp (Real.pi * (minorantEta : ℝ) * n + (1 - (n : ℝ)) / SignCertificate.Z)) := by
    have hres : n ∈ shellResidues := (by revert n hn; decide +kernel)
    have hnI : n ∈ nodesI := (by decide +kernel : ∀ r ∈ shellResidues, r ∈ nodesI) _ hres
    have hqn := qAt_holds_minorantQN n hres
    have hdn := dAt_holds_minorantDN hres
    have hq_pos : 0 < (qAt piTight coeffList n).lo :=
      lt_of_lt_of_le Int.zero_lt_one (qAt_lo_ge_one_of_mem n hnI)
    have hrat : (divOr (qAt piTight coeffList 1) (qAt piTight coeffList n)).holds
        (minorantQN 1 / minorantQN n) := by
      unfold divOr; simp only [hq_pos, ↓reduceDIte]
      exact div_holds (Or.inl hq_pos) hq1 hqn
    have hbr := add_holds (add_holds (by simpa using ofInt_holds 1) zEnc_holds)
      (mul_holds zEnc_holds (abs_holds (sub_holds (mul_holds piTight_holds etaEnc_holds) hdn)))
    have hdivZ : (divOr (ofInt (1 - n : ℤ)) zEnc).holds ((1 - (n : ℝ)) / SignCertificate.Z) := by
      unfold divOr; simp only [hzPos, ↓reduceDIte]
      simpa using div_holds (Or.inl hzPos) (ofInt_holds (1 - n : ℤ)) zEnc_holds
    have harg := add_holds (mul_holds (mul_holds piTight_holds etaEnc_holds) (ofInt_holds (n : ℤ))) hdivZ
    have hok := hf_ok n hn
    simp only [decide_eq_true_eq] at hok
    have hexp := expEnc_holds_10 harg hok.1 hok.2
    exact mul_holds (mul_holds hrat hbr) hexp
  have hfold : ∀ (ns : List ℕ) (acc : Enclosure) (s : ℝ),
      ns.Nodup → (∀ n ∈ ns, n ∈ omFNodes) → acc.holds s →
      (ns.foldl (fun a n => a.add (omFNode piTight coeffList n)) acc).holds
        (s + ∑ n ∈ ns.toFinset, (minorantQN 1 / minorantQN n) *
          (1 + SignCertificate.Z + SignCertificate.Z * |Real.pi * (minorantEta : ℝ) - minorantDN n|) *
          Real.exp (Real.pi * (minorantEta : ℝ) * n + (1 - (n : ℝ)) / SignCertificate.Z)) := by
    intro ns
    induction ns with
    | nil => intro acc s _ _ hacc; simpa using hacc
    | cons n ms ih =>
      intro acc s hnd hmem hacc
      have hn := hmem n (by simp)
      have hms : ∀ x ∈ ms, x ∈ omFNodes := fun x hx => hmem x (by simp [hx])
      have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      have hrec := ih _ _ hnd' hms (add_holds hacc (hnode_holds n hn))
      have hsum_eq : s + ∑ x ∈ (n :: ms).toFinset,
            (minorantQN 1 / minorantQN x) *
              (1 + SignCertificate.Z + SignCertificate.Z * |Real.pi * (minorantEta : ℝ) - minorantDN x|) *
              Real.exp (Real.pi * (minorantEta : ℝ) * x + (1 - (x : ℝ)) / SignCertificate.Z) =
          (s + (minorantQN 1 / minorantQN n) *
              (1 + SignCertificate.Z + SignCertificate.Z * |Real.pi * (minorantEta : ℝ) - minorantDN n|) *
              Real.exp (Real.pi * (minorantEta : ℝ) * n + (1 - (n : ℝ)) / SignCertificate.Z)) +
            ∑ x ∈ ms.toFinset, (minorantQN 1 / minorantQN x) *
              (1 + SignCertificate.Z + SignCertificate.Z * |Real.pi * (minorantEta : ℝ) - minorantDN x|) *
              Real.exp (Real.pi * (minorantEta : ℝ) * x + (1 - (x : ℝ)) / SignCertificate.Z) := by
        rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hnot)]; ring
      rw [hsum_eq]; exact hrec
  have homF := hfold omFNodes (ofInt 0) 0 (by decide +kernel) (fun _ h => h) (by simpa using ofInt_holds 0)
  rw [zero_add] at homF
  have hsum_le : (∑ n ∈ omFNodes.toFinset,
      (minorantQN 1 / minorantQN n) *
        (1 + z + z * |Real.pi * (minorantEta : ℝ) - minorantDN n|) *
        Real.exp (Real.pi * (minorantEta : ℝ) * n + (1 - (n : ℝ)) / z)) ≤
      (omF.hi : ℝ) / scale :=
    (Finset.sum_le_sum fun n hn => hnode_le n (List.mem_toFinset.mp hn)).trans homF.2
  have hlt : (omF.hi : ℝ) / scale < (81 : ℝ) / 10 ^ 9 := by
    have hcast : (omF.hi : ℝ) * (10 ^ 9 : ℝ) < 81 * scale := by exact_mod_cast om_f_scale_lt
    have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
    rw [div_lt_div_iff₀ hs (by positivity : (0 : ℝ) < 10 ^ 9)]
    linarith
  exact lt_of_le_of_lt hsum_le hlt

/-- Certified upper bound on the tail omitted-target envelope (`< 9.2 × 10⁻²⁹`). -/
theorem omT_bound {z : ℝ} (hz0 : 0 < z) (hzZ : z ≤ SignCertificate.Z) :
    Summable (fun n : minorantTail =>
      (minorantQN 1 / minorantQN (n.val % 36)) *
        (1 + z + z * |minorantDN (n.val % 36)|) *
        Real.exp ((1 - (n.val : ℝ)) / z)) ∧
    ∑' n : minorantTail,
      (minorantQN 1 / minorantQN (n.val % 36)) *
        (1 + z + z * |minorantDN (n.val % 36)|) *
        Real.exp ((1 - (n.val : ℝ)) / z) <
      (92 : ℝ) / 10 ^ 30 := by
  have hQ1pos : 0 < minorantQN 1 := minorantQN_pos_of_res (by decide)
  have hZpos : (0 : ℝ) < SignCertificate.Z := by norm_num [SignCertificate.Z]
  let gZ : ℕ → ℝ := fun r =>
    (minorantQN 1 / minorantQN r) * (1 + SignCertificate.Z + SignCertificate.Z * |minorantDN r|) *
      Real.exp (1 / SignCertificate.Z)
  have hper := tsum_minorantTail_periodic gZ (1 / SignCertificate.Z) (div_pos one_pos hZpos)
  have hrewZ (n : ℕ) :
      gZ (n % 36) * Real.exp (-(1 / SignCertificate.Z * (n : ℝ))) =
        (minorantQN 1 / minorantQN (n % 36)) *
          (1 + SignCertificate.Z + SignCertificate.Z * |minorantDN (n % 36)|) *
          Real.exp ((1 - (n : ℝ)) / SignCertificate.Z) := by
    dsimp only [gZ]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hpt_le (n : minorantTail) :
      (minorantQN 1 / minorantQN (n.val % 36)) *
        (1 + z + z * |minorantDN (n.val % 36)|) *
        Real.exp ((1 - (n.val : ℝ)) / z) ≤
      gZ (n.val % 36) * Real.exp (-(1 / SignCertificate.Z * (n.val : ℝ))) := by
    rw [hrewZ n.val]
    have hres := n.property.1.2
    have hQnpos : 0 < minorantQN (n.val % 36) := minorantQN_pos_of_res hres
    have hn1 : (1 : ℝ) ≤ (n.val : ℝ) := by
      have : 0 < n.val := n.property.1.1; exact_mod_cast (by omega : 1 ≤ n.val)
    have h1n : 1 - (n.val : ℝ) ≤ 0 := by linarith
    have hdiv_le : (1 - (n.val : ℝ)) / z ≤ (1 - (n.val : ℝ)) / SignCertificate.Z := by
      have hinv : (SignCertificate.Z)⁻¹ ≤ z⁻¹ := inv_anti₀ hz0 hzZ
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_left hinv h1n
    have hbr_le : 1 + z + z * |minorantDN (n.val % 36)| ≤
        1 + SignCertificate.Z + SignCertificate.Z * |minorantDN (n.val % 36)| := by
      have hmul := mul_le_mul_of_nonneg_right hzZ (abs_nonneg (minorantDN (n.val % 36)))
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left hbr_le (div_nonneg hQ1pos.le hQnpos.le))
      (Real.exp_le_exp.mpr hdiv_le) (Real.exp_pos _).le
      (mul_nonneg (div_nonneg hQ1pos.le hQnpos.le) (by positivity))
  have hpt_nn (n : minorantTail) :
      0 ≤ (minorantQN 1 / minorantQN (n.val % 36)) *
        (1 + z + z * |minorantDN (n.val % 36)|) *
        Real.exp ((1 - (n.val : ℝ)) / z) := by
    have hQnpos : 0 < minorantQN (n.val % 36) := minorantQN_pos_of_res n.property.1.2
    positivity
  have hsum_z : Summable (fun n : minorantTail =>
      (minorantQN 1 / minorantQN (n.val % 36)) *
        (1 + z + z * |minorantDN (n.val % 36)|) *
        Real.exp ((1 - (n.val : ℝ)) / z)) :=
    Summable.of_nonneg_of_le hpt_nn hpt_le hper.1
  refine ⟨hsum_z, ?_⟩
  have hready := omitted_ready
  simp only [omittedReady, Bool.and_eq_true, decide_eq_true_eq] at hready
  obtain ⟨⟨⟨hzPos, hneg_hi, hneg_lo, hden_pos⟩, _⟩, ht_ok⟩ := hready
  have ht_all := List.all_eq_true.mp ht_ok
  have hq1 := qAt_holds_minorantQN 1 (by decide)
  have hnode_holds (m : ℕ) (hm : m ∈ t0Nodes) :
      (omTNode piTight coeffList m).holds
        (gZ (m % 36) * Real.exp (-(1 / SignCertificate.Z * (m : ℝ)))) := by
    rw [hrewZ m]
    have hres := t0Nodes_mem_shellResidues hm
    have hmI : m % 36 ∈ nodesI := (by decide +kernel : ∀ r ∈ shellResidues, r ∈ nodesI) _ hres
    have hqm := qAt_holds_minorantQN (m % 36) hres
    have hdm := dAt_holds_minorantDN hres
    have hq_pos : 0 < (qAt piTight coeffList (m % 36)).lo :=
      lt_of_lt_of_le Int.zero_lt_one (qAt_lo_ge_one_of_mem _ hmI)
    have hrat : (divOr (qAt piTight coeffList 1) (qAt piTight coeffList (m % 36))).holds
        (minorantQN 1 / minorantQN (m % 36)) := by
      unfold divOr; simp only [hq_pos, ↓reduceDIte]
      exact div_holds (Or.inl hq_pos) hq1 hqm
    have hbr := add_holds (add_holds (by simpa using ofInt_holds 1) zEnc_holds)
      (mul_holds zEnc_holds (abs_holds hdm))
    have hdivZ : (divOr (ofInt (1 - m : ℤ)) zEnc).holds ((1 - (m : ℝ)) / SignCertificate.Z) := by
      unfold divOr; simp only [hzPos, ↓reduceDIte]
      simpa using div_holds (Or.inl hzPos) (ofInt_holds (1 - m : ℤ)) zEnc_holds
    have hok := ht_all m hm
    simp only [decide_eq_true_eq] at hok
    have hexp := expEnc_holds_10 hdivZ hok.1 hok.2
    exact mul_holds (mul_holds hrat hbr) hexp
  have hfold : ∀ (ns : List ℕ) (acc : Enclosure) (s : ℝ),
      ns.Nodup → (∀ m ∈ ns, m ∈ t0Nodes) → acc.holds s →
      (ns.foldl (fun a m => a.add (omTNode piTight coeffList m)) acc).holds
        (s + ∑ m ∈ ns.toFinset, gZ (m % 36) * Real.exp (-(1 / SignCertificate.Z * (m : ℝ)))) := by
    intro ns
    induction ns with
    | nil => intro acc s _ _ hacc; simpa using hacc
    | cons m ms ih =>
      intro acc s hnd hmem hacc
      have hm := hmem m (by simp)
      have hms : ∀ x ∈ ms, x ∈ t0Nodes := fun x hx => hmem x (by simp [hx])
      have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      have hrec := ih _ _ hnd' hms (add_holds hacc (hnode_holds m hm))
      have hsum_eq : s + ∑ x ∈ (m :: ms).toFinset,
            gZ (x % 36) * Real.exp (-(1 / SignCertificate.Z * (x : ℝ))) =
          (s + gZ (m % 36) * Real.exp (-(1 / SignCertificate.Z * (m : ℝ)))) +
            ∑ x ∈ ms.toFinset, gZ (x % 36) * Real.exp (-(1 / SignCertificate.Z * (x : ℝ))) := by
        rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hnot)]; ring
      rw [hsum_eq]; exact hrec
  have hbase := hfold t0Nodes (ofInt 0) 0 t0Nodes_nodup (fun _ h => h) (by simpa using ofInt_holds 0)
  rw [zero_add] at hbase
  have hinvZ : (divOr (ofInt 1) zEnc).holds (1 / SignCertificate.Z) := by
    unfold divOr; simp only [hzPos, ↓reduceDIte]
    simpa using div_holds (Or.inl hzPos) (ofInt_holds 1) zEnc_holds
  have hneg36 : ((ofInt (-36)).mul (divOr (ofInt 1) zEnc)).holds (-(36 * (1 / SignCertificate.Z))) := by
    convert mul_holds (ofInt_holds (-36)) hinvZ using 1; push_cast; ring
  have hden := sub_holds (by simpa using ofInt_holds 1) (expEnc_holds_10 hneg36 hneg_hi hneg_lo)
  have homT : omT.holds ((∑ m ∈ t0Nodes.toFinset, gZ (m % 36) * Real.exp (-(1 / SignCertificate.Z * (m : ℝ)))) /
      (1 - Real.exp (-(36 * (1 / SignCertificate.Z))))) := by
    unfold omT
    dsimp only
    rw [divOr]
    rw [dite_eq_left hden_pos]
    exact div_holds (Or.inl hden_pos) hbase hden
  have htsum_le : (∑' n : minorantTail,
      (minorantQN 1 / minorantQN (n.val % 36)) *
        (1 + z + z * |minorantDN (n.val % 36)|) *
        Real.exp ((1 - (n.val : ℝ)) / z)) ≤ (omT.hi : ℝ) / scale := by
    calc _ ≤ ∑' n : minorantTail, gZ (n.val % 36) * Real.exp (-(1 / SignCertificate.Z * (n.val : ℝ))) :=
          hsum_z.tsum_le_tsum hpt_le hper.1
      _ = _ := hper.2
      _ ≤ (omT.hi : ℝ) / scale := homT.2
  have hlt : (omT.hi : ℝ) / scale < (92 : ℝ) / 10 ^ 30 := by
    have hcast : (omT.hi : ℝ) * (10 ^ 30 : ℝ) < 92 * scale := by exact_mod_cast om_t_scale_lt
    have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
    rw [div_lt_div_iff₀ hs (by positivity : (0 : ℝ) < 10 ^ 30)]
    linarith
  exact lt_of_le_of_lt htsum_le hlt

/-! ### 4. Curvature envelopes (`CertCurv`) -/

/-- The five anchor points `s₀ ∈ {0, 1, 2, 14.5, 23}`. -/
noncomputable def curvAnchor (i : Fin 5) : ℝ :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 29 / 2
  | _ => 23

private lemma sPts_holds (i : Fin 5) : (sPts.getD i.val (ofInt 0)).holds (curvAnchor i) := by
  fin_cases i
  · simpa [sPts, curvAnchor] using ofInt_holds 0
  · simpa [sPts, curvAnchor] using ofInt_holds 1
  · simpa [sPts, curvAnchor] using ofInt_holds 2
  · simpa [sPts, curvAnchor] using ofRat_holds 29 2 (by decide)
  · simpa [sPts, curvAnchor] using ofInt_holds 23

def curvReady : Bool :=
  (List.range 5).all fun i =>
    let s0 := sPts.getD i (ofInt 0)
    let tStar := if s0.hi = 0 then ofInt 0 else tStarEnc
    let (_, _, _, _, EbT) := envParams hSmall hSmall tStar
    let argT := EbT.neg.mul s0
    let denT := (hSmall.mul hSmall).add (tStar.mul tStar)
    let XkT := divOr bConst denT
    let innerBT := (hSmall.mul hSmall).add ((bConst.sub (((ofInt 2).mul hSmall).mul hSmall)).mul XkT)
    let innerA56 := (tStarEnc.mul tStarEnc).add ((hSmall.sub hSmall).mul (hSmall.sub hSmall))
    decide (0 < denT.lo ∧ 0 ≤ XkT.lo ∧ 0 ≤ innerBT.lo ∧ 0 ≤ innerA56.lo ∧
      argT.hi.natAbs ≤ scale.natAbs * 2 ^ 10 ∧ argT.lo.natAbs ≤ scale.natAbs * 2 ^ 10) &&
    (List.range 16).all fun j =>
      let t := tFreq j
      let (_, _, _, EaH, EbH) := envParams hLarge hSmall t
      let (_, _, _, _, Ebh) := envParams hSmall hSmall t
      let innerAH := (t.mul t).add ((hLarge.sub hSmall).mul (hLarge.sub hSmall))
      let argAH := EaH.neg.mul s0
      let argBH := EbH.neg.mul s0
      let argBh := Ebh.neg.mul s0
      decide (0 ≤ innerAH.lo ∧
        argAH.hi.natAbs ≤ scale.natAbs * 2 ^ 10 ∧ argAH.lo.natAbs ≤ scale.natAbs * 2 ^ 10 ∧
        argBH.hi.natAbs ≤ scale.natAbs * 2 ^ 10 ∧ argBH.lo.natAbs ≤ scale.natAbs * 2 ^ 10 ∧
        argBh.hi.natAbs ≤ scale.natAbs * 2 ^ 10 ∧ argBh.lo.natAbs ≤ scale.natAbs * 2 ^ 10)

set_option maxHeartbeats 0 in
theorem curv_ready : curvReady = true := by decide +kernel

/-- Certified finite-column curvature bound at anchor `i : Fin 5` for any pair `idx₁, idx₂ : Fin 22`. -/
theorem valL_bound_pair (i : Fin 5) (idx₁ idx₂ : Fin 22) :
    (1 / 2 : ℝ) *
      ((∑ j : Fin 16,
          (Real.pi * Real.sqrt (minorantAtom (j.val : ℤ) ^ 2 + ((minorantHH : ℝ) - minorantH) ^ 2)) ^ 2 *
            Real.exp (-(Real.pi * ((minorantHH : ℝ) - minorantH) * curvAnchor i)) * ‖realLCol idx₁ j‖) +
       (∑ j : Fin 16,
          (waveDamp (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ))) ^ 2 *
            Real.sqrt (waveX (minorantHH : ℝ) (minorantAtom (j.val : ℤ))) *
            Real.exp (-(waveE (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * curvAnchor i)) *
            ‖realLCol idx₂ j‖)) ≤
      SignCertificate.finiteCurv i.val := by
  have hi_r := List.all_eq_true.mp curv_ready i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.and_eq_true] at hi_r
  have hj_all := List.all_eq_true.mp hi_r.2
  have hs0 := sPts_holds i
  have hrowA (j : Fin 16) :
      (curvRowA (sPts.getD i.val (ofInt 0)) j.val).holds
        ((Real.pi * Real.sqrt (minorantAtom (j.val : ℤ) ^ 2 + ((minorantHH : ℝ) - minorantH) ^ 2)) ^ 2 *
          Real.exp (-(Real.pi * ((minorantHH : ℝ) - minorantH) * curvAnchor i))) := by
    have hjr := hj_all j.val (List.mem_range.mpr j.isLt)
    simp only [decide_eq_true_eq] at hjr
    have hda := envParams_da_holds hLarge hSmall (tFreq j.val) hLarge_holds (tFreq_holds j.val) hjr.1
    have hEa := envParams_Ea_holds hLarge hSmall (tFreq j.val) hLarge_holds
    have harg := mul_holds (neg_holds hEa) hs0
    have hexp := expEnc_holds_10 harg hjr.2.1 hjr.2.2.1
    simpa [curvRowA, pow_two, neg_mul] using mul_holds (mul_holds hda hda) hexp
  have hrowB (j : Fin 16) :
      (curvRowB (sPts.getD i.val (ofInt 0)) j.val).holds
        ((waveDamp (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ))) ^ 2 *
          Real.sqrt (waveX (minorantHH : ℝ) (minorantAtom (j.val : ℤ))) *
          Real.exp (-(waveE (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * curvAnchor i))) := by
    have hjr := hj_all j.val (List.mem_range.mpr j.isLt)
    simp only [decide_eq_true_eq] at hjr
    have htj := List.all_eq_true.mp tailJet_ready_Hh j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htj
    have hell := envParams_ell_holds hLarge (tFreq j.val) hLarge_holds (tFreq_holds j.val) htj.1.1 htj.1.2.1
    have hdb := envParams_db_holds hLarge hSmall (tFreq j.val) hLarge_holds hSmall_holds
      (tFreq_holds j.val) htj.1.1 htj.1.2.2.1
    have hEb := envParams_Eb_holds hLarge hSmall (tFreq j.val) hLarge_holds hSmall_holds
      (tFreq_holds j.val) htj.1.1
    have hexp := expEnc_holds_10 (mul_holds (neg_holds hEb) hs0) hjr.2.2.2.1 hjr.2.2.2.2.1
    simpa [curvRowB, envParams, pow_two, neg_mul] using mul_holds (mul_holds (mul_holds hdb hdb) hell) hexp
  have hdotA := dotCol_fin16_holds _ _ hrowA (mAbsCols.getD idx₁.val []) (fun j => ‖realLCol idx₁ j‖)
    (fun j => mAbsCols_holds idx₁ j)
  have hdotB := dotCol_fin16_holds _ _ hrowB (mAbsCols.getD idx₂.val []) (fun j => ‖realLCol idx₂ j‖)
    (fun j => mAbsCols_holds idx₂ j)
  have hmem₁ := mAbsCols_mem idx₁
  have hmem₂ := mAbsCols_mem idx₂
  have hmaxA := encMax_foldl_hi_le (ofInt 0)
    (mAbsCols.map (dotCol ((List.range 16).map fun j => curvRowA (sPts.getD i.val (ofInt 0)) j)))
    (dotCol ((List.range 16).map fun j => curvRowA (sPts.getD i.val (ofInt 0)) j) (mAbsCols.getD idx₁.val []))
    (List.mem_map_of_mem hmem₁)
  have hmaxB := encMax_foldl_hi_le (ofInt 0)
    (mAbsCols.map (dotCol ((List.range 16).map fun j => curvRowB (sPts.getD i.val (ofInt 0)) j)))
    (dotCol ((List.range 16).map fun j => curvRowB (sPts.getD i.val (ofInt 0)) j) (mAbsCols.getD idx₂.val []))
    (List.mem_map_of_mem hmem₂)
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hA_le : _ ≤ ((dotMAbs ((List.range 16).map fun j => curvRowA (sPts.getD i.val (ofInt 0)) j)).hi : ℝ) / scale :=
    hdotA.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hmaxA) hs.le)
  have hB_le : _ ≤ ((dotMAbs ((List.range 16).map fun j => curvRowB (sPts.getD i.val (ofInt 0)) j)).hi : ℝ) / scale :=
    hdotB.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hmaxB) hs.le)
  have hhi_holds (E : Enclosure) : E.holds ((E.hi : ℝ) / scale) :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast E.lo_le_hi) hs.le, le_rfl⟩
  have hval_hi := (mul_holds (add_holds
    (hhi_holds (dotMAbs ((List.range 16).map fun j => curvRowA (sPts.getD i.val (ofInt 0)) j)))
    (hhi_holds (dotMAbs ((List.range 16).map fun j => curvRowB (sPts.getD i.val (ofInt 0)) j))))
    (ofRat_holds 1 2 (by decide))).2
  unfold SignCertificate.finiteCurv SignCertificate.upper SignCertificate.threshold valL
  linarith

/-- Certified finite-column curvature bound at anchor `i : Fin 5` for every `idx : Fin 22`. -/
theorem valL_bound (i : Fin 5) (idx : Fin 22) :
    (1 / 2 : ℝ) *
      ((∑ j : Fin 16,
          (Real.pi * Real.sqrt (minorantAtom (j.val : ℤ) ^ 2 + ((minorantHH : ℝ) - minorantH) ^ 2)) ^ 2 *
            Real.exp (-(Real.pi * ((minorantHH : ℝ) - minorantH) * curvAnchor i)) * ‖realLCol idx j‖) +
       (∑ j : Fin 16,
          (waveDamp (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ))) ^ 2 *
            Real.sqrt (waveX (minorantHH : ℝ) (minorantAtom (j.val : ℤ))) *
            Real.exp (-(waveE (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * curvAnchor i)) *
            ‖realLCol idx j‖)) ≤
      SignCertificate.finiteCurv i.val :=
  valL_bound_pair i idx idx

/-- Certified constant-column curvature bound at anchor `i : Fin 5`. -/
theorem valC_bound (i : Fin 5) :
    (1 / 2 : ℝ) *
      ∑ j : Fin 16,
        (waveDamp (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ))) ^ 2 *
          Real.sqrt (waveX (minorantH : ℝ) (minorantAtom (j.val : ℤ))) *
          Real.exp (-(waveE (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * curvAnchor i)) *
          ‖foldWeight (j.val : ℤ) * minorantPCoeff (j.val : ℤ)‖ ≤
      SignCertificate.constCurv i.val := by
  have hi_r := List.all_eq_true.mp curv_ready i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.and_eq_true] at hi_r
  have hj_all := List.all_eq_true.mp hi_r.2
  have hs0 := sPts_holds i
  have hrowC (j : Fin 16) :
      (curvRowCb (sPts.getD i.val (ofInt 0)) j.val).holds
        ((waveDamp (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ))) ^ 2 *
          Real.sqrt (waveX (minorantH : ℝ) (minorantAtom (j.val : ℤ))) *
          Real.exp (-(waveE (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j.val : ℤ)) * curvAnchor i))) := by
    have hjr := hj_all j.val (List.mem_range.mpr j.isLt)
    simp only [decide_eq_true_eq] at hjr
    have htj := List.all_eq_true.mp tailJet_ready_hh j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htj
    have hell := envParams_ell_holds hSmall (tFreq j.val) hSmall_holds (tFreq_holds j.val) htj.1.1 htj.1.2.1
    have hdb := envParams_db_holds hSmall hSmall (tFreq j.val) hSmall_holds hSmall_holds
      (tFreq_holds j.val) htj.1.1 htj.1.2.2.1
    have hEb := envParams_Eb_holds hSmall hSmall (tFreq j.val) hSmall_holds hSmall_holds
      (tFreq_holds j.val) htj.1.1
    have hexp := expEnc_holds_10 (mul_holds (neg_holds hEb) hs0) hjr.2.2.2.2.2.1 hjr.2.2.2.2.2.2
    simpa [curvRowCb, envParams, pow_two, neg_mul] using mul_holds (mul_holds (mul_holds hdb hdb) hell) hexp
  have hdot := dotCol_fin16_holds _ _ hrowC vAbsCol
    (fun j => ‖foldWeight (j.val : ℤ) * minorantPCoeff (j.val : ℤ)‖) vAbsCol_holds
  have hval := mul_holds hdot (ofRat_holds 1 2 (by decide))
  unfold SignCertificate.constCurv SignCertificate.upper SignCertificate.threshold valC
  linarith [hval.2]

/-- Monotonicity of the transformed tail curvature kernel on `t ∈ [0, 5/6]`:
for `s₀ = 0` it is maximized at `t = 0`; for `s₀ ≥ 1` it is maximized at `t = 5/6`. -/
private lemma tail_kernel_le_endpoint (s0 t : ℝ) (ht0 : 0 ≤ t) (ht56 : t ≤ 5 / 6)
    (hs0 : s0 = 0 ∨ 1 ≤ s0) :
    (waveDamp (minorantH : ℝ) (minorantH : ℝ) t) ^ 2 *
        Real.sqrt (waveX (minorantH : ℝ) t) *
        Real.exp (-(waveE (minorantH : ℝ) (minorantH : ℝ) t * s0)) ≤
      let tStar : ℝ := if s0 = 0 then 0 else 5 / 6
      (waveDamp (minorantH : ℝ) (minorantH : ℝ) tStar) ^ 2 *
        Real.sqrt (waveX (minorantH : ℝ) tStar) *
        Real.exp (-(waveE (minorantH : ℝ) (minorantH : ℝ) tStar * s0)) := by
  set h : ℝ := (minorantH : ℝ)
  set B : ℝ := (minorantB : ℝ)
  have hh : h = 17 / 50 := by norm_num [h, minorantH]
  have hB : B = 4 / 3 := by norm_num [B, minorantB]
  have hB2h : 0 < B - 2 * h ^ 2 := by rw [hh, hB]; norm_num
  have hXpos (u : ℝ) : 0 < waveX h u := by
    unfold waveX; rw [show (minorantB : ℝ) = B from rfl, hh, hB]; positivity
  have hX_mono : waveX h (5 / 6) ≤ waveX h t ∧ waveX h t ≤ waveX h 0 := by
    unfold waveX
    have h1 : h ^ 2 + (0 : ℝ) ^ 2 ≤ h ^ 2 + t ^ 2 := by nlinarith
    have h2 : h ^ 2 + t ^ 2 ≤ h ^ 2 + (5 / 6 : ℝ) ^ 2 := by nlinarith
    have h0pos : 0 < h ^ 2 + (0 : ℝ) ^ 2 := by rw [hh]; positivity
    have htpos : 0 < h ^ 2 + t ^ 2 := by rw [hh]; positivity
    have hBpos : 0 < B := by rw [hB]; positivity
    exact ⟨div_le_div_of_nonneg_left hBpos.le htpos h2,
      div_le_div_of_nonneg_left hBpos.le h0pos h1⟩
  have hform (u : ℝ) :
      (waveDamp h h u) ^ 2 * Real.sqrt (waveX h u) * Real.exp (-(waveE h h u * s0)) =
        Real.pi ^ 2 * ((h ^ 2 + (B - 2 * h ^ 2) * waveX h u) * Real.sqrt (waveX h u) *
          Real.exp (-(Real.pi * h * (waveX h u - 1) * s0))) := by
    unfold waveDamp waveE
    have hrad : 0 ≤ h ^ 2 + (B - 2 * h * h) * waveX h u := by
      have := hXpos u; rw [show 2 * h * h = 2 * h ^ 2 by ring]; nlinarith
    rw [mul_pow, Real.sq_sqrt hrad]
    have h1 : h ^ 2 + (B - 2 * h * h) * waveX h u = h ^ 2 + (B - 2 * h ^ 2) * waveX h u := by ring
    have h2 : -(Real.pi * (h * waveX h u - h) * s0) = -(Real.pi * h * (waveX h u - 1) * s0) := by ring
    change Real.pi ^ 2 * (h ^ 2 + (B - 2 * h * h) * waveX h u) * Real.sqrt (waveX h u) *
      Real.exp (-(Real.pi * (h * waveX h u - h) * s0)) = _
    rw [h1, h2]; ring
  rcases hs0 with rfl | hs1
  · dsimp only
    rw [if_pos rfl]
    change (waveDamp h h t) ^ 2 * Real.sqrt (waveX h t) * Real.exp (-(waveE h h t * 0)) ≤
      (waveDamp h h 0) ^ 2 * Real.sqrt (waveX h 0) * Real.exp (-(waveE h h 0 * 0))
    rw [hform t, hform 0]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Real.pi)
    have hXle := hX_mono.2
    have hsq := Real.sqrt_le_sqrt hXle
    have hlin : h ^ 2 + (B - 2 * h ^ 2) * waveX h t ≤ h ^ 2 + (B - 2 * h ^ 2) * waveX h 0 := by
      nlinarith
    exact mul_le_mul hlin hsq (Real.sqrt_nonneg _) (by have := hXpos 0; nlinarith)
  · have hne : s0 ≠ 0 := by linarith
    dsimp only
    rw [if_neg hne]
    change (waveDamp h h t) ^ 2 * Real.sqrt (waveX h t) * Real.exp (-(waveE h h t * s0)) ≤
      (waveDamp h h (5 / 6)) ^ 2 * Real.sqrt (waveX h (5 / 6)) * Real.exp (-(waveE h h (5 / 6) * s0))
    rw [hform t, hform (5 / 6)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Real.pi)
    let g : ℝ → ℝ := fun X =>
      (h ^ 2 + (B - 2 * h ^ 2) * X) * Real.sqrt X * Real.exp (-(Real.pi * h * (X - 1) * s0))
    have hX56_gt : (16 : ℝ) / 10 < waveX h (5 / 6) := by
      unfold waveX; rw [show (minorantB : ℝ) = B from rfl, hh, hB]; norm_num
    have hderiv_nonpos : ∀ X ∈ Set.Icc (waveX h (5 / 6)) (waveX h 0),
        HasDerivAt g
          (((B - 2 * h ^ 2) * Real.sqrt X + (h ^ 2 + (B - 2 * h ^ 2) * X) * (2 * Real.sqrt X)⁻¹ -
              (h ^ 2 + (B - 2 * h ^ 2) * X) * Real.sqrt X * (Real.pi * h * s0)) *
            Real.exp (-(Real.pi * h * (X - 1) * s0))) X ∧
        ((B - 2 * h ^ 2) * Real.sqrt X + (h ^ 2 + (B - 2 * h ^ 2) * X) * (2 * Real.sqrt X)⁻¹ -
            (h ^ 2 + (B - 2 * h ^ 2) * X) * Real.sqrt X * (Real.pi * h * s0)) *
          Real.exp (-(Real.pi * h * (X - 1) * s0)) ≤ 0 := by
      intro X hX
      have hXgt : (16 : ℝ) / 10 < X := lt_of_lt_of_le hX56_gt hX.1
      have hX0 : 0 < X := by linarith
      have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
      have hd1 : HasDerivAt (fun x => h ^ 2 + (B - 2 * h ^ 2) * x) (B - 2 * h ^ 2) X := by
        simpa using ((hasDerivAt_id X).const_mul (B - 2 * h ^ 2)).const_add (h ^ 2)
      have hd2 : HasDerivAt Real.sqrt (2 * Real.sqrt X)⁻¹ X := by
        simpa [one_div] using Real.hasDerivAt_sqrt hX0.ne'
      have hd3 : HasDerivAt (fun x => Real.exp (-(Real.pi * h * (x - 1) * s0)))
          (Real.exp (-(Real.pi * h * (X - 1) * s0)) * (-(Real.pi * h * s0))) X := by
        have hlin : HasDerivAt (fun x => -(Real.pi * h * (x - 1) * s0)) (-(Real.pi * h * s0)) X := by
          exact (((hasDerivAt_id X).sub_const 1).const_mul (Real.pi * h) |>.mul_const s0 |>.fun_neg).congr_deriv (by ring)
        exact hlin.exp
      have hd := (hd1.fun_mul hd2).fun_mul hd3
      refine ⟨hd.congr_deriv (by ring), ?_⟩
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      have hpi : (314 : ℝ) / 100 < Real.pi := by linarith [Real.pi_gt_d2]
      have hphs : (106 : ℝ) / 100 < Real.pi * h * s0 := by rw [hh]; nlinarith
      have hmul : 0 < 2 * Real.sqrt X := by positivity
      suffices h2 : (2 * Real.sqrt X) *
          ((B - 2 * h ^ 2) * Real.sqrt X + (h ^ 2 + (B - 2 * h ^ 2) * X) * (2 * Real.sqrt X)⁻¹ -
            (h ^ 2 + (B - 2 * h ^ 2) * X) * Real.sqrt X * (Real.pi * h * s0)) ≤ 0 by
        nlinarith
      have hsimp : (2 * Real.sqrt X) *
          ((B - 2 * h ^ 2) * Real.sqrt X + (h ^ 2 + (B - 2 * h ^ 2) * X) * (2 * Real.sqrt X)⁻¹ -
            (h ^ 2 + (B - 2 * h ^ 2) * X) * Real.sqrt X * (Real.pi * h * s0)) =
          3 * (B - 2 * h ^ 2) * X + h ^ 2 - 2 * X * (h ^ 2 + (B - 2 * h ^ 2) * X) * (Real.pi * h * s0) := by
        field_simp [hsq_pos.ne']
        rw [Real.sq_sqrt hX0.le]; ring
      rw [hsimp]
      have hposQ : 0 ≤ 2 * X * (h ^ 2 + (B - 2 * h ^ 2) * X) := by
        rw [hh, hB]; positivity
      have hstep : 2 * X * (h ^ 2 + (B - 2 * h ^ 2) * X) * ((106 : ℝ) / 100) ≤
          2 * X * (h ^ 2 + (B - 2 * h ^ 2) * X) * (Real.pi * h * s0) :=
        mul_le_mul_of_nonneg_left hphs.le hposQ
      rw [hh, hB] at hstep ⊢
      nlinarith
    have hanti : AntitoneOn g (Set.Icc (waveX h (5 / 6)) (waveX h 0)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · intro X hX; exact (hderiv_nonpos X hX).1.continuousAt.continuousWithinAt
      · intro X hX; exact (hderiv_nonpos X (interior_subset hX)).1.differentiableAt.differentiableWithinAt
      · intro X hX
        rw [(hderiv_nonpos X (interior_subset hX)).1.deriv]
        exact (hderiv_nonpos X (interior_subset hX)).2
    exact hanti ⟨le_rfl, hX_mono.1.trans hX_mono.2⟩ hX_mono hX_mono.1

private lemma sPts_hi_eq_zero_iff (i : Fin 5) :
    ((sPts.getD i.val (ofInt 0)).hi = 0) ↔ (curvAnchor i = 0) := by
  have h0 : (ofInt 0).hi = 0 := by unfold ofInt; simp
  have h1 : (ofInt 1).hi ≠ 0 := by unfold ofInt; exact (mul_pos (by decide) scale_pos).ne'
  have h2 : (ofInt 2).hi ≠ 0 := by unfold ofInt; exact (mul_pos (by decide) scale_pos).ne'
  have h3 : (ofRat 29 2 (by decide)).hi ≠ 0 := by
    unfold ofRat; dsimp only; have := scale_pos; omega
  have h4 : (ofInt 23).hi ≠ 0 := by unfold ofInt; exact (mul_pos (by decide) scale_pos).ne'
  fin_cases i
  · simp [sPts, curvAnchor, h0]
  · simp [sPts, curvAnchor, h1]
  · simp [sPts, curvAnchor, h2]
  · simp [sPts, curvAnchor, h3]
  · simp [sPts, curvAnchor, h4]

/-- Certified tail curvature bound at anchor `i : Fin 5` for any pair `t₁, t₂ ∈ [0, 5/6]`. -/
theorem valT_bound_pair (i : Fin 5) {t₁ t₂ : ℝ} (ht10 : 0 ≤ t₁) (ht156 : t₁ ≤ 5 / 6)
    (ht20 : 0 ≤ t₂) (ht256 : t₂ ≤ 5 / 6) :
    60 * ((Real.pi * t₁) ^ 2 +
      (waveDamp (minorantH : ℝ) (minorantH : ℝ) t₂) ^ 2 *
        Real.sqrt (waveX (minorantH : ℝ) t₂) *
        Real.exp (-(waveE (minorantH : ℝ) (minorantH : ℝ) t₂ * curvAnchor i))) ≤
      SignCertificate.tailCurv i.val := by
  have hs0_cases : curvAnchor i = 0 ∨ 1 ≤ curvAnchor i := by
    fin_cases i <;> simp [curvAnchor] <;> norm_num
  have hda_le : (Real.pi * t₁) ^ 2 ≤ (Real.pi * (5 / 6 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le ht10) (mul_le_mul_of_nonneg_left ht156 Real.pi_pos.le) 2
  have hker_le := tail_kernel_le_endpoint (curvAnchor i) t₂ ht20 ht256 hs0_cases
  have hi_r := List.all_eq_true.mp curv_ready i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi_r
  obtain ⟨hdenT, hXkT, hB_T, hA56, harg_hi, harg_lo⟩ := hi_r.1
  have hs0 := sPts_holds i
  have htStar56 : tStarEnc.holds (5 / 6 : ℝ) := by
    unfold tStarEnc; simpa using ofRat_holds 5 6 (by decide)
  have hda56 : (envParams hSmall hSmall tStarEnc).2.1.holds (Real.pi * (5 / 6 : ℝ)) := by
    have h := envParams_da_holds hSmall hSmall tStarEnc hSmall_holds htStar56 hA56
    simpa [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 6)] using h
  have hcond_eq := sPts_hi_eq_zero_iff i
  have htStar_holds : (if (sPts.getD i.val (ofInt 0)).hi = 0 then ofInt 0 else tStarEnc).holds
      (if curvAnchor i = 0 then (0 : ℝ) else 5 / 6) := by
    by_cases h0 : (sPts.getD i.val (ofInt 0)).hi = 0
    · rw [if_pos h0, if_pos (hcond_eq.mp h0)]; simpa using ofInt_holds 0
    · rw [if_neg h0, if_neg (fun hc => h0 (hcond_eq.mpr hc))]; exact htStar56
  let tStarE := if (sPts.getD i.val (ofInt 0)).hi = 0 then ofInt 0 else tStarEnc
  let tStarR : ℝ := if curvAnchor i = 0 then 0 else 5 / 6
  have hellT := envParams_ell_holds hSmall tStarE hSmall_holds htStar_holds hdenT hXkT
  have hdbT := envParams_db_holds hSmall hSmall tStarE hSmall_holds hSmall_holds htStar_holds hdenT hB_T
  have hEbT := envParams_Eb_holds hSmall hSmall tStarE hSmall_holds hSmall_holds htStar_holds hdenT
  have hexpT := expEnc_holds_10 (mul_holds (neg_holds hEbT) hs0) harg_hi harg_lo
  have htermT : ((((envParams hSmall hSmall tStarE).2.2.1.mul (envParams hSmall hSmall tStarE).2.2.1).mul
      (envParams hSmall hSmall tStarE).1).mul
      (expEnc ((envParams hSmall hSmall tStarE).2.2.2.2.neg.mul (sPts.getD i.val (ofInt 0))))).holds
      ((waveDamp (minorantH : ℝ) (minorantH : ℝ) tStarR) ^ 2 *
        Real.sqrt (waveX (minorantH : ℝ) tStarR) *
        Real.exp (-(waveE (minorantH : ℝ) (minorantH : ℝ) tStarR * curvAnchor i))) := by
    simpa [envParams, pow_two, neg_mul] using mul_holds (mul_holds (mul_holds hdbT hdbT) hellT) hexpT
  have hval := mul_holds (ofInt_holds 60) (add_holds (mul_holds hda56 hda56) htermT)
  unfold SignCertificate.tailCurv SignCertificate.upper SignCertificate.threshold
  have hval_le : 60 * ((Real.pi * (5 / 6 : ℝ)) ^ 2 +
      (waveDamp (minorantH : ℝ) (minorantH : ℝ) tStarR) ^ 2 *
        Real.sqrt (waveX (minorantH : ℝ) tStarR) *
        Real.exp (-(waveE (minorantH : ℝ) (minorantH : ℝ) tStarR * curvAnchor i))) ≤
      ((valT (sPts.getD i.val (ofInt 0))).hi : ℝ) / scale := by
    simpa [valT, tStarE, pow_two] using hval.2
  linarith [hker_le, hda_le, hval_le]

/-- Certified tail curvature bound at anchor `i : Fin 5` for every `t ∈ [0, 5/6]`. -/
theorem valT_bound (i : Fin 5) {t : ℝ} (ht0 : 0 ≤ t) (ht56 : t ≤ 5 / 6) :
    60 * ((Real.pi * t) ^ 2 +
      (waveDamp (minorantH : ℝ) (minorantH : ℝ) t) ^ 2 *
        Real.sqrt (waveX (minorantH : ℝ) t) *
        Real.exp (-(waveE (minorantH : ℝ) (minorantH : ℝ) t * curvAnchor i))) ≤
      SignCertificate.tailCurv i.val :=
  valT_bound_pair i ht0 ht56 ht0 ht56

end Hyperu.Minorant
