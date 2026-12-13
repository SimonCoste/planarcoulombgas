module

public import Hyperu.Minorant.CertBoundsSoundness
public import Hyperu.Minorant.CellComparison
public import Hyperu.Minorant.WaveTaylor

@[expose] public section

/-!
# Soundness of `CertSign` (Taylor remainders and half-cell sign polynomials)

Connects the interval arithmetic in `CertSign.lean` to the real spectral waves
of the finite comparator and to `SignCertificate.CellPolynomials`:
1. `buildT1T2_holds`: `PowersHold` for `(buildT1T2 m Y).1` and `(buildT1T2 m Y).2`
   representing the degree-20 Taylor polynomials of the comparator deleted jets.
2. `cellPolynomials_holds`: `SignCertificate.CellPolynomials` for all 14 cells
   (including the ordinary patches and the 4 exceptional rows).
3. `trem_bound`: `|jetQuot (compWaveSumᵢ e) m (m + y*t) - compWaveJetPolyᵢ e m (y*t)| ≤ upper (trem m Y)`
   for every `e : SignCertificate.Parameters`, `(m, Y) ∈ cells`, `Y.holds y`, `t ∈ [0, 1]`, `y*t ≠ 0`.
-/

open Complex (I)
open Hyperu.Minorant.Enclosure Finset

noncomputable section
namespace Hyperu.Minorant

/-! ### 1. Real wave parameters and spectral coefficients -/

def realWaveWa (κ : ℝ) (j : ℕ) : ℂ :=
  ⟨-Real.pi * (κ - (minorantH : ℝ)), Real.pi * minorantAtom (j : ℤ)⟩

def realWaveWb (κ : ℝ) (j : ℕ) : ℂ :=
  I * Real.pi * waveZeta κ (minorantH : ℝ) (minorantAtom (j : ℤ))

def realWaveLam (κ : ℝ) (j : ℕ) : ℂ :=
  waveLambda κ (minorantAtom (j : ℤ))

lemma re_realWaveWa (κ : ℝ) (j : ℕ) :
    (realWaveWa κ j).re = -(Real.pi * (κ - (minorantH : ℝ))) := by
  simp [realWaveWa]

lemma re_realWaveWb (κ : ℝ) (j : ℕ) :
    (realWaveWb κ j).re = -waveE κ (minorantH : ℝ) (minorantAtom (j : ℤ)) := by
  simp only [realWaveWb, waveZeta, waveE, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
    zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add]
  ring

lemma norm_realWaveWa (κ : ℝ) (j : ℕ) :
    ‖realWaveWa κ j‖ = Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [realWaveWa]
  have h1 : (-Real.pi * (κ - (minorantH : ℝ))) * (-Real.pi * (κ - (minorantH : ℝ))) +
      (Real.pi * minorantAtom (j : ℤ)) * (Real.pi * minorantAtom (j : ℤ)) =
      Real.pi ^ 2 * ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]

lemma norm_realWaveWb {κ : ℝ} (hκ : κ ≠ 0) (j : ℕ) :
    ‖realWaveWb κ j‖ = waveDamp κ (minorantH : ℝ) (minorantAtom (j : ℤ)) :=
  wave_phase_curvature hκ (minorantH : ℝ) (minorantAtom (j : ℤ))

lemma norm_realWaveLam {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    ‖realWaveLam κ j‖ = Real.sqrt (waveX κ (minorantAtom (j : ℤ))) := by
  unfold realWaveLam waveLambda waveX
  have hden : 0 < κ ^ 2 + (minorantAtom (j : ℤ)) ^ 2 := by positivity
  rw [norm_div, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    one_mul, zero_add]
  have hnorm_den : ‖(triB : ℂ) * ((κ : ℂ) ^ 2 + ((minorantAtom (j : ℤ) : ℝ) : ℂ) ^ 2)‖ =
      triB * (κ ^ 2 + (minorantAtom (j : ℤ)) ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg triB_pos.le]
    have hcast : ((κ : ℂ) ^ 2 + ((minorantAtom (j : ℤ) : ℝ) : ℂ) ^ 2) =
        ((κ ^ 2 + (minorantAtom (j : ℤ)) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hden.le]
  rw [hnorm_den]
  have hsq : κ * κ + minorantAtom (j : ℤ) * minorantAtom (j : ℤ) = κ ^ 2 + (minorantAtom (j : ℤ)) ^ 2 := by ring
  rw [hsq]
  have hB : (minorantB : ℝ) = 1 / triB ^ 2 := by
    have htb := triB_sq
    have hBval : (minorantB : ℝ) = 4 / 3 := by norm_num [minorantB]
    rw [hBval]; field_simp [triB_ne_zero]; linarith
  rw [hB, div_div, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
    Real.sqrt_mul (sq_nonneg triB), Real.sqrt_sq triB_pos.le]
  have hsqrt_pos : 0 < Real.sqrt (κ ^ 2 + (minorantAtom (j : ℤ)) ^ 2) := Real.sqrt_pos.mpr hden
  field_simp [triB_ne_zero, hsqrt_pos.ne']
  rw [Real.sq_sqrt hden.le]

/-! ### 2. Readiness certificate for `CertSignSoundness` -/

def waveSpecReady (k : Enclosure) (j : ℕ) : Bool :=
  let t := tFreq j
  let denom := (k.mul k).add (t.mul t)
  decide (0 < denom.lo ∧ 0 < (bEnc.mul denom).lo)

def envReadyForCell (k : Enclosure) (yAbs : Enclosure) (m : ℕ) (j : ℕ) : Bool :=
  let t := tFreq j
  let denom := (k.mul k).add (t.mul t)
  let Xk := divOr bConst denom
  let A := (t.mul t).add ((k.sub hSmall).mul (k.sub hSmall))
  let B := (hSmall.mul hSmall).add ((bConst.sub (((ofInt 2).mul k).mul hSmall)).mul Xk)
  let (_, da, db, Ea, Eb) := envParams k hSmall t
  let argA := (Ea.mul (ofInt (m : ℤ))).neg
  let argB := (Eb.mul (ofInt (m : ℤ))).neg
  decide (0 < denom.lo ∧ 0 ≤ Xk.lo ∧ 0 ≤ A.lo ∧ 0 ≤ B.lo ∧
    argA.hi.natAbs ≤ scale.natAbs * 2 ^ 10 ∧ argA.lo.natAbs ≤ scale.natAbs * 2 ^ 10 ∧
    argB.hi.natAbs ≤ scale.natAbs * 2 ^ 10 ∧ argB.lo.natAbs ≤ scale.natAbs * 2 ^ 10 ∧
    0 < (fact23.mul ((ofInt 1).sub ((yAbs.mul da).mul inv24))).lo ∧
    0 < (fact23.mul ((ofInt 1).sub ((yAbs.mul db).mul inv24))).lo)

def cellCexpReady (m : ℕ) (k : Enclosure) (j : ℕ) : Bool :=
  let (wa, wb, _) := waveSpec k j
  cexpReady (wa.smul (ofInt (m : ℤ))) && cexpReady (wb.smul (ofInt (m : ℤ)))

def signSoundReady : Bool :=
  (List.range 16).all (fun j => waveSpecReady hLarge j && waveSpecReady hSmall j) &&
  cells.all (fun (m, y) =>
    (List.range 16).all (fun j =>
      cellCexpReady m hLarge j && cellCexpReady m hSmall j &&
      envReadyForCell hLarge y.abs m j && envReadyForCell hSmall y.abs m j)) &&
  decide (0 < ((ofInt 2).mul zEnc).lo)

private lemma waveSpec_hLarge_eq (j : ℕ) (hj : j < 16) :
    waveSpec hLarge j = specsHLit.getD j (zeroC, zeroC, zeroC) := by
  rw [← specsH_eq]; unfold specsH; simp [List.getD_eq_getElem?_getD, hj]

private lemma waveSpec_hSmall_eq (j : ℕ) (hj : j < 16) :
    waveSpec hSmall j = specsHhLit.getD j (zeroC, zeroC, zeroC) := by
  rw [← specsHh_eq]; unfold specsHh; simp [List.getD_eq_getElem?_getD, hj]

private lemma envParams_hLarge_eq (j : ℕ) (hj : j < 16) :
    envParams hLarge hSmall (tFreq j) = envLSLit.getD j envZero := by
  rw [← envLS_eq]; simp [List.getD_eq_getElem?_getD, hj]

private lemma envParams_hSmall_eq (j : ℕ) (hj : j < 16) :
    envParams hSmall hSmall (tFreq j) = envSSLit.getD j envZero := by
  rw [← envSS_eq]; simp [List.getD_eq_getElem?_getD, hj]

private def cellCexpReadyFast (m : ℕ) (specs : List SpecTriple) (j : ℕ) : Bool :=
  let (wa, wb, _) := specs.getD j (zeroC, zeroC, zeroC)
  cexpReady (wa.smul (ofInt (m : ℤ))) && cexpReady (wb.smul (ofInt (m : ℤ)))

private def envReadyForCellFast (k : Enclosure) (envs : List EnvTuple) (yAbs : Enclosure) (m : ℕ) (j : ℕ) : Bool :=
  let t := tFreq j
  let denom := (k.mul k).add (t.mul t)
  let Xk := divOr bConst denom
  let A := (t.mul t).add ((k.sub hSmall).mul (k.sub hSmall))
  let B := (hSmall.mul hSmall).add ((bConst.sub (((ofInt 2).mul k).mul hSmall)).mul Xk)
  let (_, da, db, Ea, Eb) := envs.getD j envZero
  let argA := (Ea.mul (ofInt (m : ℤ))).neg
  let argB := (Eb.mul (ofInt (m : ℤ))).neg
  decide (0 < denom.lo ∧ 0 ≤ Xk.lo ∧ 0 ≤ A.lo ∧ 0 ≤ B.lo ∧
    argA.hi.natAbs ≤ scale.natAbs * 2 ^ 10 ∧ argA.lo.natAbs ≤ scale.natAbs * 2 ^ 10 ∧
    argB.hi.natAbs ≤ scale.natAbs * 2 ^ 10 ∧ argB.lo.natAbs ≤ scale.natAbs * 2 ^ 10 ∧
    0 < (fact23.mul ((ofInt 1).sub ((yAbs.mul da).mul inv24))).lo ∧
    0 < (fact23.mul ((ofInt 1).sub ((yAbs.mul db).mul inv24))).lo)

set_option maxHeartbeats 0 in
private theorem signSound_ready : signSoundReady = true := by
  unfold signSoundReady
  have h1 : (List.range 16).all (fun j => waveSpecReady hLarge j && waveSpecReady hSmall j) = true := by
    unfold waveSpecReady; rw [bEnc_eq]; decide +kernel
  have h3 : decide (0 < ((ofInt 2).mul zEnc).lo) = true := by decide +kernel
  have h2 : cells.all (fun (m, y) =>
      (List.range 16).all (fun j =>
        cellCexpReady m hLarge j && cellCexpReady m hSmall j &&
        envReadyForCell hLarge y.abs m j && envReadyForCell hSmall y.abs m j)) = true := by
    rw [List.all_eq_true]
    intro p hp
    rw [List.all_eq_true]
    intro j hj
    have hj16 : j < 16 := List.mem_range.mp hj
    have hceH : cellCexpReady p.1 hLarge j = cellCexpReadyFast p.1 specsHLit j := by
      unfold cellCexpReady cellCexpReadyFast; rw [waveSpec_hLarge_eq j hj16]
    have hceHh : cellCexpReady p.1 hSmall j = cellCexpReadyFast p.1 specsHhLit j := by
      unfold cellCexpReady cellCexpReadyFast; rw [waveSpec_hSmall_eq j hj16]
    have henvH : envReadyForCell hLarge p.2.abs p.1 j = envReadyForCellFast hLarge envLSLit p.2.abs p.1 j := by
      unfold envReadyForCell envReadyForCellFast; dsimp only; rw [envParams_hLarge_eq j hj16]
    have henvHh : envReadyForCell hSmall p.2.abs p.1 j = envReadyForCellFast hSmall envSSLit p.2.abs p.1 j := by
      unfold envReadyForCell envReadyForCellFast; dsimp only; rw [envParams_hSmall_eq j hj16]
    rw [hceH, hceHh, henvH, henvHh]
    have hall : cells.all (fun (m, y) =>
        (List.range 16).all (fun j =>
          cellCexpReadyFast m specsHLit j && cellCexpReadyFast m specsHhLit j &&
          envReadyForCellFast hLarge envLSLit y.abs m j && envReadyForCellFast hSmall envSSLit y.abs m j)) = true := by
      decide +kernel
    exact (List.all_eq_true.mp (List.all_eq_true.mp hall p hp) j hj)
  rw [h1, h2, h3]
  rfl

/-! ### 3. Soundness of `waveSpec`, `specsH`, `specsHh` -/

private lemma waveSpec_holds {kEnc : Enclosure} {κ : ℝ} (hk : kEnc.holds κ) (j : ℕ)
    (hready : waveSpecReady kEnc j = true) :
    (waveSpec kEnc j).1.holds (realWaveWa κ j) ∧
    (waveSpec kEnc j).2.1.holds (realWaveWb κ j) ∧
    (waveSpec kEnc j).2.2.holds (realWaveLam κ j) := by
  simp only [waveSpecReady, decide_eq_true_eq] at hready
  obtain ⟨hden, hbden⟩ := hready
  have ht := tFreq_holds j
  have hden_h : ((kEnc.mul kEnc).add ((tFreq j).mul (tFreq j))).holds (κ ^ 2 + (minorantAtom (j : ℤ)) ^ 2) := by
    simpa [pow_two] using add_holds (mul_holds hk hk) (mul_holds ht ht)
  have hXk_h : (divOr bConst ((kEnc.mul kEnc).add ((tFreq j).mul (tFreq j)))).holds
      (waveX κ (minorantAtom (j : ℤ))) := by
    unfold divOr; rw [dite_eq_left hden]
    exact div_holds (Or.inl hden) bConst_holds hden_h
  have hbden_h : (bEnc.mul ((kEnc.mul kEnc).add ((tFreq j).mul (tFreq j)))).holds
      (triB * (κ ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) :=
    mul_holds bEnc_holds hden_h
  have hlam_re : (divOr kEnc (bEnc.mul ((kEnc.mul kEnc).add ((tFreq j).mul (tFreq j))))).holds
      (κ / (triB * (κ ^ 2 + (minorantAtom (j : ℤ)) ^ 2))) := by
    unfold divOr; rw [dite_eq_left hbden]
    exact div_holds (Or.inl hbden) hk hbden_h
  have hlam_im : (divOr (tFreq j) (bEnc.mul ((kEnc.mul kEnc).add ((tFreq j).mul (tFreq j))))).holds
      (minorantAtom (j : ℤ) / (triB * (κ ^ 2 + (minorantAtom (j : ℤ)) ^ 2))) := by
    unfold divOr; rw [dite_eq_left hbden]
    exact div_holds (Or.inl hbden) ht hbden_h
  have hlam_eq : realWaveLam κ j =
      ⟨κ / (triB * (κ ^ 2 + (minorantAtom (j : ℤ)) ^ 2)),
       minorantAtom (j : ℤ) / (triB * (κ ^ 2 + (minorantAtom (j : ℤ)) ^ 2))⟩ := by
    have hdenC : (triB : ℂ) * ((κ : ℂ) ^ 2 + ((minorantAtom (j : ℤ) : ℝ) : ℂ) ^ 2) =
        ((triB * (κ ^ 2 + (minorantAtom (j : ℤ)) ^ 2) : ℝ) : ℂ) := by push_cast; ring
    apply Complex.ext
    · unfold realWaveLam waveLambda; rw [hdenC, Complex.div_ofReal_re]; simp
    · unfold realWaveLam waveLambda; rw [hdenC, Complex.div_ofReal_im]; simp
  have hzeta_re : (((tFreq j).mul (divOr bConst ((kEnc.mul kEnc).add ((tFreq j).mul (tFreq j))))).neg).holds
      (-(minorantAtom (j : ℤ) * waveX κ (minorantAtom (j : ℤ)))) :=
    neg_holds (mul_holds ht hXk_h)
  have hzeta_im : ((kEnc.mul (divOr bConst ((kEnc.mul kEnc).add ((tFreq j).mul (tFreq j))))).sub hSmall).holds
      (κ * waveX κ (minorantAtom (j : ℤ)) - (minorantH : ℝ)) :=
    sub_holds (mul_holds hk hXk_h) hSmall_holds
  have hwb_eq : realWaveWb κ j =
      ⟨-Real.pi * (κ * waveX κ (minorantAtom (j : ℤ)) - (minorantH : ℝ)),
       Real.pi * (-(minorantAtom (j : ℤ) * waveX κ (minorantAtom (j : ℤ))))⟩ := by
    apply Complex.ext
    · simp only [realWaveWb, waveZeta, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
        zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add]
      ring
    · simp only [realWaveWb, waveZeta, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
        zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add]
      ring
  refine ⟨?_, ?_, ?_⟩
  · unfold waveSpec waveData
    exact ⟨mul_holds (neg_holds piTight_holds) (sub_holds hk hSmall_holds),
      mul_holds piTight_holds ht⟩
  · unfold waveSpec waveData
    rw [hwb_eq]
    exact ⟨mul_holds (neg_holds piTight_holds) hzeta_im,
      mul_holds piTight_holds hzeta_re⟩
  · unfold waveSpec waveData
    rw [hlam_eq]
    exact ⟨hlam_re, hlam_im⟩

/-! ### 4. Soundness of `sa1M`, `sa2M`, `sa1V`, `sa2V` -/

def realVCol (j : Fin 16) : ℂ :=
  foldWeight (j.val : ℤ) * minorantPCoeff (j.val : ℤ)

private lemma list_map_getD_sign {α β : Type*} (f : α → β) (xs : List α) (d1 : α) (d2 : β) (i : ℕ)
    (hi : i < xs.length) :
    (xs.map f).getD i d2 = f (xs.getD i d1) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]

private lemma fin_sum_lt_succ {N : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin N → M)
    (k : ℕ) (hk : k < N) :
    (∑ j : Fin N, if j.val < k + 1 then f j else 0) =
      (∑ j : Fin N, if j.val < k then f j else 0) + f ⟨k, hk⟩ := by
  have hsplit : ∀ j : Fin N,
      (if j.val < k + 1 then f j else 0) =
        (if j.val < k then f j else 0) + (if j = ⟨k, hk⟩ then f j else 0) := by
    intro j
    by_cases h1 : j.val < k
    · have hne : j ≠ ⟨k, hk⟩ := fun h => by
        have hv : j.val = k := congrArg Fin.val h
        omega
      simp [h1, hne, Nat.lt_succ_of_lt h1]
    · by_cases h2 : j = ⟨k, hk⟩
      · have hv : j.val = k := congrArg Fin.val h2
        simp [h1, h2, hv]
      · have hne : j.val ≠ k := fun hv => h2 (Fin.ext hv)
        have hlt : ¬ j.val < k + 1 := by omega
        simp [h1, h2, hlt]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma mColsC_length : mColsC.length = 22 := by
  have hgen : ∀ (f : ℕ → List CEnclosure × List CEnclosure) (ns : List ℕ) (acc : List (List CEnclosure)),
      (ns.foldl (fun a n => let p := f n; a ++ [p.1, p.2]) acc).length = acc.length + 2 * ns.length := by
    intro f ns; induction ns with
    | nil => intro acc; simp
    | cons n ns ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega
  unfold mColsC allColumns
  rw [hgen (fun n => nodeColumns piTight coeffList certKappa n) lNodes []]
  have h11 : lNodes.length = 11 := by decide
  simp [h11]

def realSa1M (j : Fin 16) (c : Fin 8) : ℂ :=
  ∑ k : Fin 22, realLCol k j * (realA1 k.castSucc c : ℂ)

def realSa2M (j : Fin 16) (c : Fin 8) : ℂ :=
  ∑ k : Fin 22, realLCol k j * (realA2 k.castSucc c : ℂ)

def realSa1V (j : Fin 16) (c : Fin 8) : ℂ :=
  realVCol j * (realA1 ⟨22, by decide⟩ c : ℂ)

def realSa2V (j : Fin 16) (c : Fin 8) : ℂ :=
  realVCol j * (realA2 ⟨22, by decide⟩ c : ℂ)

private lemma spectralSlot_holds {K : ℕ} (cols : List (List CEnclosure))
    (aRows : List (List Enclosure)) (hlen : cols.length = K)
    (vCols : Fin K → ℂ) (vA : Fin K → ℝ)
    (j cIdx : ℕ)
    (hcols : ∀ k : Fin K, ((cols.getD k.val []).getD j zeroC).holds (vCols k))
    (hA : ∀ k : Fin K, ((aRows.getD k.val []).getD cIdx (ofInt 0)).holds (vA k)) :
    (spectralSlot cols aRows j cIdx).holds (∑ k : Fin K, vCols k * (vA k : ℂ)) := by
  unfold spectralSlot
  rw [hlen]
  have hgen : ∀ n (hn : n ≤ K),
      ((List.range n).foldl (fun acc kIdx =>
        acc.add (((cols.getD kIdx []).getD j zeroC).smul ((aRows.getD kIdx []).getD cIdx (ofInt 0))))
        zeroC).holds
        (∑ k : Fin K, if k.val < n then vCols k * (vA k : ℂ) else 0) := by
    intro n hn
    induction n with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
      unfold zeroC
      exact ⟨by simpa using ofInt_holds 0, by simpa using ofInt_holds 0⟩
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hstep := CEnclosure.add_holds (ih (by omega))
        (CEnclosure.smul_holds (hA ⟨m, by omega⟩) (hcols ⟨m, by omega⟩))
      convert hstep using 1
      rw [fin_sum_lt_succ (fun k : Fin K => vCols k * (vA k : ℂ)) m (by omega)]
      ring
  simpa using hgen K le_rfl

private lemma spectralC_getD (cols : List (List CEnclosure)) (aRows : List (List Enclosure))
    (j : Fin 16) (c : Fin 8) :
    ((spectralC cols aRows).getD j.val []).getD c.val zeroC =
      spectralSlot cols aRows j.val c.val := by
  unfold spectralC
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt,
    List.getElem?_range c.isLt, Option.map_some, Option.getD_some]

private lemma take_getD_of_lt {α : Type*} (xs : List α) (n i : ℕ) (d : α) (hi : i < n) :
    (xs.take n).getD i d = xs.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hi]

theorem sa1M_holds (j : Fin 16) (c : Fin 8) :
    ((sa1M.getD j.val []).getD c.val zeroC).holds (realSa1M j c) := by
  unfold sa1M
  rw [spectralC_getD]
  exact spectralSlot_holds mColsC (a1Matrix.take 22) mColsC_length
    (fun k => realLCol k j) (fun k => realA1 k.castSucc c) j.val c.val
    (fun k => allColumns_holds k j)
    (fun k => by rw [take_getD_of_lt a1Matrix 22 k.val [] k.isLt]; exact a1Matrix_holds k.castSucc c)

theorem sa2M_holds (j : Fin 16) (c : Fin 8) :
    ((sa2M.getD j.val []).getD c.val zeroC).holds (realSa2M j c) := by
  unfold sa2M
  rw [spectralC_getD]
  exact spectralSlot_holds mColsC (a2Matrix.take 22) mColsC_length
    (fun k => realLCol k j) (fun k => realA2 k.castSucc c) j.val c.val
    (fun k => allColumns_holds k j)
    (fun k => by rw [take_getD_of_lt a2Matrix 22 k.val [] k.isLt]; exact a2Matrix_holds k.castSucc c)

private lemma spectralSlot_singleton (col : List CEnclosure) (row : List Enclosure)
    (vC : ℂ) (vA : ℝ) (j cIdx : ℕ)
    (hc : (col.getD j zeroC).holds vC) (ha : (row.getD cIdx (ofInt 0)).holds vA) :
    (spectralSlot [col] [row] j cIdx).holds (vC * (vA : ℂ)) := by
  unfold spectralSlot
  simp only [List.length_singleton, List.range_one, List.foldl_cons, List.foldl_nil,
    List.getD_cons_zero]
  have hz : zeroC.holds 0 := by
    unfold zeroC; exact ⟨by simpa using ofInt_holds 0, by simpa using ofInt_holds 0⟩
  have h := CEnclosure.add_holds hz (CEnclosure.smul_holds ha hc)
  rwa [zero_add, mul_comm] at h

theorem sa1V_holds (j : Fin 16) (c : Fin 8) :
    ((sa1V.getD j.val []).getD c.val zeroC).holds (realSa1V j c) := by
  unfold sa1V
  rw [spectralC_getD]
  exact spectralSlot_singleton (vColumn coeffList) (a1Matrix.getD 22 []) (realVCol j)
    (realA1 ⟨22, by decide⟩ c) j.val c.val (vColumn_holds j) (a1Matrix_holds ⟨22, by decide⟩ c)

theorem sa2V_holds (j : Fin 16) (c : Fin 8) :
    ((sa2V.getD j.val []).getD c.val zeroC).holds (realSa2V j c) := by
  unfold sa2V
  rw [spectralC_getD]
  exact spectralSlot_singleton (vColumn coeffList) (a2Matrix.getD 22 []) (realVCol j)
    (realA2 ⟨22, by decide⟩ c) j.val c.val (vColumn_holds j) (a2Matrix_holds ⟨22, by decide⟩ c)

/-! ### 5. Soundness of `buildT1T2` -/

def wavePowCoeff (m : ℕ) (y : ℝ) (w : ℂ) (r : ℕ) : ℂ :=
  w ^ 2 * Complex.exp (w * (m : ℂ)) * (w * (y : ℂ)) ^ r / ((r + 2).factorial : ℂ)

def realT1Row (m : ℕ) (y : ℝ) (r : ℕ) (c : Fin 8) : ℝ :=
  ∑ j : Fin 16,
    ((wavePowCoeff m y (realWaveWa (minorantHH : ℝ) j) r * realSa1M j c +
      wavePowCoeff m y (realWaveWb (minorantHH : ℝ) j) r * realWaveLam (minorantHH : ℝ) j * realSa2M j c).re +
     (wavePowCoeff m y (realWaveWa (minorantH : ℝ) j) r * realSa1V j c +
      wavePowCoeff m y (realWaveWb (minorantH : ℝ) j) r * realWaveLam (minorantH : ℝ) j * realSa2V j c).re)

def realT2Row (m : ℕ) (y : ℝ) (r : ℕ) (c : Fin 8) : ℝ :=
  ∑ j : Fin 16,
    ((wavePowCoeff m y (realWaveWa (minorantHH : ℝ) j) r * realSa2M j c +
      wavePowCoeff m y (realWaveWb (minorantHH : ℝ) j) r * realWaveLam (minorantHH : ℝ) j * realSa1M j c).re +
     (wavePowCoeff m y (realWaveWa (minorantH : ℝ) j) r * realSa2V j c +
      wavePowCoeff m y (realWaveWb (minorantH : ℝ) j) r * realWaveLam (minorantH : ℝ) j * realSa1V j c).re)

private lemma setAt_length {α : Type} (xs : List α) (i : ℕ) (x : α) :
    (setAt xs i x).length = xs.length := by
  simp [setAt, zipIdx]

private lemma setAt_getD {α : Type} (xs : List α) (i k : ℕ) (x d : α) (hi : i < xs.length) :
    (setAt xs i x).getD k d = if k = i then x else xs.getD k d := by
  by_cases hk : k < xs.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [setAt_length]; exact hk), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    simp only [setAt, zipIdx, List.getElem_map, List.getElem_zip, List.getElem_range]
  · have hne : k ≠ i := fun h => hk (h ▸ hi)
    rw [if_neg hne, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [setAt_length]; omega),
      List.getElem?_eq_none (by omega)]

private lemma addAt_getD (xs : List Enclosure) (i k : ℕ) (x : Enclosure) (hk : k < 8) :
    (addAt xs i x).getD k (ofInt 0) =
      if k = i then (xs.getD k (ofInt 0)).add x else xs.getD k (ofInt 0) := by
  unfold addAt
  have hlt : k < max xs.length 8 := lt_of_lt_of_le hk (le_max_right _ _)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
    Option.map_some, Option.getD_some]

private lemma atRow_length (rows : List (List Enclosure)) (r col : ℕ) (x : Enclosure) :
    (atRow rows r col x).length = rows.length :=
  setAt_length _ _ _

private lemma atRow_getD (rows : List (List Enclosure)) (r col r' col' : ℕ) (x : Enclosure)
    (hr : r < rows.length) (hcol' : col' < 8) :
    ((atRow rows r col x).getD r' []).getD col' (ofInt 0) =
      if r' = r ∧ col' = col then
        ((rows.getD r' []).getD col' (ofInt 0)).add x
      else
        (rows.getD r' []).getD col' (ofInt 0) := by
  unfold atRow setRow
  rw [setAt_getD rows r r' _ [] hr]
  by_cases hrr : r' = r
  · subst hrr
    rw [if_pos rfl, addAt_getD _ col col' x hcol']
    have hdef : rows.getD r' (List.replicate 8 (ofInt 0)) = rows.getD r' [] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    rw [hdef]
    by_cases hcc : col' = col <;> simp [hcc]
  · simp [hrr]

private lemma ofRat_one_holds (n : ℕ) (hn : 0 < (n : ℤ)) :
    (ofRat 1 n hn).holds (1 / (n : ℝ)) := by
  simpa using ofRat_holds 1 n hn

private lemma invStepDen_holds (r : ℕ) (hr : r < 20) :
    (invStepDen.getD r (ofRat 1 3 (by decide))).holds (1 / ((r + 3 : ℕ) : ℝ)) := by
  interval_cases r <;>
    (simp only [invStepDen, List.getD_cons_zero, List.getD_cons_succ];
     exact ofRat_one_holds _ (by decide))

private lemma contribSlot_holds (j : ℕ) (sa1 sa2 : List (List CEnclosure))
    (v1 v2 : Fin 8 → ℂ)
    (hsa1 : ∀ c : Fin 8, ((sa1.getD j []).getD c.val zeroC).holds (v1 c))
    (hsa2 : ∀ c : Fin 8, ((sa2.getD j []).getD c.val zeroC).holds (v2 c))
    {aR bR : CEnclosure} {za zb : ℂ} (ha : aR.holds za) (hb : bR.holds zb)
    (r : ℕ) (hr : r ≤ 20)
    (t1 t2 : List (List Enclosure)) (ht1len : t1.length = 21) (ht2len : t2.length = 21)
    (f1 f2 : ℕ → Fin 8 → ℝ)
    (ht1 : SignCertificate.PowersHold t1 20 f1) (ht2 : SignCertificate.PowersHold t2 20 f2) :
    let res := contribSlot j sa1 sa2 aR bR r t1 t2
    res.1.length = 21 ∧ res.2.length = 21 ∧
    SignCertificate.PowersHold res.1 20 (fun r' c => f1 r' c + if r' = r then (za * v1 c + zb * v2 c).re else 0) ∧
    SignCertificate.PowersHold res.2 20 (fun r' c => f2 r' c + if r' = r then (za * v2 c + zb * v1 c).re else 0) := by
  unfold contribSlot
  have hgen : ∀ n (hn : n ≤ 8),
      let res := (List.range n).foldl (fun (acc1, acc2) col =>
        let c1 := (sa1.getD j []).getD col zeroC
        let c2 := (sa2.getD j []).getD col zeroC
        let term1 := (aR.mul c1).add (bR.mul c2)
        let term2 := (aR.mul c2).add (bR.mul c1)
        (atRow acc1 r col term1.re, atRow acc2 r col term2.re)) (t1, t2)
      res.1.length = 21 ∧ res.2.length = 21 ∧
      SignCertificate.PowersHold res.1 20
        (fun r' c => f1 r' c + if r' = r ∧ c.val < n then (za * v1 c + zb * v2 c).re else 0) ∧
      SignCertificate.PowersHold res.2 20
        (fun r' c => f2 r' c + if r' = r ∧ c.val < n then (za * v2 c + zb * v1 c).re else 0) := by
    intro n hn
    induction n with
    | zero =>
      simpa [SignCertificate.PowersHold, SignCertificate.RowHolds] using ⟨ht1len, ht2len, ht1, ht2⟩
    | succ k ih =>
      obtain ⟨hl1, hl2, hp1, hp2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      refine ⟨by rw [atRow_length, hl1], by rw [atRow_length, hl2], ?_, ?_⟩
      · intro r' hr' c
        rw [atRow_getD _ r k r' c.val _ (by rw [hl1]; omega) c.isLt]
        by_cases hrc : r' = r ∧ c.val = k
        · obtain ⟨rfl, hc⟩ := hrc
          rw [if_pos ⟨rfl, hc⟩]
          have h1 := hp1 r' hr' c
          simp only [hc, lt_self_iff_false, and_false, ↓reduceIte, add_zero] at h1
          have hterm := (CEnclosure.add_holds (CEnclosure.mul_holds ha (hsa1 c)) (CEnclosure.mul_holds hb (hsa2 c))).1
          have hadd := add_holds h1 (by simpa [hc] using hterm)
          simpa [hc] using hadd
        · rw [if_neg hrc]
          have h1 := hp1 r' hr' c
          have hiff : (r' = r ∧ c.val < k) ↔ (r' = r ∧ c.val < k + 1) := by
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, by have : c.val ≠ k := fun hc => hrc ⟨h1, hc⟩; omega⟩
          simpa [hiff] using h1
      · intro r' hr' c
        rw [atRow_getD _ r k r' c.val _ (by rw [hl2]; omega) c.isLt]
        by_cases hrc : r' = r ∧ c.val = k
        · obtain ⟨rfl, hc⟩ := hrc
          rw [if_pos ⟨rfl, hc⟩]
          have h2 := hp2 r' hr' c
          simp only [hc, lt_self_iff_false, and_false, ↓reduceIte, add_zero] at h2
          have hterm := (CEnclosure.add_holds (CEnclosure.mul_holds ha (hsa2 c)) (CEnclosure.mul_holds hb (hsa1 c))).1
          have hadd := add_holds h2 (by simpa [hc] using hterm)
          simpa [hc] using hadd
        · rw [if_neg hrc]
          have h2 := hp2 r' hr' c
          have hiff : (r' = r ∧ c.val < k) ↔ (r' = r ∧ c.val < k + 1) := by
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, by have : c.val ≠ k := fun hc => hrc ⟨h1, hc⟩; omega⟩
          simpa [hiff] using h2
  obtain ⟨hl1, hl2, hp1, hp2⟩ := hgen 8 le_rfl
  refine ⟨hl1, hl2, ?_, ?_⟩
  · intro r' hr' c; simpa [c.isLt] using hp1 r' hr' c
  · intro r' hr' c; simpa [c.isLt] using hp2 r' hr' c

private lemma halfC_holds : halfC.holds ((1 / 2 : ℝ) : ℂ) := by
  exact ⟨by simpa [halfC] using ofRat_holds 1 2 (by decide), by simpa [halfC] using ofInt_holds 0⟩

private lemma wavePowCoeff_zero (m : ℕ) (y : ℝ) (w : ℂ) :
    wavePowCoeff m y w 0 = w * w * Complex.exp (w * (m : ℂ)) * ((1 / 2 : ℝ) : ℂ) := by
  unfold wavePowCoeff
  simp only [pow_zero, mul_one, zero_add, Nat.factorial_two, Nat.cast_ofNat, pow_two]
  push_cast; ring

private lemma wavePowCoeff_succ (m : ℕ) (y : ℝ) (w : ℂ) (r : ℕ) :
    wavePowCoeff m y w (r + 1) = wavePowCoeff m y w r * (w * ((y * (1 / ((r + 3 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
  unfold wavePowCoeff
  have hfac : (((r + 1 + 2).factorial : ℕ) : ℂ) = (((r + 3 : ℕ) : ℂ)) * (((r + 2).factorial : ℕ) : ℂ) := by
    have : (r + 1 + 2).factorial = (r + 3) * (r + 2).factorial := by
      rw [show r + 1 + 2 = (r + 2) + 1 by omega, Nat.factorial_succ]
    exact_mod_cast this
  rw [hfac, pow_succ]
  have hfac_ne : (((r + 2).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r + 2)
  push_cast
  have hne : (r : ℂ) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r + 2)
  field_simp [hne, hfac_ne]
  ring

private lemma holds_of_eq {I : Enclosure} {x y : ℝ} (h : I.holds x) (heq : x = y) : I.holds y :=
  heq ▸ h

private lemma holds_of_enc_eq {I J : Enclosure} {x : ℝ} (h : I.holds x) (heq : I = J) : J.holds x :=
  heq ▸ h

private def contribJStep (yEnc : Enclosure) (j : ℕ) (waE wbE : CEnclosure)
    (sa1 sa2 : List (List CEnclosure))
    (st : CEnclosure × CEnclosure × List (List Enclosure) × List (List Enclosure)) (r : ℕ) :
    CEnclosure × CEnclosure × List (List Enclosure) × List (List Enclosure) :=
  let (aR, bR, t1, t2) := st
  let (t1', t2') := contribSlot j sa1 sa2 aR bR r t1 t2
  let (aR', bR') :=
    if r < 20 then
      let den := invStepDen.getD r (ofRat 1 3 (by decide))
      (aR.mul (waE.smul (yEnc.mul den)), bR.mul (wbE.smul (yEnc.mul den)))
    else (aR, bR)
  (aR', bR', t1', t2')

private lemma contribJ_loop_holds (m : ℕ) {yEnc : Enclosure} {y : ℝ} (hy : yEnc.holds y)
    (j : ℕ) {waE wbE : CEnclosure} {wa wb lam : ℂ}
    (hwa : waE.holds wa) (hwb : wbE.holds wb)
    (sa1 sa2 : List (List CEnclosure)) (v1 v2 : Fin 8 → ℂ)
    (hsa1 : ∀ c : Fin 8, ((sa1.getD j []).getD c.val zeroC).holds (v1 c))
    (hsa2 : ∀ c : Fin 8, ((sa2.getD j []).getD c.val zeroC).holds (v2 c))
    (a0 b0 : CEnclosure) (ha0 : a0.holds (wavePowCoeff m y wa 0)) (hb0 : b0.holds (wavePowCoeff m y wb 0 * lam))
    (t1 t2 : List (List Enclosure)) (ht1len : t1.length = 21) (ht2len : t2.length = 21)
    (f1 f2 : ℕ → Fin 8 → ℝ)
    (ht1 : SignCertificate.PowersHold t1 20 f1) (ht2 : SignCertificate.PowersHold t2 20 f2)
    (N : ℕ) (hN : N ≤ 21) :
    let st := (List.range N).foldl (contribJStep yEnc j waE wbE sa1 sa2) (a0, b0, t1, t2)
    (N < 21 → st.1.holds (wavePowCoeff m y wa N) ∧ st.2.1.holds (wavePowCoeff m y wb N * lam)) ∧
    st.2.2.1.length = 21 ∧ st.2.2.2.length = 21 ∧
    SignCertificate.PowersHold st.2.2.1 20
      (fun r c => f1 r c + if r < N then (wavePowCoeff m y wa r * v1 c + wavePowCoeff m y wb r * lam * v2 c).re else 0) ∧
    SignCertificate.PowersHold st.2.2.2 20
      (fun r c => f2 r c + if r < N then (wavePowCoeff m y wa r * v2 c + wavePowCoeff m y wb r * lam * v1 c).re else 0) := by
  induction N with
  | zero =>
    refine ⟨fun _ => ⟨ha0, hb0⟩, ht1len, ht2len, ?_, ?_⟩
    · intro r hr c; simpa using ht1 r hr c
    · intro r hr c; simpa using ht2 r hr c
  | succ k ih =>
    obtain ⟨hab_ih, hl1, hl2, hp1, hp2⟩ := ih (by omega)
    obtain ⟨ha_k, hb_k⟩ := hab_ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [contribJStep]
    have hslot := contribSlot_holds j sa1 sa2 v1 v2 hsa1 hsa2 ha_k hb_k k (by omega)
      _ _ hl1 hl2 _ _ hp1 hp2
    obtain ⟨hl1', hl2', hp1', hp2'⟩ := hslot
    refine ⟨?_, hl1', hl2', ?_, ?_⟩
    · intro hk21
      have hk20 : k < 20 := by omega
      rw [if_pos hk20]
      have hden := invStepDen_holds k hk20
      have hwa_sm : (waE.smul (yEnc.mul (invStepDen.getD k (ofRat 1 3 (by decide))))).holds
          (wa * ((y * (1 / ((k + 3 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
        simpa [mul_comm] using CEnclosure.smul_holds (mul_holds hy hden) hwa
      have hwb_sm : (wbE.smul (yEnc.mul (invStepDen.getD k (ofRat 1 3 (by decide))))).holds
          (wb * ((y * (1 / ((k + 3 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
        simpa [mul_comm] using CEnclosure.smul_holds (mul_holds hy hden) hwb
      have hwa_step := CEnclosure.mul_holds ha_k hwa_sm
      have hwb_step := CEnclosure.mul_holds hb_k hwb_sm
      refine ⟨?_, ?_⟩
      · rwa [wavePowCoeff_succ]
      · convert hwb_step using 1; rw [wavePowCoeff_succ]; ring
    · intro r hr c
      have h := hp1' r hr c
      have heq : (f1 r c + if r < k then (wavePowCoeff m y wa r * v1 c + wavePowCoeff m y wb r * lam * v2 c).re else 0) +
          (if r = k then (wavePowCoeff m y wa k * v1 c + wavePowCoeff m y wb k * lam * v2 c).re else 0) =
          f1 r c + if r < k + 1 then (wavePowCoeff m y wa r * v1 c + wavePowCoeff m y wb r * lam * v2 c).re else 0 := by
        by_cases h1 : r < k
        · have hne : r ≠ k := by omega
          simp [h1, hne, Nat.lt_succ_of_lt h1]
        · by_cases h2 : r = k
          · subst h2; simp [h1]
          · have hlt : ¬ r < k + 1 := by omega
            simp [h1, h2, hlt]
      exact holds_of_eq h heq
    · intro r hr c
      have h := hp2' r hr c
      have heq : (f2 r c + if r < k then (wavePowCoeff m y wa r * v2 c + wavePowCoeff m y wb r * lam * v1 c).re else 0) +
          (if r = k then (wavePowCoeff m y wa k * v2 c + wavePowCoeff m y wb k * lam * v1 c).re else 0) =
          f2 r c + if r < k + 1 then (wavePowCoeff m y wa r * v2 c + wavePowCoeff m y wb r * lam * v1 c).re else 0 := by
        by_cases h1 : r < k
        · have hne : r ≠ k := by omega
          simp [h1, hne, Nat.lt_succ_of_lt h1]
        · by_cases h2 : r = k
          · subst h2; simp [h1]
          · have hlt : ¬ r < k + 1 := by omega
            simp [h1, h2, hlt]
      exact holds_of_eq h heq

private lemma contribJ_holds (m : ℕ) {yEnc : Enclosure} {y : ℝ} (hy : yEnc.holds y)
    (j : ℕ) {waE wbE lamE : CEnclosure} {wa wb lam : ℂ}
    (hwa : waE.holds wa) (hwb : wbE.holds wb) (hlam : lamE.holds lam)
    (hca : cexpReady (waE.smul (ofInt (m : ℤ))) = true)
    (hcb : cexpReady (wbE.smul (ofInt (m : ℤ))) = true)
    (sa1 sa2 : List (List CEnclosure)) (v1 v2 : Fin 8 → ℂ)
    (hsa1 : ∀ c : Fin 8, ((sa1.getD j []).getD c.val zeroC).holds (v1 c))
    (hsa2 : ∀ c : Fin 8, ((sa2.getD j []).getD c.val zeroC).holds (v2 c))
    (t1 t2 : List (List Enclosure)) (ht1len : t1.length = 21) (ht2len : t2.length = 21)
    (f1 f2 : ℕ → Fin 8 → ℝ)
    (ht1 : SignCertificate.PowersHold t1 20 f1) (ht2 : SignCertificate.PowersHold t2 20 f2) :
    let res := contribJ m yEnc j waE wbE lamE sa1 sa2 t1 t2
    res.1.length = 21 ∧ res.2.length = 21 ∧
    SignCertificate.PowersHold res.1 20
      (fun r c => f1 r c + (wavePowCoeff m y wa r * v1 c + wavePowCoeff m y wb r * lam * v2 c).re) ∧
    SignCertificate.PowersHold res.2 20
      (fun r c => f2 r c + (wavePowCoeff m y wa r * v2 c + wavePowCoeff m y wb r * lam * v1 c).re) := by
  have ha0 : (((waE.mul waE).mul (cexp (waE.smul (ofInt (m : ℤ))))).mul halfC).holds
      (wavePowCoeff m y wa 0) := by
    rw [wavePowCoeff_zero]
    have hm : (ofInt (m : ℤ)).holds (m : ℝ) := by simpa using ofInt_holds (m : ℤ)
    have hsm : (waE.smul (ofInt (m : ℤ))).holds (wa * (m : ℂ)) := by
      simpa [mul_comm] using CEnclosure.smul_holds hm hwa
    exact CEnclosure.mul_holds
      (CEnclosure.mul_holds (CEnclosure.mul_holds hwa hwa) (cexp_holds hsm hca))
      halfC_holds
  have hb0 : ((((wbE.mul wbE).mul (cexp (wbE.smul (ofInt (m : ℤ))))).mul lamE).mul halfC).holds
      (wavePowCoeff m y wb 0 * lam) := by
    rw [wavePowCoeff_zero]
    have hm : (ofInt (m : ℤ)).holds (m : ℝ) := by simpa using ofInt_holds (m : ℤ)
    have hsm : (wbE.smul (ofInt (m : ℤ))).holds (wb * (m : ℂ)) := by
      simpa [mul_comm] using CEnclosure.smul_holds hm hwb
    have h1 := CEnclosure.mul_holds
      (CEnclosure.mul_holds
        (CEnclosure.mul_holds (CEnclosure.mul_holds hwb hwb) (cexp_holds hsm hcb))
        hlam)
      halfC_holds
    convert h1 using 1; ring
  obtain ⟨_, hl1, hl2, hp1, hp2⟩ :=
    contribJ_loop_holds m hy j hwa hwb sa1 sa2 v1 v2 hsa1 hsa2 _ _ ha0 hb0 t1 t2 ht1len ht2len f1 f2 ht1 ht2 21 le_rfl
  refine ⟨hl1, hl2, ?_, ?_⟩
  · intro r hr c
    have h := hp1 r hr c
    have heq : (f1 r c + if r < 21 then (wavePowCoeff m y wa r * v1 c + wavePowCoeff m y wb r * lam * v2 c).re else 0) =
        f1 r c + (wavePowCoeff m y wa r * v1 c + wavePowCoeff m y wb r * lam * v2 c).re := by
      rw [if_pos (by omega)]
    exact holds_of_eq h heq
  · intro r hr c
    have h := hp2 r hr c
    have heq : (f2 r c + if r < 21 then (wavePowCoeff m y wa r * v2 c + wavePowCoeff m y wb r * lam * v1 c).re else 0) =
        f2 r c + (wavePowCoeff m y wa r * v2 c + wavePowCoeff m y wb r * lam * v1 c).re := by
      rw [if_pos (by omega)]
    exact holds_of_eq h heq

private lemma addSpecBundle_holds (m : ℕ) {yEnc : Enclosure} {y : ℝ} (hy : yEnc.holds y)
    {kEnc : Enclosure} {κ : ℝ} (hk : kEnc.holds κ)
    (hwReady : ∀ j < 16, waveSpecReady kEnc j = true)
    (hcReady : ∀ j < 16, cellCexpReady m kEnc j = true)
    (sa1 sa2 : List (List CEnclosure)) (v1 v2 : Fin 16 → Fin 8 → ℂ)
    (hsa1 : ∀ j : Fin 16, ∀ c : Fin 8, ((sa1.getD j.val []).getD c.val zeroC).holds (v1 j c))
    (hsa2 : ∀ j : Fin 16, ∀ c : Fin 8, ((sa2.getD j.val []).getD c.val zeroC).holds (v2 j c))
    (t1 t2 : List (List Enclosure)) (ht1len : t1.length = 21) (ht2len : t2.length = 21)
    (f1 f2 : ℕ → Fin 8 → ℝ)
    (ht1 : SignCertificate.PowersHold t1 20 f1) (ht2 : SignCertificate.PowersHold t2 20 f2) :
    let specs := (List.range 16).map fun j => waveSpec kEnc j
    let res := addSpecBundle m yEnc specs sa1 sa2 t1 t2
    res.1.length = 21 ∧ res.2.length = 21 ∧
    SignCertificate.PowersHold res.1 20
      (fun r c => f1 r c + ∑ j : Fin 16,
        (wavePowCoeff m y (realWaveWa κ j) r * v1 j c +
         wavePowCoeff m y (realWaveWb κ j) r * realWaveLam κ j * v2 j c).re) ∧
    SignCertificate.PowersHold res.2 20
      (fun r c => f2 r c + ∑ j : Fin 16,
        (wavePowCoeff m y (realWaveWa κ j) r * v2 j c +
         wavePowCoeff m y (realWaveWb κ j) r * realWaveLam κ j * v1 j c).re) := by
  unfold addSpecBundle
  let specs := (List.range 16).map fun j => waveSpec kEnc j
  have hgen : ∀ n (hn : n ≤ 16),
      let res := (List.range n).foldl (fun (t1, t2) j =>
        let (wa, wb, lam) := specs.getD j (zeroC, zeroC, zeroC)
        contribJ m yEnc j wa wb lam sa1 sa2 t1 t2) (t1, t2)
      res.1.length = 21 ∧ res.2.length = 21 ∧
      SignCertificate.PowersHold res.1 20
        (fun r c => f1 r c + ∑ j : Fin 16, if j.val < n then
          (wavePowCoeff m y (realWaveWa κ j) r * v1 j c +
           wavePowCoeff m y (realWaveWb κ j) r * realWaveLam κ j * v2 j c).re else 0) ∧
      SignCertificate.PowersHold res.2 20
        (fun r c => f2 r c + ∑ j : Fin 16, if j.val < n then
          (wavePowCoeff m y (realWaveWa κ j) r * v2 j c +
           wavePowCoeff m y (realWaveWb κ j) r * realWaveLam κ j * v1 j c).re else 0) := by
    intro n hn
    induction n with
    | zero =>
      simpa [SignCertificate.PowersHold, SignCertificate.RowHolds] using ⟨ht1len, ht2len, ht1, ht2⟩
    | succ k ih =>
      obtain ⟨hl1, hl2, hp1, hp2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      have hspec_get : specs.getD k (zeroC, zeroC, zeroC) = waveSpec kEnc k := by
        simp only [specs, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (by omega : k < 16), Option.map_some, Option.getD_some]
      rw [hspec_get]
      obtain ⟨hwa, hwb, hlam⟩ := waveSpec_holds hk k (hwReady k (by omega))
      have hcr := hcReady k (by omega)
      simp only [cellCexpReady, Bool.and_eq_true] at hcr
      have hJ := contribJ_holds m hy k hwa hwb hlam hcr.1 hcr.2
        sa1 sa2 (v1 ⟨k, by omega⟩) (v2 ⟨k, by omega⟩)
        (hsa1 ⟨k, by omega⟩) (hsa2 ⟨k, by omega⟩)
        _ _ hl1 hl2 _ _ hp1 hp2
      obtain ⟨hl1', hl2', hp1', hp2'⟩ := hJ
      refine ⟨hl1', hl2', ?_, ?_⟩
      · intro r hr c
        have h := hp1' r hr c
        dsimp only at h ⊢
        have hsum := fin_sum_lt_succ (fun j : Fin 16 =>
          (wavePowCoeff m y (realWaveWa κ ↑j) r * v1 j c +
           wavePowCoeff m y (realWaveWb κ ↑j) r * realWaveLam κ ↑j * v2 j c).re) k (by omega)
        have heq : f1 r c + ∑ j : Fin 16, (if j.val < k + 1 then
              (wavePowCoeff m y (realWaveWa κ j) r * v1 j c +
               wavePowCoeff m y (realWaveWb κ j) r * realWaveLam κ j * v2 j c).re else 0) =
            (f1 r c + ∑ j : Fin 16, (if j.val < k then
              (wavePowCoeff m y (realWaveWa κ j) r * v1 j c +
               wavePowCoeff m y (realWaveWb κ j) r * realWaveLam κ j * v2 j c).re else 0)) +
            (wavePowCoeff m y (realWaveWa κ k) r * v1 ⟨k, by omega⟩ c +
             wavePowCoeff m y (realWaveWb κ k) r * realWaveLam κ k * v2 ⟨k, by omega⟩ c).re := by
          rw [hsum]; ring
        rwa [heq]
      · intro r hr c
        have h := hp2' r hr c
        dsimp only at h ⊢
        have hsum := fin_sum_lt_succ (fun j : Fin 16 =>
          (wavePowCoeff m y (realWaveWa κ ↑j) r * v2 j c +
           wavePowCoeff m y (realWaveWb κ ↑j) r * realWaveLam κ ↑j * v1 j c).re) k (by omega)
        have heq : f2 r c + ∑ j : Fin 16, (if j.val < k + 1 then
              (wavePowCoeff m y (realWaveWa κ j) r * v2 j c +
               wavePowCoeff m y (realWaveWb κ j) r * realWaveLam κ j * v1 j c).re else 0) =
            (f2 r c + ∑ j : Fin 16, (if j.val < k then
              (wavePowCoeff m y (realWaveWa κ j) r * v2 j c +
               wavePowCoeff m y (realWaveWb κ j) r * realWaveLam κ j * v1 j c).re else 0)) +
            (wavePowCoeff m y (realWaveWa κ k) r * v2 ⟨k, by omega⟩ c +
             wavePowCoeff m y (realWaveWb κ k) r * realWaveLam κ k * v1 ⟨k, by omega⟩ c).re := by
          rw [hsum]; ring
        rwa [heq]
  obtain ⟨hl1, hl2, hp1, hp2⟩ := hgen 16 le_rfl
  refine ⟨hl1, hl2, ?_, ?_⟩
  · intro r hr c
    have h := hp1 r hr c
    have heq : ∀ j : Fin 16, (if j.val < 16 then
        (wavePowCoeff m y (realWaveWa κ j) r * v1 j c +
         wavePowCoeff m y (realWaveWb κ j) r * realWaveLam κ j * v2 j c).re else 0) =
        (wavePowCoeff m y (realWaveWa κ j) r * v1 j c +
         wavePowCoeff m y (realWaveWb κ j) r * realWaveLam κ j * v2 j c).re := fun j => if_pos j.isLt
    simpa only [heq] using h
  · intro r hr c
    have h := hp2 r hr c
    have heq : ∀ j : Fin 16, (if j.val < 16 then
        (wavePowCoeff m y (realWaveWa κ j) r * v2 j c +
         wavePowCoeff m y (realWaveWb κ j) r * realWaveLam κ j * v1 j c).re else 0) =
        (wavePowCoeff m y (realWaveWa κ j) r * v2 j c +
         wavePowCoeff m y (realWaveWb κ j) r * realWaveLam κ j * v1 j c).re := fun j => if_pos j.isLt
    simpa only [heq] using h

private lemma powRows0_holds :
    powRows0.length = 21 ∧ SignCertificate.PowersHold powRows0 20 (fun _ _ => 0) := by
  refine ⟨by simp [powRows0], fun r hr c => ?_⟩
  simp only [powRows0, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : r < 21), List.getElem?_range c.isLt,
    Option.map_some, Option.getD_some]
  simpa using ofInt_holds 0

private lemma realT1Row_split (m : ℕ) (y : ℝ) (r : ℕ) (c : Fin 8) :
    realT1Row m y r c =
      (0 + ∑ j : Fin 16,
        (wavePowCoeff m y (realWaveWa (minorantHH : ℝ) j) r * realSa1M j c +
         wavePowCoeff m y (realWaveWb (minorantHH : ℝ) j) r * realWaveLam (minorantHH : ℝ) j * realSa2M j c).re) +
      ∑ j : Fin 16,
        (wavePowCoeff m y (realWaveWa (minorantH : ℝ) j) r * realSa1V j c +
         wavePowCoeff m y (realWaveWb (minorantH : ℝ) j) r * realWaveLam (minorantH : ℝ) j * realSa2V j c).re := by
  simp only [realT1Row, zero_add, Finset.sum_add_distrib]

private lemma realT2Row_split (m : ℕ) (y : ℝ) (r : ℕ) (c : Fin 8) :
    realT2Row m y r c =
      (0 + ∑ j : Fin 16,
        (wavePowCoeff m y (realWaveWa (minorantHH : ℝ) j) r * realSa2M j c +
         wavePowCoeff m y (realWaveWb (minorantHH : ℝ) j) r * realWaveLam (minorantHH : ℝ) j * realSa1M j c).re) +
      ∑ j : Fin 16,
        (wavePowCoeff m y (realWaveWa (minorantH : ℝ) j) r * realSa2V j c +
         wavePowCoeff m y (realWaveWb (minorantH : ℝ) j) r * realWaveLam (minorantH : ℝ) j * realSa1V j c).re := by
  simp only [realT2Row, zero_add, Finset.sum_add_distrib]

private lemma buildT1T2_eq_bundles (m : ℕ) (Y : Enclosure) :
    buildT1T2 m Y =
      addSpecBundle m Y specsHh sa1V sa2V
        (addSpecBundle m Y specsH sa1M sa2M powRows0 powRows0).1
        (addSpecBundle m Y specsH sa1M sa2M powRows0 powRows0).2 := by
  unfold buildT1T2
  cases addSpecBundle m Y specsH sa1M sa2M powRows0 powRows0
  rfl

theorem buildT1T2_holds {m : ℕ} {Y : Enclosure} (hrow : (m, Y) ∈ cells)
    {y : ℝ} (hy : Y.holds y) :
    (buildT1T2 m Y).1.length = 21 ∧
    (buildT1T2 m Y).2.length = 21 ∧
    SignCertificate.PowersHold (buildT1T2 m Y).1 20 (realT1Row m y) ∧
    SignCertificate.PowersHold (buildT1T2 m Y).2 20 (realT2Row m y) := by
  have hr := signSound_ready
  simp only [signSoundReady, Bool.and_eq_true] at hr
  have hwAll := List.all_eq_true.mp hr.1.1
  have hcell := List.all_eq_true.mp hr.1.2 (m, Y) hrow
  have hcAll := List.all_eq_true.mp hcell
  have hwH : ∀ j < 16, waveSpecReady hLarge j = true := fun j hj =>
    (Bool.and_eq_true _ _ |>.mp (hwAll j (List.mem_range.mpr hj))).1
  have hwHh : ∀ j < 16, waveSpecReady hSmall j = true := fun j hj =>
    (Bool.and_eq_true _ _ |>.mp (hwAll j (List.mem_range.mpr hj))).2
  have hcH : ∀ j < 16, cellCexpReady m hLarge j = true := fun j hj => by
    have h := hcAll j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hcHh : ∀ j < 16, cellCexpReady m hSmall j = true := fun j hj => by
    have h := hcAll j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true] at h; exact h.1.1.2
  rw [buildT1T2_eq_bundles]
  have h1 := addSpecBundle_holds m hy hLarge_holds hwH hcH sa1M sa2M realSa1M realSa2M
    sa1M_holds sa2M_holds powRows0 powRows0 powRows0_holds.1 powRows0_holds.1
    (fun _ _ => 0) (fun _ _ => 0) powRows0_holds.2 powRows0_holds.2
  obtain ⟨hl1, hl2, hp1, hp2⟩ := h1
  have h2 := addSpecBundle_holds m hy hSmall_holds hwHh hcHh sa1V sa2V realSa1V realSa2V
    sa1V_holds sa2V_holds _ _ hl1 hl2 _ _ hp1 hp2
  obtain ⟨hl1', hl2', hp1', hp2'⟩ := h2
  refine ⟨hl1', hl2', ?_, ?_⟩
  · intro r hr c; rw [realT1Row_split]; exact hp1' r hr c
  · intro r hr c; rw [realT2Row_split]; exact hp2' r hr c

/-! ### 6. Comparator wave sums and Taylor polynomials -/

def compS1M (e : SignCertificate.Parameters) (j : Fin 16) : ℂ :=
  ∑ c : Fin 8, realSa1M j c * (e.coord c : ℂ)

def compS2M (e : SignCertificate.Parameters) (j : Fin 16) : ℂ :=
  ∑ c : Fin 8, realSa2M j c * (e.coord c : ℂ)

def compS1V (e : SignCertificate.Parameters) (j : Fin 16) : ℂ :=
  ∑ c : Fin 8, realSa1V j c * (e.coord c : ℂ)

def compS2V (e : SignCertificate.Parameters) (j : Fin 16) : ℂ :=
  ∑ c : Fin 8, realSa2V j c * (e.coord c : ℂ)

def compWaveSum1 (e : SignCertificate.Parameters) (s : ℝ) : ℝ :=
  ∑ j : Fin 16,
    (waveReal (compS1M e j) (realWaveWa (minorantHH : ℝ) j) s +
     waveReal (compS2M e j * realWaveLam (minorantHH : ℝ) j) (realWaveWb (minorantHH : ℝ) j) s +
     waveReal (compS1V e j) (realWaveWa (minorantH : ℝ) j) s +
     waveReal (compS2V e j * realWaveLam (minorantH : ℝ) j) (realWaveWb (minorantH : ℝ) j) s)

def compWaveSum2 (e : SignCertificate.Parameters) (s : ℝ) : ℝ :=
  ∑ j : Fin 16,
    (waveReal (compS2M e j) (realWaveWa (minorantHH : ℝ) j) s +
     waveReal (compS1M e j * realWaveLam (minorantHH : ℝ) j) (realWaveWb (minorantHH : ℝ) j) s +
     waveReal (compS2V e j) (realWaveWa (minorantH : ℝ) j) s +
     waveReal (compS1V e j * realWaveLam (minorantH : ℝ) j) (realWaveWb (minorantH : ℝ) j) s)

def compWaveJetPoly1 (e : SignCertificate.Parameters) (m : ℕ) (v : ℝ) : ℝ :=
  ∑ j : Fin 16,
    (waveJetPoly (compS1M e j) (realWaveWa (minorantHH : ℝ) j) m v +
     waveJetPoly (compS2M e j * realWaveLam (minorantHH : ℝ) j) (realWaveWb (minorantHH : ℝ) j) m v +
     waveJetPoly (compS1V e j) (realWaveWa (minorantH : ℝ) j) m v +
     waveJetPoly (compS2V e j * realWaveLam (minorantH : ℝ) j) (realWaveWb (minorantH : ℝ) j) m v)

def compWaveJetPoly2 (e : SignCertificate.Parameters) (m : ℕ) (v : ℝ) : ℝ :=
  ∑ j : Fin 16,
    (waveJetPoly (compS2M e j) (realWaveWa (minorantHH : ℝ) j) m v +
     waveJetPoly (compS1M e j * realWaveLam (minorantHH : ℝ) j) (realWaveWb (minorantHH : ℝ) j) m v +
     waveJetPoly (compS2V e j) (realWaveWa (minorantH : ℝ) j) m v +
     waveJetPoly (compS1V e j * realWaveLam (minorantH : ℝ) j) (realWaveWb (minorantH : ℝ) j) m v)

private lemma waveJetPoly_eq_sum_wavePowCoeff (a w : ℂ) (m : ℕ) (y t : ℝ) :
    waveJetPoly a w m (y * t) =
      ∑ r ∈ Finset.range 21, t ^ r * (wavePowCoeff m y w r * a).re := by
  unfold waveJetPoly wavePowCoeff
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hre : ((t : ℂ) ^ r * (w ^ 2 * Complex.exp (w * (m : ℂ)) * (w * (y : ℂ)) ^ r / ((r + 2).factorial : ℂ) * a)).re =
      t ^ r * (w ^ 2 * Complex.exp (w * (m : ℂ)) * (w * (y : ℂ)) ^ r / ((r + 2).factorial : ℂ) * a).re := by
    have hcast : ((t : ℂ) ^ r) = ((t ^ r : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
  rw [← hre]
  congr 1
  rw [Complex.ofReal_mul, ← mul_assoc, mul_pow]
  push_cast
  ring

private lemma rowValue_re_sum (e : SignCertificate.Parameters) (f : Fin 8 → ℂ) :
    SignCertificate.rowValue e (fun c => (f c).re) = (∑ c : Fin 8, f c * (e.coord c : ℂ)).re := by
  unfold SignCertificate.rowValue
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm (f c), Complex.re_ofReal_mul, mul_comm]

theorem sum_realT1Row_eq (e : SignCertificate.Parameters) (m : ℕ) (y t : ℝ) :
    ∑ r ∈ Finset.range 21, t ^ r * SignCertificate.rowValue e (realT1Row m y r) =
      compWaveJetPoly1 e m (y * t) := by
  have hrow (r : ℕ) : SignCertificate.rowValue e (realT1Row m y r) =
      ∑ j : Fin 16,
        ((wavePowCoeff m y (realWaveWa (minorantHH : ℝ) j) r * compS1M e j).re +
         (wavePowCoeff m y (realWaveWb (minorantHH : ℝ) j) r * (compS2M e j * realWaveLam (minorantHH : ℝ) j)).re +
         (wavePowCoeff m y (realWaveWa (minorantH : ℝ) j) r * compS1V e j).re +
         (wavePowCoeff m y (realWaveWb (minorantH : ℝ) j) r * (compS2V e j * realWaveLam (minorantH : ℝ) j)).re) := by
    unfold SignCertificate.rowValue realT1Row
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ c : Fin 8,
        ((wavePowCoeff m y (realWaveWa (minorantHH : ℝ) j) r * realSa1M j c +
          wavePowCoeff m y (realWaveWb (minorantHH : ℝ) j) r * realWaveLam (minorantHH : ℝ) j * realSa2M j c).re +
         (wavePowCoeff m y (realWaveWa (minorantH : ℝ) j) r * realSa1V j c +
          wavePowCoeff m y (realWaveWb (minorantH : ℝ) j) r * realWaveLam (minorantH : ℝ) j * realSa2V j c).re) *
          e.coord c =
        (wavePowCoeff m y (realWaveWa (minorantHH : ℝ) j) r * (realSa1M j c * (e.coord c : ℂ))).re +
        (wavePowCoeff m y (realWaveWb (minorantHH : ℝ) j) r * (realSa2M j c * (e.coord c : ℂ) * realWaveLam (minorantHH : ℝ) j)).re +
        (wavePowCoeff m y (realWaveWa (minorantH : ℝ) j) r * (realSa1V j c * (e.coord c : ℂ))).re +
        (wavePowCoeff m y (realWaveWb (minorantH : ℝ) j) r * (realSa2V j c * (e.coord c : ℂ) * realWaveLam (minorantH : ℝ) j)).re := by
      intro c
      simp only [Complex.add_re]
      have hre (z : ℂ) : z.re * e.coord c = (z * (e.coord c : ℂ)).re := by
        rw [mul_comm z, Complex.re_ofReal_mul, mul_comm]
      have hl : (wavePowCoeff m y (realWaveWa (minorantHH : ℝ) j) r * realSa1M j c).re * e.coord c =
          (wavePowCoeff m y (realWaveWa (minorantHH : ℝ) j) r * (realSa1M j c * (e.coord c : ℂ))).re := by
        rw [hre]; congr 1; ring
      have h2 : (wavePowCoeff m y (realWaveWb (minorantHH : ℝ) j) r * realWaveLam (minorantHH : ℝ) j * realSa2M j c).re * e.coord c =
          (wavePowCoeff m y (realWaveWb (minorantHH : ℝ) j) r * (realSa2M j c * (e.coord c : ℂ) * realWaveLam (minorantHH : ℝ) j)).re := by
        rw [hre]; congr 1; ring
      have h3 : (wavePowCoeff m y (realWaveWa (minorantH : ℝ) j) r * realSa1V j c).re * e.coord c =
          (wavePowCoeff m y (realWaveWa (minorantH : ℝ) j) r * (realSa1V j c * (e.coord c : ℂ))).re := by
        rw [hre]; congr 1; ring
      have h4 : (wavePowCoeff m y (realWaveWb (minorantH : ℝ) j) r * realWaveLam (minorantH : ℝ) j * realSa2V j c).re * e.coord c =
          (wavePowCoeff m y (realWaveWb (minorantH : ℝ) j) r * (realSa2V j c * (e.coord c : ℂ) * realWaveLam (minorantH : ℝ) j)).re := by
        rw [hre]; congr 1; ring
      linarith
    simp_rw [h1, Finset.sum_add_distrib, ← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  simp_rw [hrow, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold compWaveJetPoly1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_add, Finset.sum_add_distrib, waveJetPoly_eq_sum_wavePowCoeff]

theorem sum_realT2Row_eq (e : SignCertificate.Parameters) (m : ℕ) (y t : ℝ) :
    ∑ r ∈ Finset.range 21, t ^ r * SignCertificate.rowValue e (realT2Row m y r) =
      compWaveJetPoly2 e m (y * t) := by
  have hrow (r : ℕ) : SignCertificate.rowValue e (realT2Row m y r) =
      ∑ j : Fin 16,
        ((wavePowCoeff m y (realWaveWa (minorantHH : ℝ) j) r * compS2M e j).re +
         (wavePowCoeff m y (realWaveWb (minorantHH : ℝ) j) r * (compS1M e j * realWaveLam (minorantHH : ℝ) j)).re +
         (wavePowCoeff m y (realWaveWa (minorantH : ℝ) j) r * compS2V e j).re +
         (wavePowCoeff m y (realWaveWb (minorantH : ℝ) j) r * (compS1V e j * realWaveLam (minorantH : ℝ) j)).re) := by
    unfold SignCertificate.rowValue realT2Row
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ c : Fin 8,
        ((wavePowCoeff m y (realWaveWa (minorantHH : ℝ) j) r * realSa2M j c +
          wavePowCoeff m y (realWaveWb (minorantHH : ℝ) j) r * realWaveLam (minorantHH : ℝ) j * realSa1M j c).re +
         (wavePowCoeff m y (realWaveWa (minorantH : ℝ) j) r * realSa2V j c +
          wavePowCoeff m y (realWaveWb (minorantH : ℝ) j) r * realWaveLam (minorantH : ℝ) j * realSa1V j c).re) *
          e.coord c =
        (wavePowCoeff m y (realWaveWa (minorantHH : ℝ) j) r * (realSa2M j c * (e.coord c : ℂ))).re +
        (wavePowCoeff m y (realWaveWb (minorantHH : ℝ) j) r * (realSa1M j c * (e.coord c : ℂ) * realWaveLam (minorantHH : ℝ) j)).re +
        (wavePowCoeff m y (realWaveWa (minorantH : ℝ) j) r * (realSa2V j c * (e.coord c : ℂ))).re +
        (wavePowCoeff m y (realWaveWb (minorantH : ℝ) j) r * (realSa1V j c * (e.coord c : ℂ) * realWaveLam (minorantH : ℝ) j)).re := by
      intro c
      simp only [Complex.add_re]
      have hre (z : ℂ) : z.re * e.coord c = (z * (e.coord c : ℂ)).re := by
        rw [mul_comm z, Complex.re_ofReal_mul, mul_comm]
      have hl : (wavePowCoeff m y (realWaveWa (minorantHH : ℝ) j) r * realSa2M j c).re * e.coord c =
          (wavePowCoeff m y (realWaveWa (minorantHH : ℝ) j) r * (realSa2M j c * (e.coord c : ℂ))).re := by
        rw [hre]; congr 1; ring
      have h2 : (wavePowCoeff m y (realWaveWb (minorantHH : ℝ) j) r * realWaveLam (minorantHH : ℝ) j * realSa1M j c).re * e.coord c =
          (wavePowCoeff m y (realWaveWb (minorantHH : ℝ) j) r * (realSa1M j c * (e.coord c : ℂ) * realWaveLam (minorantHH : ℝ) j)).re := by
        rw [hre]; congr 1; ring
      have h3 : (wavePowCoeff m y (realWaveWa (minorantH : ℝ) j) r * realSa2V j c).re * e.coord c =
          (wavePowCoeff m y (realWaveWa (minorantH : ℝ) j) r * (realSa2V j c * (e.coord c : ℂ))).re := by
        rw [hre]; congr 1; ring
      have h4 : (wavePowCoeff m y (realWaveWb (minorantH : ℝ) j) r * realWaveLam (minorantH : ℝ) j * realSa1V j c).re * e.coord c =
          (wavePowCoeff m y (realWaveWb (minorantH : ℝ) j) r * (realSa1V j c * (e.coord c : ℂ) * realWaveLam (minorantH : ℝ) j)).re := by
        rw [hre]; congr 1; ring
      linarith
    simp_rw [h1, Finset.sum_add_distrib, ← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  simp_rw [hrow, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold compWaveJetPoly2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_add, Finset.sum_add_distrib, waveJetPoly_eq_sum_wavePowCoeff]

/-! ### 7. Soundness of `patchNegT1`, `excPoly`, and `CellPolynomials` -/

private lemma getD_replicate_eq (L : List (List Enclosure)) (r : ℕ) (c : Fin 8) :
    (L.getD r (List.replicate 8 (ofInt 0))).getD c.val (ofInt 0) =
      (L.getD r []).getD c.val (ofInt 0) := by
  by_cases h : r < L.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none,
      List.getElem?_replicate, if_pos c.isLt, Option.getD_some, List.getElem?_nil]

private lemma negRows_holds {rows : List (List Enclosure)} (hlen : rows.length = 21)
    {f : ℕ → Fin 8 → ℝ} (hf : SignCertificate.PowersHold rows 20 f) :
    (negRows rows).length = 21 ∧
    SignCertificate.PowersHold (negRows rows) 20 (fun r c => -(f r c)) := by
  refine ⟨by simp [negRows, hlen], fun r hr c => ?_⟩
  unfold negRows
  have hrlt : r < rows.length := by omega
  rw [list_map_getD_sign (fun row => row.map Enclosure.neg) rows [] [] r hrlt]
  have hrow := hf r hr c
  by_cases hclt : c.val < (rows.getD r []).length
  · rw [list_map_getD_sign Enclosure.neg (rows.getD r []) (ofInt 0) (ofInt 0) c.val hclt]
    exact neg_holds hrow
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map]; exact Nat.le_of_not_lt hclt), Option.getD_none]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hclt), Option.getD_none] at hrow
    have h0 : f r c = 0 := by
      rcases hrow with ⟨hlo, hhi⟩
      simp only [ofInt, zero_mul, Int.cast_zero, zero_div] at hlo hhi
      linarith
    dsimp only
    rw [h0, neg_zero]
    simpa using ofInt_holds 0

private lemma pow23zeros_holds :
    SignCertificate.PowersHold pow23zeros 22 (fun _ _ => 0) := by
  intro r hr c
  simp only [pow23zeros, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : r < 23), List.getElem?_range c.isLt,
    Option.map_some, Option.getD_some]
  simpa using ofInt_holds 0

private lemma addPoly2_holds {P Q : List (List Enclosure)} {f g : ℕ → Fin 8 → ℝ}
    (hP : SignCertificate.PowersHold P 22 f) (hQ : SignCertificate.PowersHold Q 22 g) :
    SignCertificate.PowersHold (addPoly2 P Q) 22 (fun r c => f r c + g r c) := by
  intro r hr c
  simp only [addPoly2, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : r < 23), List.getElem?_range c.isLt,
    Option.map_some, Option.getD_some]
  change ((P.getD r (List.replicate 8 (ofInt 0))).getD c.val (ofInt 0)).add
      ((Q.getD r (List.replicate 8 (ofInt 0))).getD c.val (ofInt 0)) |>.holds (f r c + g r c)
  rw [getD_replicate_eq P r c, getD_replicate_eq Q r c]
  exact add_holds (hP r hr c) (hQ r hr c)

private lemma shiftPoly_holds {P : List (List Enclosure)} {f : ℕ → Fin 8 → ℝ}
    (hP : SignCertificate.PowersHold P 22 f) (sh : ℕ) {mE : Enclosure} {mR : ℝ} (hm : mE.holds mR) :
    SignCertificate.PowersHold (shiftPoly P sh mE) 22
      (fun r c => if sh ≤ r then f (r - sh) c * mR else 0) := by
  intro r hr c
  simp only [shiftPoly, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : r < 23), Option.map_some, Option.getD_some]
  by_cases hge : sh ≤ r
  · rw [if_pos hge, if_pos hge]
    simp only [List.getElem?_map, List.getElem?_range c.isLt, Option.map_some, Option.getD_some]
    have hdef : (P.getD (r - sh) (List.replicate 8 (ofInt 0))).getD c.val (ofInt 0) =
        (P.getD (r - sh) []).getD c.val (ofInt 0) := getD_replicate_eq P (r - sh) c
    have hmul := mul_holds (hP (r - sh) (by omega) c) hm
    exact holds_of_enc_eq hmul (congrArg (fun E => E.mul mE) hdef.symm)
  · rw [if_neg hge, if_neg hge]
    simp only [List.getElem?_replicate, if_pos c.isLt, Option.getD_some]
    simpa using ofInt_holds 0

private lemma constLinPoly_holds {c0E c1E : Enclosure} {c0 c1 : ℝ}
    (h0 : c0E.holds c0) (h1 : c1E.holds c1) :
    SignCertificate.PowersHold (constLinPoly c0E c1E) 22
      (fun r c => if r = 0 ∧ c.val = 1 then c0 else if r = 1 ∧ c.val = 1 then c1 else 0) := by
  intro r hr c
  unfold constLinPoly setRow
  have hlen0 : pow23zeros.length = 23 := by simp [pow23zeros]
  rw [setAt_getD _ 1 r _ [] (by rw [setAt_length, hlen0]; omega)]
  by_cases hr1 : r = 1
  · subst hr1
    rw [if_pos rfl, addAt_getD _ 1 c.val c1E c.isLt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos c.isLt, Option.getD_some]
    by_cases hc1 : c.val = 1
    · rw [if_pos hc1]; simp only [Nat.one_ne_zero, false_and, ↓reduceIte, hc1, and_self]
      have h := add_holds (by simpa using ofInt_holds 0) h1
      rwa [zero_add] at h
    · rw [if_neg hc1]; simp only [Nat.one_ne_zero, false_and, ↓reduceIte, hc1, and_false]
      simpa using ofInt_holds 0
  · rw [if_neg hr1, setAt_getD pow23zeros 0 r _ [] (by rw [hlen0]; omega)]
    by_cases hr0 : r = 0
    · subst hr0
      rw [if_pos rfl, addAt_getD _ 1 c.val c0E c.isLt]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos c.isLt, Option.getD_some]
      by_cases hc1 : c.val = 1
      · rw [if_pos hc1]; simp only [hc1, and_self, ↓reduceIte]
        have h := add_holds (by simpa using ofInt_holds 0) h0
        rwa [zero_add] at h
      · rw [if_neg hc1]; simp only [hc1, and_false, ↓reduceIte]
        simpa using ofInt_holds 0
    · rw [if_neg hr0]
      simp only [hr0, hr1, false_and, ↓reduceIte]
      exact pow23zeros_holds r hr c

private lemma aPoly_holds {P : List (List Enclosure)} {f : ℕ → Fin 8 → ℝ}
    (hP : SignCertificate.PowersHold P 20 f) :
    SignCertificate.PowersHold (aPoly P) 22
      (fun r c => if r ≤ 20 ∧ c.val ≠ 0 then -(f r c) else 0) := by
  intro r hr c
  simp only [aPoly, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : r < 23), Option.map_some, Option.getD_some]
  by_cases h21 : 21 ≤ r
  · rw [if_pos h21, if_neg (by omega)]
    simp only [List.getElem?_replicate, if_pos c.isLt, Option.getD_some]
    simpa using ofInt_holds 0
  · rw [if_neg h21]
    simp only [List.getElem?_map, List.getElem?_range c.isLt, Option.map_some, Option.getD_some]
    by_cases hc0 : c.val = 0
    · rw [if_pos hc0, if_neg (by omega)]
      simpa using ofInt_holds 0
    · rw [if_neg hc0, if_pos ⟨by omega, hc0⟩]
      change (((P.getD r (List.replicate 8 (ofInt 0))).getD c.val (ofInt 0)).neg).holds (-(f r c))
      rw [getD_replicate_eq P r c]
      exact neg_holds (hP r (by omega) c)

private lemma dPoly_holds {P : List (List Enclosure)} {f : ℕ → Fin 8 → ℝ}
    (hP : SignCertificate.PowersHold P 20 f) :
    SignCertificate.PowersHold (dPoly P) 22
      (fun r c =>
        if r ≤ 20 then
          if c.val = 0 then 0
          else if c.val = 1 then -(f r c) - SignCertificate.Z * f r 0
          else -(f r c)
        else 0) := by
  intro r hr c
  simp only [dPoly, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : r < 23), Option.map_some, Option.getD_some]
  by_cases h21 : 21 ≤ r
  · rw [if_pos h21, if_neg (by omega)]
    simp only [List.getElem?_replicate, if_pos c.isLt, Option.getD_some]
    simpa using ofInt_holds 0
  · rw [if_neg h21, if_pos (by omega)]
    simp only [List.getElem?_map, List.getElem?_range c.isLt, Option.map_some, Option.getD_some]
    by_cases hc0 : c.val = 0
    · rw [if_pos hc0, if_pos hc0]; simpa using ofInt_holds 0
    · rw [if_neg hc0, if_neg hc0]
      by_cases hc1 : c.val = 1
      · rw [if_pos hc1, if_pos hc1]
        change ((((P.getD r (List.replicate 8 (ofInt 0))).getD c.val (ofInt 0)).neg).sub
          (zEnc.mul ((P.getD r (List.replicate 8 (ofInt 0))).getD 0 (ofInt 0)))).holds
          (-(f r c) - SignCertificate.Z * f r 0)
        rw [getD_replicate_eq P r c, getD_replicate_eq P r ⟨0, by decide⟩]
        exact sub_holds (neg_holds (hP r (by omega) c))
          (mul_holds (by simpa [zEnc] using ofRat_holds 391 1000 (by decide)) (hP r (by omega) 0))
      · rw [if_neg hc1, if_neg hc1]
        change (((P.getD r (List.replicate 8 (ofInt 0))).getD c.val (ofInt 0)).neg).holds (-(f r c))
        rw [getD_replicate_eq P r c]
        exact neg_holds (hP r (by omega) c)

private lemma shiftPoly_eval (e : SignCertificate.Parameters) (f : ℕ → Fin 8 → ℝ)
    (hvanish : ∀ r, 20 < r → ∀ c, f r c = 0) (sh : ℕ) (hsh : sh ≤ 2) (mR t : ℝ) :
    ∑ r ∈ Finset.range 23, t ^ r *
      SignCertificate.rowValue e (fun c => if sh ≤ r then f (r - sh) c * mR else 0) =
      t ^ sh * mR * (∑ r ∈ Finset.range 21, t ^ r * SignCertificate.rowValue e (f r)) := by
  have hrow (r : ℕ) :
      SignCertificate.rowValue e (fun c => if sh ≤ r then f (r - sh) c * mR else 0) =
        if sh ≤ r then mR * SignCertificate.rowValue e (f (r - sh)) else 0 := by
    by_cases h : sh ≤ r
    · simp only [h, ↓reduceIte, SignCertificate.rowValue, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    · simp [h, SignCertificate.rowValue]
  simp_rw [hrow]
  rw [Finset.mul_sum]
  have hsplit : ∑ r ∈ Finset.range 23, t ^ r * (if sh ≤ r then mR * SignCertificate.rowValue e (f (r - sh)) else 0) =
      ∑ r ∈ Finset.range (23 - sh), t ^ (r + sh) * (mR * SignCertificate.rowValue e (f r)) := by
    have h1 : 23 = sh + (23 - sh) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add]
    have hlow : ∑ r ∈ Finset.range sh, t ^ r * (if sh ≤ r then mR * SignCertificate.rowValue e (f (r - sh)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [if_neg (by have := Finset.mem_range.mp hr; omega), mul_zero]
    rw [hlow, zero_add]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [if_pos (by omega), show sh + r - sh = r by omega, add_comm sh r]
  rw [hsplit]
  have htail : ∑ r ∈ Finset.range (23 - sh), t ^ (r + sh) * (mR * SignCertificate.rowValue e (f r)) =
      ∑ r ∈ Finset.range 21, t ^ (r + sh) * (mR * SignCertificate.rowValue e (f r)) := by
    have hle : 21 ≤ 23 - sh := by omega
    rw [show 23 - sh = 21 + (23 - sh - 21) by omega, Finset.sum_range_add]
    have h0 : ∑ x ∈ Finset.range (23 - sh - 21),
        t ^ (21 + x + sh) * (mR * SignCertificate.rowValue e (f (21 + x))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hrv : SignCertificate.rowValue e (f (21 + x)) = 0 := by
        unfold SignCertificate.rowValue
        refine Finset.sum_eq_zero fun c _ => by rw [hvanish (21 + x) (by omega) c, zero_mul]
      rw [hrv, mul_zero, mul_zero]
    rw [h0, add_zero]
  rw [htail]
  refine Finset.sum_congr rfl fun r _ => by rw [pow_add]; ring

private lemma addPoly2_eval (e : SignCertificate.Parameters) (f g : ℕ → Fin 8 → ℝ) (t : ℝ) :
    ∑ r ∈ Finset.range 23, t ^ r * SignCertificate.rowValue e (fun c => f r c + g r c) =
      (∑ r ∈ Finset.range 23, t ^ r * SignCertificate.rowValue e (f r)) +
      (∑ r ∈ Finset.range 23, t ^ r * SignCertificate.rowValue e (g r)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold SignCertificate.rowValue
  simp_rw [add_mul, Finset.sum_add_distrib, mul_add]

private lemma constLinPoly_eval (e : SignCertificate.Parameters) (c0 c1 t : ℝ) :
    ∑ r ∈ Finset.range 23, t ^ r *
      SignCertificate.rowValue e (fun c => if r = 0 ∧ c.val = 1 then c0 else if r = 1 ∧ c.val = 1 then c1 else 0) =
      c0 + c1 * t := by
  have hrow (r : ℕ) :
      SignCertificate.rowValue e (fun c => if r = 0 ∧ c.val = 1 then c0 else if r = 1 ∧ c.val = 1 then c1 else 0) =
        if r = 0 then c0 else if r = 1 then c1 else 0 := by
    unfold SignCertificate.rowValue
    by_cases h0 : r = 0
    · subst h0
      simp only [true_and, Nat.zero_ne_one, false_and, ↓reduceIte]
      rw [Finset.sum_eq_single (1 : Fin 8)]
      · simp [SignCertificate.Parameters.coord]
      · intro c _ hc; have hne : c.val ≠ 1 := fun h => hc (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases h1 : r = 1
      · subst h1
        simp only [Nat.one_ne_zero, false_and, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (1 : Fin 8)]
        · simp [SignCertificate.Parameters.coord]
        · intro c _ hc; have hne : c.val ≠ 1 := fun h => hc (Fin.ext h); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [h0, h1, false_and, ↓reduceIte]
        exact Finset.sum_eq_zero fun _ _ => zero_mul _
  simp_rw [hrow]
  rw [show (23 : ℕ) = 2 + 21 by decide, Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range 21, t ^ (2 + x) * (if 2 + x = 0 then c0 else if 2 + x = 1 then c1 else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp [show 2 + x ≠ 0 by omega, show 2 + x ≠ 1 by omega]
  rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
  simp [mul_comm]

private lemma rowValue_add_basis (e : SignCertificate.Parameters) (f : Fin 8 → ℝ)
    (idx : Fin 8) (val : ℝ) :
    SignCertificate.rowValue e (fun c => -(f c) + if c.val = idx.val then val else 0) =
      -SignCertificate.rowValue e f + val * e.coord idx := by
  unfold SignCertificate.rowValue
  simp_rw [add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_eq_single idx]
  · simp
  · intro c _ hc; have hne : c.val ≠ idx.val := fun h => hc (Fin.ext h); simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma rowValue_neg (e : SignCertificate.Parameters) (f : Fin 8 → ℝ) :
    SignCertificate.rowValue e (fun c => -(f c)) = -SignCertificate.rowValue e f := by
  unfold SignCertificate.rowValue
  simp_rw [neg_mul, Finset.sum_neg_distrib]

private lemma sum_range21_const0 (c : ℝ) (t : ℝ) :
    ∑ r ∈ Finset.range 21, t ^ r * (if r = 0 then c else 0) = c := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_range.mpr (by decide : 0 < 21)) h

private lemma sum_realT1_add_const0 (e : SignCertificate.Parameters) (m : ℕ) (y t val : ℝ) (idx : Fin 8) :
    ∑ r ∈ Finset.range 21, t ^ r *
      SignCertificate.rowValue e (fun c => -(realT1Row m y r c) + if r = 0 ∧ c.val = idx.val then val else 0) =
      val * e.coord idx - compWaveJetPoly1 e m (y * t) := by
  have hrv (r : ℕ) : SignCertificate.rowValue e
      (fun c => -(realT1Row m y r c) + if r = 0 ∧ c.val = idx.val then val else 0) =
      -SignCertificate.rowValue e (realT1Row m y r) + if r = 0 then val * e.coord idx else 0 := by
    by_cases hr0 : r = 0
    · subst hr0; simpa using rowValue_add_basis e (realT1Row m y 0) idx val
    · simp only [hr0, false_and, ↓reduceIte, add_zero]
      exact rowValue_neg e (realT1Row m y r)
  simp_rw [hrv, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_realT1Row_eq, sum_range21_const0]
  ring

private lemma rowValue_exc_split (e : SignCertificate.Parameters) (f : Fin 8 → ℝ) :
    -(SignCertificate.rowValue e f) =
      (1 - e.z / SignCertificate.Z) *
        SignCertificate.rowValue e (fun c => if c.val ≠ 0 then -(f c) else 0) +
      (e.z / SignCertificate.Z) *
        SignCertificate.rowValue e (fun c =>
          if c.val = 0 then 0 else if c.val = 1 then -(f c) - SignCertificate.Z * f 0 else -(f c)) := by
  unfold SignCertificate.rowValue
  simp only [Fin.sum_univ_eight, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat,
    SignCertificate.Parameters.coord, Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hZne : SignCertificate.Z ≠ 0 := by norm_num [SignCertificate.Z]
  norm_num
  field_simp [hZne]
  ring

private def excPolyGen (q1 : Enclosure) (P : List (List Enclosure)) (idx : ℕ) : List (List Enclosure) :=
  let inv3 := ofRat 1 3 (by decide)
  let A := aPoly P
  let D := dPoly P
  match idx with
  | 0 => addPolys [constLinPoly q1 (ofInt 0), shiftPoly A 1]
  | 1 =>
    addPolys [ constLinPoly (q1.mul zEnc) q1
             , shiftPoly (addPolys [mulB1 A, mulB1 A, mulB0 D]) 0 inv3 ]
  | 2 =>
    addPolys [ constLinPoly ((ofInt 2).mul (q1.mul zEnc)) q1
             , shiftPoly (addPolys [mulB2 A, mulB1 D, mulB1 D]) 0 inv3 ]
  | _ => addPolys [constLinPoly ((ofInt 3).mul (q1.mul zEnc)) q1, mulB2 D]

private lemma excPoly_eq_gen (idx : ℕ) :
    excPoly idx = excPolyGen (qAt piTight coeffList 1) excT1Rows idx := by
  unfold excPoly excPolyGen; rfl

private lemma excPolyGen_holds (e : SignCertificate.Parameters) (t : ℝ)
    (q1 : Enclosure) (hq1 : q1.holds (minorantQN 1))
    (P : List (List Enclosure)) (hp1 : SignCertificate.PowersHold P 20 (realT1Row 1 1)) :
    let aF : ℕ → Fin 8 → ℝ := fun r c => if r ≤ 20 ∧ c.val ≠ 0 then -(realT1Row 1 1 r c) else 0
    let dF : ℕ → Fin 8 → ℝ := fun r c =>
      if r ≤ 20 then
        if c.val = 0 then 0
        else if c.val = 1 then -(realT1Row 1 1 r c) - SignCertificate.Z * realT1Row 1 1 r 0
        else -(realT1Row 1 1 r c)
      else 0
    let A : ℝ := ∑ r ∈ Finset.range 21, t ^ r * SignCertificate.rowValue e (aF r)
    let D : ℝ := ∑ r ∈ Finset.range 21, t ^ r * SignCertificate.rowValue e (dF r)
    ∀ i < 4, SignCertificate.CellValue (excPolyGen q1 P i) 22 e t (SignCertificate.exceptionalRow t A D i) := by
  intro aF dF A D
  have haP : SignCertificate.PowersHold (aPoly P) 22 aF := aPoly_holds hp1
  have hdP : SignCertificate.PowersHold (dPoly P) 22 dF := dPoly_holds hp1
  have haV : ∀ r, 20 < r → ∀ c, aF r c = 0 := fun r hr c => by simp [aF, show ¬ r ≤ 20 by omega]
  have hdV : ∀ r, 20 < r → ∀ c, dF r c = 0 := fun r hr c => by simp [dF, show ¬ r ≤ 20 by omega]
  have hZ : zEnc.holds SignCertificate.Z := by simpa [zEnc] using ofRat_holds 391 1000 (by decide)
  have h1 : (ofInt 1).holds (1 : ℝ) := by simpa using ofInt_holds 1
  have h0 : (ofInt 0).holds (0 : ℝ) := by simpa using ofInt_holds 0
  have hinv3 : (ofRat 1 3 (by decide)).holds ((1 : ℝ) / 3) := by simpa using ofRat_holds 1 3 (by decide)
  have h0sum : ∑ r ∈ Finset.range 23, t ^ r * SignCertificate.rowValue e (fun _ => 0) = 0 := by
    simp [SignCertificate.rowValue]
  have hmulB0 {Q : List (List Enclosure)} {f : ℕ → Fin 8 → ℝ}
      (hQ : SignCertificate.PowersHold Q 22 f) (hV : ∀ r, 20 < r → ∀ c, f r c = 0) :
      ∃ g, SignCertificate.PowersHold (mulB0 Q) 22 g ∧
        ∑ r ∈ Finset.range 23, t ^ r * SignCertificate.rowValue e (g r) =
          t ^ 2 * (∑ r ∈ Finset.range 21, t ^ r * SignCertificate.rowValue e (f r)) := by
    refine ⟨fun r c => if 2 ≤ r then f (r - 2) c * 1 else 0, shiftPoly_holds hQ 2 h1, ?_⟩
    simpa using shiftPoly_eval e f hV 2 (by decide) 1 t
  have hmulB1 {Q : List (List Enclosure)} {f : ℕ → Fin 8 → ℝ}
      (hQ : SignCertificate.PowersHold Q 22 f) (hV : ∀ r, 20 < r → ∀ c, f r c = 0) :
      ∃ g, SignCertificate.PowersHold (mulB1 Q) 22 g ∧
        ∑ r ∈ Finset.range 23, t ^ r * SignCertificate.rowValue e (g r) =
          (t ^ 2 + 2 * SignCertificate.Z * t) * (∑ r ∈ Finset.range 21, t ^ r * SignCertificate.rowValue e (f r)) := by
    have hs2 := shiftPoly_holds hQ 2 h1
    have hs1 := shiftPoly_holds hQ 1 (mul_holds (by simpa using ofInt_holds 2) hZ)
    refine ⟨_, addPoly2_holds hs2 (addPoly2_holds hs1 pow23zeros_holds), ?_⟩
    rw [addPoly2_eval, addPoly2_eval, shiftPoly_eval e f hV 2 (by decide) 1 t,
      shiftPoly_eval e f hV 1 (by decide) (2 * SignCertificate.Z) t, h0sum]
    ring
  have hmulB2 {Q : List (List Enclosure)} {f : ℕ → Fin 8 → ℝ}
      (hQ : SignCertificate.PowersHold Q 22 f) (hV : ∀ r, 20 < r → ∀ c, f r c = 0) :
      ∃ g, SignCertificate.PowersHold (mulB2 Q) 22 g ∧
        ∑ r ∈ Finset.range 23, t ^ r * SignCertificate.rowValue e (g r) =
          (t ^ 2 + 4 * SignCertificate.Z * t + 6 * SignCertificate.Z ^ 2) *
            (∑ r ∈ Finset.range 21, t ^ r * SignCertificate.rowValue e (f r)) := by
    have hs2 := shiftPoly_holds hQ 2 h1
    have hs1 := shiftPoly_holds hQ 1 (mul_holds (by simpa using ofInt_holds 4) hZ)
    have hs0 := shiftPoly_holds hQ 0 (mul_holds (by simpa using ofInt_holds 6) (mul_holds hZ hZ))
    refine ⟨_, addPoly2_holds hs2 (addPoly2_holds hs1 (addPoly2_holds hs0 pow23zeros_holds)), ?_⟩
    rw [addPoly2_eval, addPoly2_eval, addPoly2_eval,
      shiftPoly_eval e f hV 2 (by decide) 1 t,
      shiftPoly_eval e f hV 1 (by decide) (4 * SignCertificate.Z) t,
      shiftPoly_eval e f hV 0 (by decide) (6 * (SignCertificate.Z * SignCertificate.Z)) t, h0sum]
    ring
  intro i hi
  interval_cases i
  · unfold excPolyGen addPolys
    refine ⟨_, addPoly2_holds (constLinPoly_holds hq1 h0)
      (addPoly2_holds (shiftPoly_holds haP 1 h1) pow23zeros_holds), ?_⟩
    rw [addPoly2_eval, addPoly2_eval, constLinPoly_eval,
      shiftPoly_eval e aF haV 1 (by decide) 1 t, h0sum]
    simp [SignCertificate.exceptionalRow, A]
  · unfold excPolyGen addPolys
    obtain ⟨gA, hgA, heA⟩ := hmulB1 haP haV
    obtain ⟨gD, hgD, heD⟩ := hmulB0 hdP hdV
    have hsumP := addPoly2_holds hgA (addPoly2_holds hgA (addPoly2_holds hgD pow23zeros_holds))
    have hsh := shiftPoly_holds hsumP 0 hinv3
    refine ⟨_, addPoly2_holds (constLinPoly_holds (mul_holds hq1 hZ) hq1)
      (addPoly2_holds hsh pow23zeros_holds), ?_⟩
    rw [addPoly2_eval, addPoly2_eval, constLinPoly_eval, h0sum]
    have hsh_eval : ∑ r ∈ Finset.range 23, t ^ r * SignCertificate.rowValue e
        (fun c => if 0 ≤ r then (gA (r - 0) c + (gA (r - 0) c + (gD (r - 0) c + 0))) * (1 / 3) else 0) =
        (1 / 3) * (∑ r ∈ Finset.range 23, t ^ r * SignCertificate.rowValue e
          (fun c => gA r c + (gA r c + (gD r c + 0)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, SignCertificate.rowValue, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hsh_eval, addPoly2_eval, addPoly2_eval, addPoly2_eval, heA, heD, h0sum]
    simp [SignCertificate.exceptionalRow, A, D]; ring
  · unfold excPolyGen addPolys
    obtain ⟨gA, hgA, heA⟩ := hmulB2 haP haV
    obtain ⟨gD, hgD, heD⟩ := hmulB1 hdP hdV
    have hsumP := addPoly2_holds hgA (addPoly2_holds hgD (addPoly2_holds hgD pow23zeros_holds))
    have hsh := shiftPoly_holds hsumP 0 hinv3
    refine ⟨_, addPoly2_holds (constLinPoly_holds (mul_holds (by simpa using ofInt_holds 2) (mul_holds hq1 hZ)) hq1)
      (addPoly2_holds hsh pow23zeros_holds), ?_⟩
    rw [addPoly2_eval, addPoly2_eval, constLinPoly_eval, h0sum]
    have hsh_eval : ∑ r ∈ Finset.range 23, t ^ r * SignCertificate.rowValue e
        (fun c => if 0 ≤ r then (gA (r - 0) c + (gD (r - 0) c + (gD (r - 0) c + 0))) * (1 / 3) else 0) =
        (1 / 3) * (∑ r ∈ Finset.range 23, t ^ r * SignCertificate.rowValue e
          (fun c => gA r c + (gD r c + (gD r c + 0)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, SignCertificate.rowValue, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hsh_eval, addPoly2_eval, addPoly2_eval, addPoly2_eval, heA, heD, h0sum]
    simp [SignCertificate.exceptionalRow, A, D]; ring
  · unfold excPolyGen addPolys
    obtain ⟨gD, hgD, heD⟩ := hmulB2 hdP hdV
    refine ⟨_, addPoly2_holds (constLinPoly_holds (mul_holds (by simpa using ofInt_holds 3) (mul_holds hq1 hZ)) hq1)
      (addPoly2_holds hgD pow23zeros_holds), ?_⟩
    rw [addPoly2_eval, addPoly2_eval, constLinPoly_eval, heD, h0sum]
    simp [SignCertificate.exceptionalRow, D]; ring

private lemma ordTgt1_eq_none {m : ℕ} {s : ℤ} (h : ordTgt1 m s = none) : m = 1 ∧ s = 1 := by
  unfold ordTgt1 at h
  split at h <;> simp_all

private lemma cellPolynomials_ord_holds (e : SignCertificate.Parameters) (z : ℝ)
    (hew : e.w = Real.exp ((1 - 3) / z)) (he1 : e.coord 1 = 1) (he3 : e.coord 3 = e.w)
    {m : ℕ} {Y : Enclosure} {y : ℝ} (t : ℝ)
    (P : List (List Enclosure)) (hl1 : P.length = 21)
    (hp1 : SignCertificate.PowersHold P 20 (realT1Row m y))
    {tgt : Enclosure} (hcase : ordTgt1 m (ySignZ Y) = some tgt) :
    SignCertificate.CellValue (patchNegT1 m (ySignZ Y) (negRows P)) 20 e t
      (SignCertificate.ordinaryFloor z m - compWaveJetPoly1 e m (y * t)) := by
  obtain ⟨hnegLen, hnegP⟩ := negRows_holds hl1 hp1
  have hq1 := qAt_holds_minorantQN 1 (by decide)
  have h2z_pos : 0 < ((ofInt 2).mul zEnc).lo := by
    have hr := signSound_ready
    simp only [signSoundReady, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact hr.2
  unfold patchNegT1
  by_cases hm1 : m = 1 ∧ ySignZ Y = -1
  · rw [if_pos hm1]
    have hdiv : (divOr (qAt piTight coeffList 1) ((ofInt 2).mul zEnc)).holds (minorantQN 1 / (2 * SignCertificate.Z)) := by
      unfold divOr; rw [dite_eq_left h2z_pos]
      exact div_holds (Or.inl h2z_pos) hq1
        (mul_holds (by simpa using ofInt_holds 2) (by simpa [zEnc] using ofRat_holds 391 1000 (by decide)))
    refine ⟨fun r c => -(realT1Row m y r c) + if r = 0 ∧ c.val = (1 : Fin 8).val then minorantQN 1 / (2 * SignCertificate.Z) else 0, ?_, ?_⟩
    · intro r hr c
      unfold setRow
      rw [setAt_getD _ 0 r _ [] (by omega)]
      dsimp only
      by_cases hr0 : r = 0
      · subst hr0
        rw [if_pos rfl, addAt_getD _ 1 c.val _ c.isLt]
        have hdef : (negRows P).getD 0 (List.replicate 8 (ofInt 0)) = (negRows P).getD 0 [] := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < (negRows P).length),
            Option.getD_some]
        rw [hdef]
        by_cases hc1 : c.val = 1
        · rw [if_pos hc1, if_pos ⟨rfl, hc1⟩]; exact add_holds (hnegP 0 hr c) hdiv
        · rw [if_neg hc1, if_neg (by omega), add_zero]; exact hnegP 0 hr c
      · rw [if_neg hr0, if_neg (by omega), add_zero]; exact hnegP r hr c
    · rw [sum_realT1_add_const0 e m y t (minorantQN 1 / (2 * SignCertificate.Z)) 1, he1, mul_one]
      simp only [SignCertificate.ordinaryFloor, hm1.1, ↓reduceIte]
  · rw [if_neg hm1]
    by_cases hm3 : m = 3
    · rw [if_pos hm3]
      have hmul45 : ((ofRat 4 5 (by decide)).mul (qAt piTight coeffList 1)).holds (0.8 * minorantQN 1) :=
        holds_of_eq (mul_holds (ofRat_holds 4 5 (by decide)) hq1) (by norm_num)
      refine ⟨fun r c => -(realT1Row m y r c) + if r = 0 ∧ c.val = (3 : Fin 8).val then 0.8 * minorantQN 1 else 0, ?_, ?_⟩
      · intro r hr c
        unfold setRow
        rw [setAt_getD _ 0 r _ [] (by omega)]
        dsimp only
        by_cases hr0 : r = 0
        · subst hr0
          rw [if_pos rfl, addAt_getD _ 3 c.val _ c.isLt]
          have hdef : (negRows P).getD 0 (List.replicate 8 (ofInt 0)) = (negRows P).getD 0 [] := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < (negRows P).length),
              Option.getD_some]
          rw [hdef]
          by_cases hc3 : c.val = 3
          · rw [if_pos hc3, if_pos ⟨rfl, hc3⟩]; exact add_holds (hnegP 0 hr c) hmul45
          · rw [if_neg hc3, if_neg (by omega), add_zero]; exact hnegP 0 hr c
        · rw [if_neg hr0, if_neg (by omega), add_zero]; exact hnegP r hr c
      · rw [sum_realT1_add_const0 e m y t (0.8 * minorantQN 1) 3, he3, hew, hm3]
        unfold SignCertificate.ordinaryFloor
        rw [if_neg (by decide : (3 : ℕ) ≠ 1), if_pos rfl]
    · rw [if_neg hm3]
      have hm1_ne : m ≠ 1 := by
        intro h; subst h
        have : ySignZ Y = 1 ∨ ySignZ Y = -1 := by unfold ySignZ; split_ifs <;> simp
        rcases this with hs | hs
        · simp [ordTgt1, hs] at hcase
        · exact hm1 ⟨rfl, hs⟩
      refine ⟨fun r c => -(realT1Row m y r c), hnegP, ?_⟩
      dsimp only
      have hsum : ∑ r ∈ Finset.range 21, t ^ r * SignCertificate.rowValue e (fun c => -(realT1Row m y r c)) =
          -compWaveJetPoly1 e m (y * t) := by
        simp_rw [rowValue_neg, mul_neg, Finset.sum_neg_distrib]
        rw [sum_realT1Row_eq]
      rw [hsum, SignCertificate.ordinaryFloor, if_neg hm1_ne, if_neg hm3, zero_sub]

private lemma cellPolynomials_exc_holds (e : SignCertificate.Parameters) (z : ℝ)
    (hez : e.z = z) (t : ℝ)
    (hp1 : SignCertificate.PowersHold excT1Rows 20 (realT1Row 1 1)) :
    ∃ A D, -compWaveJetPoly1 e 1 (1 * t) = (1 - z / SignCertificate.Z) * A + (z / SignCertificate.Z) * D ∧
      ∀ i < 4, SignCertificate.CellValue (excPoly i) 22 e t (SignCertificate.exceptionalRow t A D i) := by
  let aF : ℕ → Fin 8 → ℝ := fun r c => if r ≤ 20 ∧ c.val ≠ 0 then -(realT1Row 1 1 r c) else 0
  let dF : ℕ → Fin 8 → ℝ := fun r c =>
    if r ≤ 20 then
      if c.val = 0 then 0
      else if c.val = 1 then -(realT1Row 1 1 r c) - SignCertificate.Z * realT1Row 1 1 r 0
      else -(realT1Row 1 1 r c)
    else 0
  let A : ℝ := ∑ r ∈ Finset.range 21, t ^ r * SignCertificate.rowValue e (aF r)
  let D : ℝ := ∑ r ∈ Finset.range 21, t ^ r * SignCertificate.rowValue e (dF r)
  have hAD : -compWaveJetPoly1 e 1 (1 * t) = (1 - z / SignCertificate.Z) * A + (z / SignCertificate.Z) * D := by
    rw [← sum_realT1Row_eq e 1 1 t, ← Finset.sum_neg_distrib]
    dsimp only [A, D]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr20 : r ≤ 20 := by have := Finset.mem_range.mp hr; omega
    have hrow_eq := rowValue_exc_split e (realT1Row 1 1 r)
    rw [hez] at hrow_eq
    have ha_eq : aF r = fun c => if c.val ≠ 0 then -(realT1Row 1 1 r c) else 0 := by
      funext c; simp [aF, hr20]
    have hd_eq : dF r = fun c =>
        if c.val = 0 then 0 else if c.val = 1 then -(realT1Row 1 1 r c) - SignCertificate.Z * realT1Row 1 1 r 0
        else -(realT1Row 1 1 r c) := by
      funext c; simp [dF, hr20]
    rw [ha_eq, hd_eq, show -(t ^ r * SignCertificate.rowValue e (realT1Row 1 1 r)) =
        t ^ r * (-(SignCertificate.rowValue e (realT1Row 1 1 r))) by ring, hrow_eq]
    ring
  refine ⟨A, D, hAD, fun i hi => ?_⟩
  rw [excPoly_eq_gen i]
  exact excPolyGen_holds e t (qAt piTight coeffList 1) (qAt_holds_minorantQN 1 (by decide))
    excT1Rows hp1 i hi

theorem cellPolynomials_holds {α : ℝ} (hα : 1 ≤ α) {m : ℕ} {Y : Enclosure}
    (hrow : (m, Y) ∈ cells) {y : ℝ} (hy : Y.holds y) (t : ℝ) :
    SignCertificate.CellPolynomials (SignCertificate.gaussianParameters hα) (minorantZ α hα)
      m Y t
      (compWaveJetPoly1 (SignCertificate.gaussianParameters hα) m (y * t))
      (compWaveJetPoly2 (SignCertificate.gaussianParameters hα) m (y * t)) := by
  have hez : (SignCertificate.gaussianParameters hα).z = minorantZ α hα := rfl
  have hew : (SignCertificate.gaussianParameters hα).w = Real.exp ((1 - 3) / minorantZ α hα) := by
    dsimp only [SignCertificate.gaussianParameters]; congr 1; ring
  have he1 : (SignCertificate.gaussianParameters hα).coord 1 = 1 := rfl
  have he3 : (SignCertificate.gaussianParameters hα).coord 3 = (SignCertificate.gaussianParameters hα).w := rfl
  generalize SignCertificate.gaussianParameters hα = e at hez hew he1 he3 ⊢
  obtain ⟨hl1, _, hp1, hp2⟩ := buildT1T2_holds hrow hy
  refine ⟨⟨realT2Row m y, hp2, sum_realT2Row_eq e m y t⟩, ?_⟩
  cases hcase : ordTgt1 m (ySignZ Y) with
  | some tgt =>
    exact cellPolynomials_ord_holds e (minorantZ α hα) hew he1 he3 t _ hl1 hp1 hcase
  | none =>
    have hmY : m = 1 ∧ Y = ofInt 1 := by
      rcases ordTgt1_eq_none hcase with ⟨rfl, hsign⟩
      simp only [cells, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hrow
      rcases hrow with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hrest
      · exfalso
        have hneg : ySignZ (ofInt (-1)) = -1 := by
          unfold ySignZ ofInt; dsimp only
          rw [if_neg (by have := scale_pos; omega)]
        omega
      · exact ⟨rfl, rfl⟩
      · rcases hrest with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rcases hmY with ⟨rfl, rfl⟩
    have hy1 : y = 1 := by
      rcases hy with ⟨hlo, hhi⟩
      simp only [ofInt, one_mul, div_self (by exact_mod_cast scale_pos.ne' : (scale : ℝ) ≠ 0)] at hlo hhi
      linarith
    subst hy1
    exact cellPolynomials_exc_holds e (minorantZ α hα) hez t hp1

/-! ### 8. Soundness of `trem` and Taylor remainder bound -/

private lemma mulPow_holds {I : Enclosure} {x : ℝ} (hI : I.holds x) (n : ℕ) :
    (mulPow I n).holds (x ^ n) := by
  induction n with
  | zero => simpa [mulPow] using ofInt_holds 1
  | succ k ih =>
    unfold mulPow
    rw [pow_succ]
    exact mul_holds ih hI

private lemma divOr_holds_pos {a b : Enclosure} {x y : ℝ}
    (hb : 0 < b.lo) (ha : a.holds x) (hby : b.holds y) :
    (divOr a b).holds (x / y) := by
  unfold divOr
  rw [dite_eq_left hb]
  exact div_holds (Or.inl hb) ha hby

private lemma eMyTerms_holds {kEnc yAbsEnc : Enclosure} {κ yAbs : ℝ}
    (hk : kEnc.holds κ) (hyAbs : yAbsEnc.holds yAbs) (m j : ℕ)
    (hready : envReadyForCell kEnc yAbsEnc m j = true) :
    let da := Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)
    let db := waveDamp κ (minorantH : ℝ) (minorantAtom (j : ℤ))
    let Ea := Real.pi * (κ - (minorantH : ℝ))
    let Eb := waveE κ (minorantH : ℝ) (minorantAtom (j : ℤ))
    let ell := Real.sqrt (waveX κ (minorantAtom (j : ℤ)))
    (eMyTerms kEnc yAbsEnc m j).1.holds
      (da ^ 2 * (yAbs * da) ^ 21 * Real.exp (-(Ea * (m : ℝ))) / ((Nat.factorial 23 : ℝ) * (1 - yAbs * da / 24))) ∧
    (eMyTerms kEnc yAbsEnc m j).2.holds
      (db ^ 2 * ell * (yAbs * db) ^ 21 * Real.exp (-(Eb * (m : ℝ))) / ((Nat.factorial 23 : ℝ) * (1 - yAbs * db / 24))) := by
  simp only [envReadyForCell, decide_eq_true_eq] at hready
  obtain ⟨hden, hXk, hA, hB, hAhi, hAlo, hBhi, hBlo, hdenA, hdenB⟩ := hready
  have ht := tFreq_holds j
  have hell := envParams_ell_holds kEnc (tFreq j) hk ht hden hXk
  have hda' := envParams_da_holds kEnc hSmall (tFreq j) hk ht hA
  have hda : (envParams kEnc hSmall (tFreq j)).2.1.holds
      (Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) := by
    have hcomm : (minorantAtom (j : ℤ)) ^ 2 + (κ - (minorantH : ℝ)) ^ 2 =
        (κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2 := add_comm _ _
    exact hcomm ▸ hda'
  have hdb := envParams_db_holds kEnc hSmall (tFreq j) hk hSmall_holds ht hden hB
  have hEa := envParams_Ea_holds kEnc hSmall (tFreq j) hk
  have hEb := envParams_Eb_holds kEnc hSmall (tFreq j) hk hSmall_holds ht hden
  have hm : (ofInt (m : ℤ)).holds (m : ℝ) := by simpa using ofInt_holds (m : ℤ)
  have hfact23 : fact23.holds (Nat.factorial 23 : ℝ) := by simpa [fact23] using ofInt_holds (Nat.factorial 23 : ℤ)
  have hinv24 : inv24.holds ((1 : ℝ) / 24) := by simpa [inv24] using ofRat_holds 1 24 (by decide)
  have hexpA := expNeg_holds_10 (mul_holds hEa hm) hAhi hAlo
  have hexpB := expNeg_holds_10 (mul_holds hEb hm) hBhi hBlo
  have hya := mul_holds hyAbs hda
  have hyb := mul_holds hyAbs hdb
  have hpA := mulPow_holds hya 21
  have hpB := mulPow_holds hyb 21
  have hsubA : ((ofInt 1).sub (((yAbsEnc.mul (envParams kEnc hSmall (tFreq j)).2.1).mul inv24))).holds
      (1 - yAbs * (Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) / 24) := by
    have h := sub_holds (by simpa using ofInt_holds 1) (mul_holds hya hinv24)
    have hmul : yAbs * (Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) * (1 / 24) =
        yAbs * (Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) / 24 := by
      rw [mul_one_div]
    exact hmul ▸ h
  have hsubB : ((ofInt 1).sub (((yAbsEnc.mul (envParams kEnc hSmall (tFreq j)).2.2.1).mul inv24))).holds
      (1 - yAbs * waveDamp κ (minorantH : ℝ) (minorantAtom (j : ℤ)) / 24) := by
    have h := sub_holds (by simpa using ofInt_holds 1) (mul_holds hyb hinv24)
    have hmul : yAbs * waveDamp κ (minorantH : ℝ) (minorantAtom (j : ℤ)) * (1 / 24) =
        yAbs * waveDamp κ (minorantH : ℝ) (minorantAtom (j : ℤ)) / 24 := by
      rw [mul_one_div]
    exact hmul ▸ h
  have hnumA := mul_holds (mul_holds (mul_holds hda hda) hpA) hexpA
  have hnumB := mul_holds (mul_holds (mul_holds (mul_holds hdb hdb) hell) hpB) hexpB
  have hdA := mul_holds hfact23 hsubA
  have hdB := mul_holds hfact23 hsubB
  refine ⟨?_, ?_⟩
  · have h := divOr_holds_pos hdenA hnumA hdA
    rwa [← pow_two] at h
  · have h := divOr_holds_pos hdenB hnumB hdB
    rwa [← pow_two] at h

private lemma dotCol_fin16_holds_sign (row col : List Enclosure)
    (vr vc : Fin 16 → ℝ)
    (hrow : ∀ j : Fin 16, (row.getD j.val (ofInt 0)).holds (vr j))
    (hcol : ∀ j : Fin 16, (col.getD j.val (ofInt 0)).holds (vc j)) :
    (dotCol row col).holds (∑ j : Fin 16, vr j * vc j) := by
  unfold dotCol
  have hgen : ∀ n (hn : n ≤ 16),
      ((List.range n).foldl (fun acc j =>
        acc.add ((row.getD j (ofInt 0)).mul (col.getD j (ofInt 0)))) (ofInt 0)).holds
        (∑ j : Fin 16, if j.val < n then vr j * vc j else 0) := by
    intro n hn
    induction n with
    | zero => simpa using ofInt_holds 0
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hstep := add_holds (ih (by omega))
        (mul_holds (hrow ⟨k, by omega⟩) (hcol ⟨k, by omega⟩))
      rwa [fin_sum_lt_succ (fun j : Fin 16 => vr j * vc j) k (by omega)]
  simpa using hgen 16 le_rfl

private lemma eMy_upper {K : ℕ} (kEnc yAbsEnc : Enclosure) (κ yAbs : ℝ)
    (hk : kEnc.holds κ) (hyAbs : yAbsEnc.holds yAbs) (m : ℕ)
    (hready : ∀ j < 16, envReadyForCell kEnc yAbsEnc m j = true)
    (sAbs : List (List Enclosure)) (hlen : sAbs.length = K)
    (vCols : Fin K → Fin 16 → ℝ)
    (hsAbs : ∀ k : Fin K, ∀ j : Fin 16, ((sAbs.getD k.val []).getD j.val (ofInt 0)).holds (vCols k j))
    (x1 x2 : Fin K → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hx1 : ∑ k : Fin K, |x1 k| ≤ B) (hx2 : ∑ k : Fin K, |x2 k| ≤ B)
    (hv_nn : ∀ k j, 0 ≤ vCols k j)
    (hga_nn : ∀ j : Fin 16, 0 ≤
      (Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) ^ 2 *
        (yAbs * (Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2))) ^ 21 *
        Real.exp (-(Real.pi * (κ - (minorantH : ℝ)) * (m : ℝ))) /
        ((Nat.factorial 23 : ℝ) * (1 - yAbs * (Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) / 24)))
    (hgb_nn : ∀ j : Fin 16, 0 ≤
      (waveDamp κ (minorantH : ℝ) (minorantAtom (j : ℤ))) ^ 2 *
        Real.sqrt (waveX κ (minorantAtom (j : ℤ))) *
        (yAbs * waveDamp κ (minorantH : ℝ) (minorantAtom (j : ℤ))) ^ 21 *
        Real.exp (-(waveE κ (minorantH : ℝ) (minorantAtom (j : ℤ)) * (m : ℝ))) /
        ((Nat.factorial 23 : ℝ) * (1 - yAbs * waveDamp κ (minorantH : ℝ) (minorantAtom (j : ℤ)) / 24))) :
    (∑ j : Fin 16,
      (∑ k : Fin K, |x1 k| * vCols k j) *
        ((Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) ^ 2 *
          (yAbs * (Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2))) ^ 21 *
          Real.exp (-(Real.pi * (κ - (minorantH : ℝ)) * (m : ℝ))) /
          ((Nat.factorial 23 : ℝ) * (1 - yAbs * (Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) / 24)))) +
    (∑ j : Fin 16,
      (∑ k : Fin K, |x2 k| * vCols k j) *
        ((waveDamp κ (minorantH : ℝ) (minorantAtom (j : ℤ))) ^ 2 *
          Real.sqrt (waveX κ (minorantAtom (j : ℤ))) *
          (yAbs * waveDamp κ (minorantH : ℝ) (minorantAtom (j : ℤ))) ^ 21 *
          Real.exp (-(waveE κ (minorantH : ℝ) (minorantAtom (j : ℤ)) * (m : ℝ))) /
          ((Nat.factorial 23 : ℝ) * (1 - yAbs * waveDamp κ (minorantH : ℝ) (minorantAtom (j : ℤ)) / 24)))) ≤
      B * SignCertificate.upper (eMy kEnc yAbsEnc m sAbs) := by
  let ga : Fin 16 → ℝ := fun j =>
    (Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) ^ 2 *
      (yAbs * (Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2))) ^ 21 *
      Real.exp (-(Real.pi * (κ - (minorantH : ℝ)) * (m : ℝ))) /
      ((Nat.factorial 23 : ℝ) * (1 - yAbs * (Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) / 24))
  let gb : Fin 16 → ℝ := fun j =>
    (waveDamp κ (minorantH : ℝ) (minorantAtom (j : ℤ))) ^ 2 *
      Real.sqrt (waveX κ (minorantAtom (j : ℤ))) *
      (yAbs * waveDamp κ (minorantH : ℝ) (minorantAtom (j : ℤ))) ^ 21 *
      Real.exp (-(waveE κ (minorantH : ℝ) (minorantAtom (j : ℤ)) * (m : ℝ))) /
      ((Nat.factorial 23 : ℝ) * (1 - yAbs * waveDamp κ (minorantH : ℝ) (minorantAtom (j : ℤ)) / 24))
  let rows := (List.range 16).map fun j => eMyTerms kEnc yAbsEnc m j
  let maxA := sAbs.foldl (fun best col => encMax best (dotCol (rows.map Prod.fst) col)) (ofInt 0)
  let maxB := sAbs.foldl (fun best col => encMax best (dotCol (rows.map Prod.snd) col)) (ofInt 0)
  have hrowA : ∀ j : Fin 16, ((rows.map Prod.fst).getD j.val (ofInt 0)).holds (ga j) := by
    intro j
    simp only [rows, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range j.isLt, Option.map_some, Option.getD_some, Function.comp_apply]
    exact (eMyTerms_holds hk hyAbs m j.val (hready j.val j.isLt)).1
  have hrowB : ∀ j : Fin 16, ((rows.map Prod.snd).getD j.val (ofInt 0)).holds (gb j) := by
    intro j
    simp only [rows, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range j.isLt, Option.map_some, Option.getD_some, Function.comp_apply]
    exact (eMyTerms_holds hk hyAbs m j.val (hready j.val j.isLt)).2
  have hcolA : ∀ k : Fin K, ∑ j : Fin 16, vCols k j * ga j ≤ (maxA.hi : ℝ) / scale := by
    intro k
    have hdot := dotCol_fin16_holds_sign (rows.map Prod.fst) (sAbs.getD k.val []) ga (vCols k) hrowA (hsAbs k)
    have hmem : sAbs.getD k.val [] ∈ sAbs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem (by omega)
    have hle : (dotCol (rows.map Prod.fst) (sAbs.getD k.val [])).hi ≤ maxA.hi := by
      have hm : (sAbs.foldl (fun best col => encMax best (dotCol (rows.map Prod.fst) col)) (ofInt 0)) =
          (sAbs.map (fun col => dotCol (rows.map Prod.fst) col)).foldl encMax (ofInt 0) := by
        rw [List.foldl_map]
      rw [show maxA = _ from hm]
      exact encMax_foldl_hi_le (ofInt 0) _ _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    have hsum_eq : ∑ j : Fin 16, vCols k j * ga j = ∑ j : Fin 16, ga j * vCols k j :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hsum_eq]
    exact hdot.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) (by exact_mod_cast scale_pos.le))
  have hcolB : ∀ k : Fin K, ∑ j : Fin 16, vCols k j * gb j ≤ (maxB.hi : ℝ) / scale := by
    intro k
    have hdot := dotCol_fin16_holds_sign (rows.map Prod.snd) (sAbs.getD k.val []) gb (vCols k) hrowB (hsAbs k)
    have hmem : sAbs.getD k.val [] ∈ sAbs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem (by omega)
    have hle : (dotCol (rows.map Prod.snd) (sAbs.getD k.val [])).hi ≤ maxB.hi := by
      have hm : (sAbs.foldl (fun best col => encMax best (dotCol (rows.map Prod.snd) col)) (ofInt 0)) =
          (sAbs.map (fun col => dotCol (rows.map Prod.snd) col)).foldl encMax (ofInt 0) := by
        rw [List.foldl_map]
      rw [show maxB = _ from hm]
      exact encMax_foldl_hi_le (ofInt 0) _ _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    have hsum_eq : ∑ j : Fin 16, vCols k j * gb j = ∑ j : Fin 16, gb j * vCols k j :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hsum_eq]
    exact hdot.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) (by exact_mod_cast scale_pos.le))
  have hmaxA_nn : 0 ≤ (maxA.hi : ℝ) / scale := by
    have h0 : (ofInt 0).hi ≤ maxA.hi := by
      have hgen : ∀ (xs : List (List Enclosure)) (init : Enclosure),
          init.hi ≤ (xs.foldl (fun best col => encMax best (dotCol (rows.map Prod.fst) col)) init).hi := by
        intro xs; induction xs with
        | nil => intro init; exact le_rfl
        | cons x xs ih =>
          intro init
          rw [List.foldl_cons]
          have hle : init.hi ≤ (encMax init (dotCol (rows.map Prod.fst) x)).hi := by
            unfold encMax; split_ifs <;> omega
          exact le_trans hle (ih _)
      exact hgen sAbs (ofInt 0)
    have h0z : (ofInt 0).hi = 0 := by change 0 * scale = 0; ring
    rw [h0z] at h0
    exact div_nonneg (by exact_mod_cast h0) (by exact_mod_cast scale_pos.le)
  have hmaxB_nn : 0 ≤ (maxB.hi : ℝ) / scale := by
    have h0 : (ofInt 0).hi ≤ maxB.hi := by
      have hgen : ∀ (xs : List (List Enclosure)) (init : Enclosure),
          init.hi ≤ (xs.foldl (fun best col => encMax best (dotCol (rows.map Prod.snd) col)) init).hi := by
        intro xs; induction xs with
        | nil => intro init; exact le_rfl
        | cons x xs ih =>
          intro init
          rw [List.foldl_cons]
          have hle : init.hi ≤ (encMax init (dotCol (rows.map Prod.snd) x)).hi := by
            unfold encMax; split_ifs <;> omega
          exact le_trans hle (ih _)
      exact hgen sAbs (ofInt 0)
    have h0z : (ofInt 0).hi = 0 := by change 0 * scale = 0; ring
    rw [h0z] at h0
    exact div_nonneg (by exact_mod_cast h0) (by exact_mod_cast scale_pos.le)
  have hA_bound : ∑ j : Fin 16, (∑ k : Fin K, |x1 k| * vCols k j) * ga j ≤ B * ((maxA.hi : ℝ) / scale) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ k : Fin K, ∑ j : Fin 16, |x1 k| * vCols k j * ga j
        = ∑ k : Fin K, |x1 k| * (∑ j : Fin 16, vCols k j * ga j) := by
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ k : Fin K, |x1 k| * ((maxA.hi : ℝ) / scale) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcolA k) (abs_nonneg _)
      _ = (∑ k : Fin K, |x1 k|) * ((maxA.hi : ℝ) / scale) := (Finset.sum_mul ..).symm
      _ ≤ B * ((maxA.hi : ℝ) / scale) := mul_le_mul_of_nonneg_right hx1 hmaxA_nn
  have hB_bound : ∑ j : Fin 16, (∑ k : Fin K, |x2 k| * vCols k j) * gb j ≤ B * ((maxB.hi : ℝ) / scale) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ k : Fin K, ∑ j : Fin 16, |x2 k| * vCols k j * gb j
        = ∑ k : Fin K, |x2 k| * (∑ j : Fin 16, vCols k j * gb j) := by
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ k : Fin K, |x2 k| * ((maxB.hi : ℝ) / scale) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcolB k) (abs_nonneg _)
      _ = (∑ k : Fin K, |x2 k|) * ((maxB.hi : ℝ) / scale) := (Finset.sum_mul ..).symm
      _ ≤ B * ((maxB.hi : ℝ) / scale) := mul_le_mul_of_nonneg_right hx2 hmaxB_nn
  have hadd_eq : SignCertificate.upper (eMy kEnc yAbsEnc m sAbs) =
      ((maxA.hi : ℝ) / scale) + ((maxB.hi : ℝ) / scale) := by
    unfold SignCertificate.upper eMy Enclosure.add
    dsimp only [maxA, maxB, rows]
    push_cast; rw [add_div]
  rw [hadd_eq, mul_add]
  exact add_le_add hA_bound hB_bound

private lemma realA1_row22_abs (e : SignCertificate.Parameters) :
    |∑ c : Fin 8, realA1 ⟨22, by decide⟩ c * e.coord c| = 3 / 500 := by
  have hrow : ∀ c : Fin 8, realA1 ⟨22, by decide⟩ c = if c = 1 then -3 / 500 else 0 := by
    intro c
    unfold realA1 realGamma1
    fin_cases c <;> simp [minorantC1] <;> norm_num
  simp_rw [hrow]
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · simp [SignCertificate.Parameters.coord]; norm_num
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma realA2_row22_abs (e : SignCertificate.Parameters) :
    |∑ c : Fin 8, realA2 ⟨22, by decide⟩ c * e.coord c| = 3 / 500 := by
  have hrow : ∀ c : Fin 8, realA2 ⟨22, by decide⟩ c = if c = 1 then 3 / 500 else 0 := by
    intro c
    unfold realA2 realGamma2
    fin_cases c <;> simp [minorantC2] <;> norm_num
  simp_rw [hrow]
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · simp [SignCertificate.Parameters.coord]; norm_num
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma realA1_top22_norm_le (e : SignCertificate.Parameters) :
    ∑ k : Fin 22, |∑ c : Fin 8, realA1 k.castSucc c * e.coord c| ≤ 3 := by
  have h := realA1_param_norm_lt e
  rw [Fin.sum_univ_castSucc] at h
  have h22 : 0 ≤ |∑ c : Fin 8, realA1 (Fin.last 22) c * e.coord c| := abs_nonneg _
  linarith

private lemma realA2_top22_norm_le (e : SignCertificate.Parameters) :
    ∑ k : Fin 22, |∑ c : Fin 8, realA2 k.castSucc c * e.coord c| ≤ 3 := by
  have h := realA2_param_norm_lt e
  rw [Fin.sum_univ_castSucc] at h
  have h22 : 0 ≤ |∑ c : Fin 8, realA2 (Fin.last 22) c * e.coord c| := abs_nonneg _
  linarith

private lemma compS1M_norm_le (e : SignCertificate.Parameters) (j : Fin 16) :
    ‖compS1M e j‖ ≤ ∑ k : Fin 22, |∑ c : Fin 8, realA1 k.castSucc c * e.coord c| * ‖realLCol k j‖ := by
  have heq : compS1M e j = ∑ k : Fin 22, realLCol k j * ((∑ c : Fin 8, realA1 k.castSucc c * e.coord c : ℝ) : ℂ) := by
    unfold compS1M realSa1M
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by push_cast; ring
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]

private lemma compS2M_norm_le (e : SignCertificate.Parameters) (j : Fin 16) :
    ‖compS2M e j‖ ≤ ∑ k : Fin 22, |∑ c : Fin 8, realA2 k.castSucc c * e.coord c| * ‖realLCol k j‖ := by
  have heq : compS2M e j = ∑ k : Fin 22, realLCol k j * ((∑ c : Fin 8, realA2 k.castSucc c * e.coord c : ℝ) : ℂ) := by
    unfold compS2M realSa2M
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by push_cast; ring
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]

private lemma compS1V_norm_le (e : SignCertificate.Parameters) (j : Fin 16) :
    ‖compS1V e j‖ ≤ |∑ c : Fin 8, realA1 ⟨22, by decide⟩ c * e.coord c| * ‖realVCol j‖ := by
  have heq : compS1V e j = realVCol j * ((∑ c : Fin 8, realA1 ⟨22, by decide⟩ c * e.coord c : ℝ) : ℂ) := by
    unfold compS1V realSa1V
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by push_cast; ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]

private lemma compS2V_norm_le (e : SignCertificate.Parameters) (j : Fin 16) :
    ‖compS2V e j‖ ≤ |∑ c : Fin 8, realA2 ⟨22, by decide⟩ c * e.coord c| * ‖realVCol j‖ := by
  have heq : compS2V e j = realVCol j * ((∑ c : Fin 8, realA2 ⟨22, by decide⟩ c * e.coord c : ℝ) : ℂ) := by
    unfold compS2V realSa2V
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by push_cast; ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]

private lemma wave_term_mono {a b d e0 v yAbs : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e0)
    (hv : 0 ≤ v) (hvy : v ≤ yAbs) (hdenY : 0 < 1 - yAbs * d / 24) :
    a * e0 * d ^ 2 * (v * d) ^ 21 / ((Nat.factorial 23 : ℝ) * (1 - v * d / 24)) ≤
      b * (d ^ 2 * (yAbs * d) ^ 21 * e0 / ((Nat.factorial 23 : ℝ) * (1 - yAbs * d / 24))) := by
  have hdenV : 1 - yAbs * d / 24 ≤ 1 - v * d / 24 := by
    have : v * d / 24 ≤ yAbs * d / 24 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvy hd) (by norm_num)
    linarith
  have hdenV_pos : 0 < 1 - v * d / 24 := lt_of_lt_of_le hdenY hdenV
  have hfac_pos : (0 : ℝ) < Nat.factorial 23 := by exact_mod_cast Nat.factorial_pos 23
  have hnum : a * e0 * d ^ 2 * (v * d) ^ 21 ≤ b * (d ^ 2 * (yAbs * d) ^ 21 * e0) := by
    have hpow : (v * d) ^ 21 ≤ (yAbs * d) ^ 21 :=
      pow_le_pow_left₀ (mul_nonneg hv hd) (mul_le_mul_of_nonneg_right hvy hd) 21
    have h1 : a * e0 * d ^ 2 * (v * d) ^ 21 ≤ b * e0 * d ^ 2 * (yAbs * d) ^ 21 := by
      have h2 : a * e0 * d ^ 2 ≤ b * e0 * d ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab he) (sq_nonneg d)
      exact mul_le_mul h2 hpow (pow_nonneg (mul_nonneg hv hd) 21)
        (mul_nonneg (mul_nonneg (ha.trans hab) he) (sq_nonneg d))
    linarith [h1]
  rw [← mul_div_assoc]
  have hb_nn : 0 ≤ b := ha.trans hab
  have hy_nn : 0 ≤ yAbs := hv.trans hvy
  exact div_le_div₀ (by positivity) hnum (mul_pos hfac_pos hdenY)
    (mul_le_mul_of_nonneg_left hdenV hfac_pos.le)

private lemma trem_upper_ge (m : ℕ) (Y : Enclosure) :
    3 * SignCertificate.upper (eMy hLarge Y.abs m mAbsCols) +
      (3 / 500 : ℝ) * SignCertificate.upper (eMy hSmall Y.abs m [vAbsCol]) ≤
      SignCertificate.upper (trem m Y) := by
  have h3 : ((ofInt 3).mul (eMy hLarge Y.abs m mAbsCols)).holds
      (3 * SignCertificate.upper (eMy hLarge Y.abs m mAbsCols)) := by
    have h := mul_holds (by simpa using ofInt_holds 3)
      (⟨div_le_div_of_nonneg_right (by exact_mod_cast (eMy hLarge Y.abs m mAbsCols).lo_le_hi)
        (by exact_mod_cast scale_pos.le), le_rfl⟩ : (eMy hLarge Y.abs m mAbsCols).holds (SignCertificate.upper _))
    exact h
  have h6 : ((ofRat 6 1000 (by decide)).mul (eMy hSmall Y.abs m [vAbsCol])).holds
      ((3 / 500 : ℝ) * SignCertificate.upper (eMy hSmall Y.abs m [vAbsCol])) := by
    have hr6 : (ofRat 6 1000 (by decide)).holds (3 / 500 : ℝ) := by
      convert ofRat_holds 6 1000 (by decide) using 1; norm_num
    exact mul_holds hr6
      (⟨div_le_div_of_nonneg_right (by exact_mod_cast (eMy hSmall Y.abs m [vAbsCol]).lo_le_hi)
        (by exact_mod_cast scale_pos.le), le_rfl⟩ : (eMy hSmall Y.abs m [vAbsCol]).holds (SignCertificate.upper _))
  exact (add_holds h3 h6).2

private lemma trem_bound_core (e : SignCertificate.Parameters) {m : ℕ} {Y : Enclosure}
    (hrow : (m, Y) ∈ cells) {y : ℝ} (hy : Y.holds y) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hvt : y * t ≠ 0) (swap : Bool) :
    |jetQuot (if swap then compWaveSum2 e else compWaveSum1 e) m (m + y * t) -
      (if swap then compWaveJetPoly2 e m (y * t) else compWaveJetPoly1 e m (y * t))| ≤
      SignCertificate.upper (trem m Y) := by
  have hr := signSound_ready
  simp only [signSoundReady, Bool.and_eq_true] at hr
  have hcell := List.all_eq_true.mp hr.1.2 (m, Y) hrow
  have hcAll := List.all_eq_true.mp hcell
  have hEnvH : ∀ j < 16, envReadyForCell hLarge Y.abs m j = true := fun j hj => by
    have h := hcAll j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true] at h; exact h.1.2
  have hEnvHh : ∀ j < 16, envReadyForCell hSmall Y.abs m j = true := fun j hj => by
    have h := hcAll j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true] at h; exact h.2
  have hyAbs : Y.abs.holds |y| := abs_holds hy
  have hv_le : |y * t| ≤ |y| := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg y) ht.2
  have hden_ok (kEnc : Enclosure) (κ : ℝ) (hk : kEnc.holds κ) (hkcase : kEnc = hLarge ∨ kEnc = hSmall)
      (hEnv : ∀ j < 16, envReadyForCell kEnc Y.abs m j = true) (j : Fin 16) :
      0 < 1 - |y| * (Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) / 24 ∧
      0 < 1 - |y| * waveDamp κ (minorantH : ℝ) (minorantAtom (j : ℤ)) / 24 := by
    have hpos := SignCertificate.taylor_denominators_positive hrow hkcase j.isLt
    have hre := hEnv j.val j.isLt
    simp only [envReadyForCell, decide_eq_true_eq] at hre
    have hda' := envParams_da_holds kEnc hSmall (tFreq j.val) hk (tFreq_holds j.val) hre.2.2.1
    have hda : (envParams kEnc hSmall (tFreq j.val)).2.1.holds
        (Real.pi * Real.sqrt ((κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) := by
      have hcomm : (minorantAtom (j : ℤ)) ^ 2 + (κ - (minorantH : ℝ)) ^ 2 =
          (κ - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2 := add_comm _ _
      exact hcomm ▸ hda'
    have hdb := envParams_db_holds kEnc hSmall (tFreq j.val) hk hSmall_holds (tFreq_holds j.val) hre.1 hre.2.2.2.1
    have hinv24 : inv24.holds ((1 : ℝ) / 24) := by simpa [inv24] using ofRat_holds 1 24 (by decide)
    have h1 := sub_holds (by simpa using ofInt_holds 1) (mul_holds (mul_holds hyAbs hda) hinv24)
    have h2 := sub_holds (by simpa using ofInt_holds 1) (mul_holds (mul_holds hyAbs hdb) hinv24)
    have h1pos : (0 : ℝ) < (((ofInt 1).sub ((Y.abs.mul (envParams kEnc hSmall (tFreq j.val)).2.1).mul inv24)).lo : ℝ) / scale :=
      div_pos (by exact_mod_cast hpos.1) (by exact_mod_cast scale_pos)
    have h2pos : (0 : ℝ) < (((ofInt 1).sub ((Y.abs.mul (envParams kEnc hSmall (tFreq j.val)).2.2.1).mul inv24)).lo : ℝ) / scale :=
      div_pos (by exact_mod_cast hpos.2) (by exact_mod_cast scale_pos)
    have h1' := h1.1
    rw [mul_one_div] at h1'
    have h2' := h2.1
    rw [mul_one_div] at h2'
    exact ⟨lt_of_lt_of_le h1pos h1', lt_of_lt_of_le h2pos h2'⟩
  have hH_pos : (0 : ℝ) < (minorantHH : ℝ) := by norm_num [minorantHH]
  have hh_pos : (0 : ℝ) < (minorantH : ℝ) := by norm_num [minorantH]
  let idx := Fin 16 × Fin 4
  let aFn : idx → ℂ := fun p =>
    if p.2.val = 0 then (if swap then compS2M e p.1 else compS1M e p.1)
    else if p.2.val = 1 then (if swap then compS1M e p.1 else compS2M e p.1) * realWaveLam (minorantHH : ℝ) p.1
    else if p.2.val = 2 then (if swap then compS2V e p.1 else compS1V e p.1)
    else (if swap then compS1V e p.1 else compS2V e p.1) * realWaveLam (minorantH : ℝ) p.1
  let wFn : idx → ℂ := fun p =>
    if p.2.val = 0 then realWaveWa (minorantHH : ℝ) p.1
    else if p.2.val = 1 then realWaveWb (minorantHH : ℝ) p.1
    else if p.2.val = 2 then realWaveWa (minorantH : ℝ) p.1
    else realWaveWb (minorantH : ℝ) p.1
  have hsum_eq : (if swap then compWaveSum2 e else compWaveSum1 e) =
      fun s => ∑ p : idx, waveReal (aFn p) (wFn p) s := by
    funext s
    rw [Fintype.sum_prod_type]
    have h3 : (3 : Fin 4).val = 3 := rfl
    cases swap <;> simp only [↓reduceIte, Bool.false_eq_true, compWaveSum1, compWaveSum2,
      Fin.sum_univ_four, aFn, wFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
      Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide] <;>
    exact Finset.sum_congr rfl fun j _ => by ring
  have hpoly_eq : (if swap then compWaveJetPoly2 e m (y * t) else compWaveJetPoly1 e m (y * t)) =
      ∑ p : idx, waveJetPoly (aFn p) (wFn p) m (y * t) := by
    rw [Fintype.sum_prod_type]
    have h3 : (3 : Fin 4).val = 3 := rfl
    cases swap <;> simp only [↓reduceIte, Bool.false_eq_true, compWaveJetPoly1, compWaveJetPoly2,
      Fin.sum_univ_four, aFn, wFn, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
      Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide] <;>
    exact Finset.sum_congr rfl fun j _ => by ring
  have hratio : ∀ p ∈ (Finset.univ : Finset idx), |y * t| * ‖wFn p‖ / 24 < 1 := by
    intro ⟨j, q⟩ _
    fin_cases q
    · simp only [wFn, ↓reduceIte, norm_realWaveWa]
      have hd := (hden_ok hLarge (minorantHH : ℝ) hLarge_holds (Or.inl rfl) hEnvH j).1
      have hle : |y * t| * (Real.pi * Real.sqrt (((minorantHH : ℝ) - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) / 24 ≤
          |y| * (Real.pi * Real.sqrt (((minorantHH : ℝ) - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) / 24 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv_le (by positivity)) (by norm_num)
      linarith
    · simp only [wFn, Nat.one_ne_zero, ↓reduceIte, norm_realWaveWb hH_pos.ne']
      have hd := (hden_ok hLarge (minorantHH : ℝ) hLarge_holds (Or.inl rfl) hEnvH j).2
      have hdb_nn : 0 ≤ waveDamp (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) := by
        unfold waveDamp; positivity
      have hle : |y * t| * waveDamp (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) / 24 ≤
          |y| * waveDamp (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) / 24 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv_le hdb_nn) (by norm_num)
      linarith
    · simp only [wFn, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, norm_realWaveWa]
      have hd := (hden_ok hSmall (minorantH : ℝ) hSmall_holds (Or.inr rfl) hEnvHh j).1
      have hle : |y * t| * (Real.pi * Real.sqrt (((minorantH : ℝ) - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) / 24 ≤
          |y| * (Real.pi * Real.sqrt (((minorantH : ℝ) - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) / 24 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv_le (by positivity)) (by norm_num)
      linarith
    · simp only [wFn, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, norm_realWaveWb hh_pos.ne']
      have hd := (hden_ok hSmall (minorantH : ℝ) hSmall_holds (Or.inr rfl) hEnvHh j).2
      have hdb_nn : 0 ≤ waveDamp (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) := by
        unfold waveDamp; positivity
      have hle : |y * t| * waveDamp (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) / 24 ≤
          |y| * waveDamp (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) / 24 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv_le hdb_nn) (by norm_num)
      linarith
  rw [hsum_eq, hpoly_eq]
  have hwt := abs_waveSumJet_sub_poly Finset.univ aFn wFn (m : ℝ) (y * t) hvt hratio
  refine hwt.trans ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_four]
  simp only [Finset.sum_add_distrib]
  let xM1 : Fin 22 → ℝ := fun k => ∑ c : Fin 8, (if swap then realA2 else realA1) k.castSucc c * e.coord c
  let xM2 : Fin 22 → ℝ := fun k => ∑ c : Fin 8, (if swap then realA1 else realA2) k.castSucc c * e.coord c
  let xV1 : Fin 1 → ℝ := fun _ => ∑ c : Fin 8, (if swap then realA2 else realA1) ⟨22, by decide⟩ c * e.coord c
  let xV2 : Fin 1 → ℝ := fun _ => ∑ c : Fin 8, (if swap then realA1 else realA2) ⟨22, by decide⟩ c * e.coord c
  have hM1_le : ∑ k : Fin 22, |xM1 k| ≤ 3 := by
    cases swap
    · simpa [xM1] using realA1_top22_norm_le e
    · simpa [xM1] using realA2_top22_norm_le e
  have hM2_le : ∑ k : Fin 22, |xM2 k| ≤ 3 := by
    cases swap
    · simpa [xM2] using realA2_top22_norm_le e
    · simpa [xM2] using realA1_top22_norm_le e
  have hV1_le : ∑ k : Fin 1, |xV1 k| ≤ 3 / 500 := by
    cases swap
    · simpa [xV1] using (realA1_row22_abs e).le
    · simpa [xV1] using (realA2_row22_abs e).le
  have hV2_le : ∑ k : Fin 1, |xV2 k| ≤ 3 / 500 := by
    cases swap
    · simpa [xV2] using (realA2_row22_abs e).le
    · simpa [xV2] using (realA1_row22_abs e).le
  have hS0 (j : Fin 16) : ‖aFn (j, 0)‖ ≤ ∑ k : Fin 22, |xM1 k| * ‖realLCol k j‖ := by
    cases swap
    · simpa [aFn, xM1] using compS1M_norm_le e j
    · simpa [aFn, xM1] using compS2M_norm_le e j
  have hS1 (j : Fin 16) : ‖aFn (j, 1)‖ ≤ (∑ k : Fin 22, |xM2 k| * ‖realLCol k j‖) * Real.sqrt (waveX (minorantHH : ℝ) (minorantAtom (j : ℤ))) := by
    have hlam : ‖realWaveLam (minorantHH : ℝ) j‖ = Real.sqrt (waveX (minorantHH : ℝ) (minorantAtom (j : ℤ))) :=
      norm_realWaveLam hH_pos j
    cases swap
    · simp only [aFn, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true, norm_mul, hlam, xM2]
      exact mul_le_mul_of_nonneg_right (compS2M_norm_le e j) (Real.sqrt_nonneg _)
    · simp only [aFn, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, norm_mul, hlam, xM2]
      exact mul_le_mul_of_nonneg_right (compS1M_norm_le e j) (Real.sqrt_nonneg _)
  have hS2 (j : Fin 16) : ‖aFn (j, 2)‖ ≤ ∑ k : Fin 1, |xV1 k| * ‖realVCol j‖ := by
    cases swap
    · simpa [aFn, Fin.val_two, xV1] using compS1V_norm_le e j
    · simpa [aFn, Fin.val_two, xV1] using compS2V_norm_le e j
  have hS3 (j : Fin 16) : ‖aFn (j, 3)‖ ≤ (∑ k : Fin 1, |xV2 k| * ‖realVCol j‖) * Real.sqrt (waveX (minorantH : ℝ) (minorantAtom (j : ℤ))) := by
    have hlam : ‖realWaveLam (minorantH : ℝ) j‖ = Real.sqrt (waveX (minorantH : ℝ) (minorantAtom (j : ℤ))) :=
      norm_realWaveLam hh_pos j
    have h3 : (3 : Fin 4).val = 3 := rfl
    cases swap
    · simp only [aFn, h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Bool.false_eq_true, norm_mul, hlam, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, xV2]
      exact mul_le_mul_of_nonneg_right (compS2V_norm_le e j) (Real.sqrt_nonneg _)
    · simp only [aFn, h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, norm_mul, hlam, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, xV2]
      exact mul_le_mul_of_nonneg_right (compS1V_norm_le e j) (Real.sqrt_nonneg _)
  have hmAbsLen : mAbsCols.length = 22 := by
    unfold mAbsCols; simpa [mColsC] using mColsC_length
  have hH_em := eMy_upper hLarge Y.abs (minorantHH : ℝ) |y| hLarge_holds hyAbs m hEnvH
    mAbsCols hmAbsLen (fun k j => ‖realLCol k j‖) mAbsCols_holds xM1 xM2 3 (by norm_num) hM1_le hM2_le
    (fun _ _ => norm_nonneg _)
    (fun j => by
      have hd := (hden_ok hLarge (minorantHH : ℝ) hLarge_holds (Or.inl rfl) hEnvH j).1
      have hfac : (0 : ℝ) < Nat.factorial 23 := by exact_mod_cast Nat.factorial_pos 23
      exact div_nonneg (by positivity) (mul_pos hfac hd).le)
    (fun j => by
      have hd := (hden_ok hLarge (minorantHH : ℝ) hLarge_holds (Or.inl rfl) hEnvH j).2
      have hfac : (0 : ℝ) < Nat.factorial 23 := by exact_mod_cast Nat.factorial_pos 23
      have hdb : 0 ≤ waveDamp (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) := by unfold waveDamp; positivity
      exact div_nonneg (by positivity) (mul_pos hfac hd).le)
  have hHh_em := eMy_upper hSmall Y.abs (minorantH : ℝ) |y| hSmall_holds hyAbs m hEnvHh
    [vAbsCol] rfl (fun _ j => ‖realVCol j‖) (fun k j => by fin_cases k; exact vAbsCol_holds j)
    xV1 xV2 (3 / 500) (by norm_num) hV1_le hV2_le
    (fun _ _ => norm_nonneg _)
    (fun j => by
      have hd := (hden_ok hSmall (minorantH : ℝ) hSmall_holds (Or.inr rfl) hEnvHh j).1
      have hfac : (0 : ℝ) < Nat.factorial 23 := by exact_mod_cast Nat.factorial_pos 23
      exact div_nonneg (by positivity) (mul_pos hfac hd).le)
    (fun j => by
      have hd := (hden_ok hSmall (minorantH : ℝ) hSmall_holds (Or.inr rfl) hEnvHh j).2
      have hfac : (0 : ℝ) < Nat.factorial 23 := by exact_mod_cast Nat.factorial_pos 23
      have hdb : 0 ≤ waveDamp (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) := by unfold waveDamp; positivity
      exact div_nonneg (by positivity) (mul_pos hfac hd).le)
  have h0_le : ∑ j : Fin 16, ‖aFn (j, 0)‖ * Real.exp ((wFn (j, 0)).re * (m : ℝ)) * ‖wFn (j, 0)‖ ^ 2 *
        (|y * t| * ‖wFn (j, 0)‖) ^ 21 / ((Nat.factorial 23 : ℝ) * (1 - |y * t| * ‖wFn (j, 0)‖ / 24)) ≤
      ∑ j : Fin 16, (∑ k : Fin 22, |xM1 k| * ‖realLCol k j‖) *
        ((Real.pi * Real.sqrt (((minorantHH : ℝ) - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) ^ 2 *
          (|y| * (Real.pi * Real.sqrt (((minorantHH : ℝ) - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2))) ^ 21 *
          Real.exp (-(Real.pi * ((minorantHH : ℝ) - (minorantH : ℝ)) * (m : ℝ))) /
          ((Nat.factorial 23 : ℝ) * (1 - |y| * (Real.pi * Real.sqrt (((minorantHH : ℝ) - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) / 24))) := by
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [wFn, Fin.val_zero, ↓reduceIte, norm_realWaveWa, re_realWaveWa, neg_mul]
    exact wave_term_mono (norm_nonneg _) (hS0 j) (by positivity) (Real.exp_pos _).le
      (abs_nonneg _) hv_le (hden_ok hLarge (minorantHH : ℝ) hLarge_holds (Or.inl rfl) hEnvH j).1
  have h1_le : ∑ j : Fin 16, ‖aFn (j, 1)‖ * Real.exp ((wFn (j, 1)).re * (m : ℝ)) * ‖wFn (j, 1)‖ ^ 2 *
        (|y * t| * ‖wFn (j, 1)‖) ^ 21 / ((Nat.factorial 23 : ℝ) * (1 - |y * t| * ‖wFn (j, 1)‖ / 24)) ≤
      ∑ j : Fin 16, (∑ k : Fin 22, |xM2 k| * ‖realLCol k j‖) *
        ((waveDamp (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ))) ^ 2 *
          Real.sqrt (waveX (minorantHH : ℝ) (minorantAtom (j : ℤ))) *
          (|y| * waveDamp (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ))) ^ 21 *
          Real.exp (-(waveE (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) * (m : ℝ))) /
          ((Nat.factorial 23 : ℝ) * (1 - |y| * waveDamp (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) / 24))) := by
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [wFn, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, norm_realWaveWb hH_pos.ne', re_realWaveWb, neg_mul]
    have hdb_nn : 0 ≤ waveDamp (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) := by unfold waveDamp; positivity
    have h := wave_term_mono (norm_nonneg _) (hS1 j) hdb_nn
      (Real.exp_pos (-(waveE (minorantHH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) * (m : ℝ)))).le
      (abs_nonneg _) hv_le (hden_ok hLarge (minorantHH : ℝ) hLarge_holds (Or.inl rfl) hEnvH j).2
    refine h.trans_eq ?_; ring
  have h2_le : ∑ j : Fin 16, ‖aFn (j, 2)‖ * Real.exp ((wFn (j, 2)).re * (m : ℝ)) * ‖wFn (j, 2)‖ ^ 2 *
        (|y * t| * ‖wFn (j, 2)‖) ^ 21 / ((Nat.factorial 23 : ℝ) * (1 - |y * t| * ‖wFn (j, 2)‖ / 24)) ≤
      ∑ j : Fin 16, (∑ k : Fin 1, |xV1 k| * ‖realVCol j‖) *
        ((Real.pi * Real.sqrt (((minorantH : ℝ) - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) ^ 2 *
          (|y| * (Real.pi * Real.sqrt (((minorantH : ℝ) - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2))) ^ 21 *
          Real.exp (-(Real.pi * ((minorantH : ℝ) - (minorantH : ℝ)) * (m : ℝ))) /
          ((Nat.factorial 23 : ℝ) * (1 - |y| * (Real.pi * Real.sqrt (((minorantH : ℝ) - (minorantH : ℝ)) ^ 2 + (minorantAtom (j : ℤ)) ^ 2)) / 24))) := by
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [wFn, Fin.val_two, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      norm_realWaveWa, re_realWaveWa, neg_mul]
    exact wave_term_mono (norm_nonneg _) (hS2 j) (by positivity) (Real.exp_pos _).le
      (abs_nonneg _) hv_le (hden_ok hSmall (minorantH : ℝ) hSmall_holds (Or.inr rfl) hEnvHh j).1
  have h3_le : ∑ j : Fin 16, ‖aFn (j, 3)‖ * Real.exp ((wFn (j, 3)).re * (m : ℝ)) * ‖wFn (j, 3)‖ ^ 2 *
        (|y * t| * ‖wFn (j, 3)‖) ^ 21 / ((Nat.factorial 23 : ℝ) * (1 - |y * t| * ‖wFn (j, 3)‖ / 24)) ≤
      ∑ j : Fin 16, (∑ k : Fin 1, |xV2 k| * ‖realVCol j‖) *
        ((waveDamp (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ))) ^ 2 *
          Real.sqrt (waveX (minorantH : ℝ) (minorantAtom (j : ℤ))) *
          (|y| * waveDamp (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ))) ^ 21 *
          Real.exp (-(waveE (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) * (m : ℝ))) /
          ((Nat.factorial 23 : ℝ) * (1 - |y| * waveDamp (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) / 24))) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 : (3 : Fin 4).val = 3 := rfl
    simp only [wFn, h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, norm_realWaveWb hh_pos.ne', re_realWaveWb, neg_mul]
    have hdb_nn : 0 ≤ waveDamp (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) := by unfold waveDamp; positivity
    have h := wave_term_mono (norm_nonneg _) (hS3 j) hdb_nn
      (Real.exp_pos (-(waveE (minorantH : ℝ) (minorantH : ℝ) (minorantAtom (j : ℤ)) * (m : ℝ)))).le
      (abs_nonneg _) hv_le (hden_ok hSmall (minorantH : ℝ) hSmall_holds (Or.inr rfl) hEnvHh j).2
    refine h.trans_eq ?_; ring
  have htot := add_le_add ((add_le_add h0_le h1_le).trans hH_em) ((add_le_add h2_le h3_le).trans hHh_em)
  exact (by linarith [htot, trem_upper_ge m Y])

theorem trem_bound_one (e : SignCertificate.Parameters) {m : ℕ} {Y : Enclosure}
    (hrow : (m, Y) ∈ cells) {y : ℝ} (hy : Y.holds y) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hvt : y * t ≠ 0) :
    |jetQuot (compWaveSum1 e) m (m + y * t) - compWaveJetPoly1 e m (y * t)| ≤
      SignCertificate.upper (trem m Y) := by
  simpa using trem_bound_core e hrow hy ht hvt false

theorem trem_bound_two (e : SignCertificate.Parameters) {m : ℕ} {Y : Enclosure}
    (hrow : (m, Y) ∈ cells) {y : ℝ} (hy : Y.holds y) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hvt : y * t ≠ 0) :
    |jetQuot (compWaveSum2 e) m (m + y * t) - compWaveJetPoly2 e m (y * t)| ≤
      SignCertificate.upper (trem m Y) := by
  simpa using trem_bound_core e hrow hy ht hvt true

end Hyperu.Minorant
