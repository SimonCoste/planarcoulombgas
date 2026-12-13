module

public import Hyperu.Minorant.TrueFourierB
public import Hyperu.Minorant.PsiBracket
public import Hyperu.Minorant.CertW
public import Hyperu.Minorant.CertJet
public import Hyperu.Minorant.DensityBracket
public import Hyperu.Minorant.CertQDSoundness

@[expose] public section

/-!
# Relating `uniformBGain` to the spectral Ψ bracket.

The node-level cosine/cotangent gains are variation-weighted sums of endpoint
weights. Identifying those sums with the certified `psiFW` enclosure discharges
Ψ-admissibility of `trueFourierOppositeB`.

Paper convention: `W_0 = (0, 0)`, so the spectral bracket runs over
`j ∈ {1, …, 15}` only. The continuous-density gain `densityBGain` matches that
bracket exactly.
-/

open scoped intervalIntegral

namespace Hyperu.Minorant

/-- Cosine node gain equals the variation-weighted sum of endpoint weights. -/
theorem uniformBGain_eq_bracket_form :
    uniformBGain =
      ∑ j ∈ Finset.range 16,
        variationC (j : ℤ) * ∑ n : minorantNodes, nodeEndpointWeight n j := by
  unfold uniformBGain cscJetNodeBound
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]

/-- Cotangent node gain equals the variation-weighted sum of endpoint weights. -/
theorem uniformBGainCot_eq_bracket_form :
    uniformBGainCot =
      ∑ j ∈ Finset.range 16,
        variationD (j : ℤ) * ∑ n : minorantNodes, nodeEndpointWeight n j := by
  unfold uniformBGainCot cotJetNodeBound
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]

/-- Nonnegative summed endpoint weight used by the spectral bracket. -/
theorem nodeEndpointWeight_sum_nonneg (j : ℕ) :
    0 ≤ ∑ n : minorantNodes, nodeEndpointWeight n j := by
  refine Finset.sum_nonneg fun n _ => ?_
  unfold nodeEndpointWeight
  positivity

/-- Slot-summed endpoint weight as a function on `ℤ`. -/
noncomputable def summedEndpointWeight (j : ℤ) : ℝ :=
  if 0 ≤ j ∧ j ≤ 15 then
    ∑ n : minorantNodes, nodeEndpointWeight n j.toNat
  else 0

theorem summedEndpointWeight_nonneg (j : ℤ) : 0 ≤ summedEndpointWeight j := by
  unfold summedEndpointWeight
  split_ifs <;> first | exact nodeEndpointWeight_sum_nonneg _ | exact le_rfl

theorem summedEndpointWeight_of_mem {j : ℤ} (hj : j ∈ Finset.Icc (1 : ℤ) 15) :
    summedEndpointWeight j =
      ∑ n : minorantNodes, nodeEndpointWeight n j.toNat := by
  have ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  unfold summedEndpointWeight
  rw [if_pos ⟨le_trans (by norm_num : (0 : ℤ) ≤ 1) hj1, hj2⟩]

/-- The `j = 0` summand of the cosine gain. -/
noncomputable def uniformBGainZero : ℝ :=
  variationC 0 * ∑ n : minorantNodes, nodeEndpointWeight n 0

/-- The `Icc 1 15` part of the cosine gain. -/
noncomputable def uniformBGainIcc : ℝ :=
  ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationC j *
    ∑ n : minorantNodes, nodeEndpointWeight n j.toNat

/-- The `j = 0` summand of the cotangent gain. -/
noncomputable def uniformBGainCotZero : ℝ :=
  variationD 0 * ∑ n : minorantNodes, nodeEndpointWeight n 0

/-- The `Icc 1 15` part of the cotangent gain. -/
noncomputable def uniformBGainCotIcc : ℝ :=
  ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationD j *
    ∑ n : minorantNodes, nodeEndpointWeight n j.toNat

private lemma range16_sum_split (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range 16, f j =
      f 0 + ∑ j ∈ Finset.Icc (1 : ℕ) 15, f j := by
  have h : Finset.range 16 = insert 0 (Finset.Icc 1 15) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 15 := by simp
  rw [h, Finset.sum_insert h0]

private lemma Icc_nat_to_int_sum (f : ℤ → ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℕ) 15, f (j : ℤ) =
      ∑ j ∈ Finset.Icc (1 : ℤ) 15, f j := by
  refine Finset.sum_bij (fun k _ => (k : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    have ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · intro _ _ _ _ h; exact_mod_cast h
  · intro j hj
    refine ⟨j.toNat, ?_, ?_⟩
    · have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (by
        have : (0 : ℤ) < j := lt_of_lt_of_le (by norm_num) h1
        exact Int.pos_iff_toNat_pos.mp this), Int.toNat_le.mpr h2⟩
    · have ⟨h1, _⟩ := Finset.mem_Icc.mp hj
      exact Int.toNat_of_nonneg (le_trans (by norm_num : (0 : ℤ) ≤ 1) h1)
  · intro k hk; rfl

/-- Split the cosine gain into the `j = 0` atom and the spectral slots. -/
theorem uniformBGain_eq_zero_add_Icc :
    uniformBGain = uniformBGainZero + uniformBGainIcc := by
  rw [uniformBGain_eq_bracket_form]
  unfold uniformBGainZero uniformBGainIcc
  rw [range16_sum_split]
  refine congrArg₂ (· + ·) (by simp) ?_
  exact (Icc_nat_to_int_sum (fun j =>
    variationC j * ∑ n : minorantNodes, nodeEndpointWeight n j.toNat)).symm

/-- Split the cotangent gain into the `j = 0` atom and the spectral slots. -/
theorem uniformBGainCot_eq_zero_add_Icc :
    uniformBGainCot = uniformBGainCotZero + uniformBGainCotIcc := by
  rw [uniformBGainCot_eq_bracket_form]
  unfold uniformBGainCotZero uniformBGainCotIcc
  rw [range16_sum_split]
  refine congrArg₂ (· + ·) (by simp) ?_
  exact (Icc_nat_to_int_sum (fun j =>
    variationD j * ∑ n : minorantNodes, nodeEndpointWeight n j.toNat)).symm

/-- Cosine `Icc` gain sits under the spectral bracket. -/
theorem uniformBGainIcc_le_bracket :
    uniformBGainIcc ≤ spectralBracket summedEndpointWeight := by
  unfold uniformBGainIcc
  have hform :
      ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationC j *
          ∑ n : minorantNodes, nodeEndpointWeight n j.toNat =
        ∑ j ∈ Finset.Icc (1 : ℤ) 15, summedEndpointWeight j * variationC j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [summedEndpointWeight_of_mem hj, mul_comm]
  rw [hform]
  exact le_max_of_le_left le_rfl

/-- Cotangent `Icc` gain sits under the spectral bracket. -/
theorem uniformBGainCotIcc_le_bracket :
    uniformBGainCotIcc ≤ spectralBracket summedEndpointWeight := by
  unfold uniformBGainCotIcc
  have hform :
      ∑ j ∈ Finset.Icc (1 : ℤ) 15, variationD j *
          ∑ n : minorantNodes, nodeEndpointWeight n j.toNat =
        ∑ j ∈ Finset.Icc (1 : ℤ) 15, summedEndpointWeight j * variationD j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [summedEndpointWeight_of_mem hj, mul_comm]
  rw [hform]
  exact le_max_of_le_right le_rfl

/-- Atom-level jet envelope weight at finite nodes, matching `jetRow` / `psiFW`
with the mixed pair `(h, H)` and the Fourier `Q_n`, `D_n` enclosed by `qAt`/`dAt`. -/
noncomputable def atomEndpointWeight (n : minorantNodes) (j : ℤ) : ℝ :=
  jetEnvelope (minorantH : ℝ) (minorantHH : ℝ) (n.val : ℝ) (minorantAtom j)
    (↑(fourierQN n.val) : ℂ) (↑(fourierDN n.val) : ℂ)

theorem atomEndpointWeight_nonneg (n : minorantNodes) (j : ℤ) :
    0 ≤ atomEndpointWeight n j := by
  unfold atomEndpointWeight jetEnvelope
  have hB : 2 * (minorantH : ℝ) * (minorantHH : ℝ) ≤ (minorantB : ℝ) := by
    unfold minorantH minorantHH minorantB; norm_num
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (add_nonneg (add_nonneg (by norm_num) (norm_nonneg _))
        (waveDamp_nonneg hB _)))
      (Real.sqrt_nonneg _))
    (Real.exp_pos _).le

noncomputable def summedAtomWeight (j : ℤ) : ℝ :=
  ∑ n : minorantNodes, atomEndpointWeight n j

theorem summedAtomWeight_nonneg (j : ℤ) : 0 ≤ summedAtomWeight j :=
  Finset.sum_nonneg fun n _ => atomEndpointWeight_nonneg n j

/-- Paper `Ψ_{f,h,H}(W)`: continuous-density gain equals the atom spectral bracket. -/
noncomputable def densityBGain : ℝ :=
  spectralBracket summedAtomWeight

theorem densityBGain_nonneg : 0 ≤ densityBGain := by
  unfold densityBGain spectralBracket
  exact le_trans (Finset.sum_nonneg fun j _ =>
    mul_nonneg (summedAtomWeight_nonneg _) (variationC_nonneg _)) (le_max_left _ _)

theorem atomEndpointWeight_sum_nonneg (j : ℤ) :
    0 ≤ ∑ n : minorantNodes, atomEndpointWeight n j :=
  summedAtomWeight_nonneg j

/-- Slot variation `W_{j,c}` is enclosed by the certified `wSlotC`. -/
theorem wSlotC_holds {j : ℕ} (hj : 1 ≤ j) (hj15 : j ≤ 15) :
    (wSlotC j).holds (variationC (j : ℤ)) := by
  unfold wSlotC
  have hj0 : j ≠ 0 := ne_of_gt (Nat.succ_le_iff.mp hj)
  simp only [hj0, ↓reduceIte]
  have hmul := Enclosure.mul_holds factorC_holds (innerC_holds (j := j) hj15)
  convert hmul using 1
  unfold variationC
  exact congrArg (fun t => 2 * (Real.pi / 18) ^ 2 * t) (inner_cast j hj15)

/-- Slot variation `W_{j,d}` is enclosed by the certified `wSlotD`. -/
theorem wSlotD_holds {j : ℕ} (hj : 1 ≤ j) (hj15 : j ≤ 15) :
    (wSlotD j).holds (variationD (j : ℤ)) := by
  unfold wSlotD
  have hj0 : j ≠ 0 := ne_of_gt (Nat.succ_le_iff.mp hj)
  simp only [hj0, ↓reduceIte]
  have hmul := Enclosure.mul_holds factorD_holds (innerD_holds (j := j) hj15)
  convert hmul using 1
  unfold variationD
  exact congrArg (fun t => (2 * Real.pi / 18) * t) (innerD_cast j hj15)

/-- Continuous-density cosine column mass against atom `(h,H)` weights. -/
theorem density_columnC_le_gain (src : ℝ) :
    ∑ n : minorantNodes,
        ∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j src t‖) *
            atomEndpointWeight n j ≤
      densityBGain := by
  have hswap :
      ∑ n : minorantNodes,
          ∑ j ∈ Finset.Icc (1 : ℤ) 15,
            (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j src t‖) *
              atomEndpointWeight n j =
        ∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j src t‖) *
            ∑ n : minorantNodes, atomEndpointWeight n j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  have hcomm :
      ∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j src t‖) *
            ∑ n : minorantNodes, atomEndpointWeight n j =
        ∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∑ n : minorantNodes, atomEndpointWeight n j) *
            (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityC j src t‖) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcomm]
  simpa [densityBGain, summedAtomWeight] using
    weighted_tailDensityC_le_bracket summedAtomWeight_nonneg src

/-- Continuous-density cotangent column mass against atom `(h,H)` weights. -/
theorem density_columnD_le_gain (src : ℝ) :
    ∑ n : minorantNodes,
        ∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j src t‖) *
            atomEndpointWeight n j ≤
      densityBGain := by
  have hswap :
      ∑ n : minorantNodes,
          ∑ j ∈ Finset.Icc (1 : ℤ) 15,
            (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j src t‖) *
              atomEndpointWeight n j =
        ∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j src t‖) *
            ∑ n : minorantNodes, atomEndpointWeight n j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  have hcomm :
      ∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j src t‖) *
            ∑ n : minorantNodes, atomEndpointWeight n j =
        ∑ j ∈ Finset.Icc (1 : ℤ) 15,
          (∑ n : minorantNodes, atomEndpointWeight n j) *
            (∫ t in minorantAtom (j - 1)..minorantAtom j, ‖tailDensityD j src t‖) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcomm]
  simpa [densityBGain, summedAtomWeight] using
    weighted_tailDensityD_le_bracket summedAtomWeight_nonneg src

/-- Node endpoint weight matches the spectral `endpointSlotWeight` at `(h, h)`. -/
theorem nodeEndpointWeight_eq_slot (n : minorantNodes) (j : ℕ) :
    nodeEndpointWeight n j =
      endpointSlotWeight (minorantH : ℝ) (minorantH : ℝ) (n.val : ℝ)
        (nodeQD n.val).1 (nodeQD n.val).2 (j : ℤ) := by
  have hk : (minorantH : ℝ) ≠ 0 := by unfold minorantH; norm_num
  rw [endpointSlotWeight_eq_phase hk]
  unfold nodeEndpointWeight
  ring

/-- Spectral brackets depend only on weights on `Icc 1 15`. -/
theorem spectralBracket_congr {g h : ℤ → ℝ}
    (hg : ∀ j ∈ Finset.Icc (1 : ℤ) 15, g j = h j) :
    spectralBracket g = spectralBracket h := by
  unfold spectralBracket
  congr 1
  · exact Finset.sum_congr rfl fun j hj => by rw [hg j hj]
  · exact Finset.sum_congr rfl fun j hj => by rw [hg j hj]

/-- Subtype sum over a finset equals the membership sum. -/
theorem sum_minorantNodes_val (f : ℕ → ℝ) :
    (∑ n : minorantNodes, f n.val) = ∑ n ∈ minorantNodes, f n := by
  simpa [Finset.univ_eq_attach] using
    (Finset.sum_attach minorantNodes f)

/-- On the spectral support, summed weights match the `PsiFinite` weight. -/
theorem summedEndpointWeight_eq_Psi_weight {j : ℤ}
    (hj : j ∈ Finset.Icc (1 : ℤ) 15) :
    summedEndpointWeight j =
      ∑ n ∈ minorantNodes,
        endpointSlotWeight (minorantH : ℝ) (minorantH : ℝ) (n : ℝ)
          (nodeQD n).1 (nodeQD n).2 j := by
  rw [summedEndpointWeight_of_mem hj]
  have ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
  have hjnn : 0 ≤ j := le_trans (by norm_num : (0 : ℤ) ≤ 1) hj1
  have hpoint : ∀ n : minorantNodes,
      nodeEndpointWeight n j.toNat =
        endpointSlotWeight (minorantH : ℝ) (minorantH : ℝ) (n.val : ℝ)
          (nodeQD n.val).1 (nodeQD n.val).2 j := by
    intro n
    rw [nodeEndpointWeight_eq_slot n j.toNat, Int.toNat_of_nonneg hjnn]
  refine Eq.trans (Finset.sum_congr rfl fun n _ => hpoint n) ?_
  exact sum_minorantNodes_val fun n =>
    endpointSlotWeight (minorantH : ℝ) (minorantH : ℝ) (n : ℝ)
      (nodeQD n).1 (nodeQD n).2 j

/-- Atom-level spectral gain: coincides with `densityBGain` / paper `Ψ_{f,h,H}(W)`. -/
noncomputable def atomBGain : ℝ := densityBGain

theorem atomBGain_eq_densityBGain : atomBGain = densityBGain := rfl

theorem atomBGain_nonneg : 0 ≤ atomBGain := by
  simpa [atomBGain] using densityBGain_nonneg

/-- Obligation: atom-level Ψ sits under the certified enclosure. -/
def AtomPsi_le_psiFW : Prop :=
  atomBGain ≤ (psiFW.hi : ℝ) / scale

theorem atomBGain_le_psiFW (h : AtomPsi_le_psiFW) :
    atomBGain ≤ (psiFW.hi : ℝ) / scale :=
  h

/-- Remaining analytic obligation: paper `Ψ_{f,h,H}(W)` under `psiFW`. -/
def PsiFinite_le_psiFW : Prop := AtomPsi_le_psiFW

theorem densityBGain_le_psiFW (h : PsiFinite_le_psiFW) :
    densityBGain ≤ (psiFW.hi : ℝ) / scale := by
  simpa [PsiFinite_le_psiFW, AtomPsi_le_psiFW, atomBGain] using h

theorem PsiFinite_le_psiFW_of_atom (hatom : AtomPsi_le_psiFW) :
    PsiFinite_le_psiFW :=
  hatom

/-- On the spectral support, subtype and membership sums of atom weights agree. -/
theorem summedAtomWeight_eq_mem_sum {j : ℤ}
    (_hj : j ∈ Finset.Icc (1 : ℤ) 15) :
    summedAtomWeight j =
      ∑ n ∈ minorantNodes,
        jetEnvelope (minorantH : ℝ) (minorantHH : ℝ) (n : ℝ) (minorantAtom j)
          (↑(fourierQN n) : ℂ) (↑(fourierDN n) : ℂ) := by
  unfold summedAtomWeight atomEndpointWeight
  exact sum_minorantNodes_val fun n =>
    jetEnvelope (minorantH : ℝ) (minorantHH : ℝ) (n : ℝ) (minorantAtom j)
      (↑(fourierQN n) : ℂ) (↑(fourierDN n) : ℂ)

end Hyperu.Minorant
