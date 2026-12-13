module

public import Hyperu.Minorant.OwnSideOperator
public import Hyperu.Minorant.OppositeSideOperator
public import Hyperu.Minorant.WaveProfile
public import Hyperu.Minorant.PsiBracket
public import Hyperu.Minorant.FourierCoupling
public import Hyperu.Minorant.CertDN
public import Hyperu.Minorant.CertQNodes
public import Hyperu.Minorant.IdentificationPack
public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section

/-!
# Fourier opposite-side operators and the C.1 identification interface.

The column jet corrections of `WaveProfile` supply the analytic matrix elements
of the opposite-side maps `B` and `D`. Until those series are closed as
continuous linear maps, the admissible Schur pack uses the Ψ-majorant operators
of `OppositeSideOperator` (already under `psiFW` / `psiTW`). The own-side map
`C` is the analytic `ownSideOperator`.

Theorem C.1 reduces to `FourierJetIdentification` plus `ProfileResidualStability`.
-/

open Complex
open scoped lp ENNReal

namespace Hyperu.Minorant

/-- Complex nodal constants `(Q_n, D_n)`. -/
noncomputable def nodeQD (n : ℕ) : ℂ × ℂ :=
  (↑(minorantQN n), ↑(minorantDN n))

/-- Real part of one cosine-column jet correction at a finite node. -/
noncomputable def columnCscJetRe (src : ℕ) (dst : minorantNodes × Bool) : ℝ :=
  let Q := (nodeQD dst.1.val).1
  let D := (nodeQD dst.1.val).2
  let corr :=
    jetCorrection Q D
      (∑ j ∈ Finset.range 16,
        columnCsc (j : ℤ) src *
          (waveLambda (minorantH : ℝ) (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)) * (dst.1.val : ℝ))))
      (∑ j ∈ Finset.range 16,
        columnCsc (j : ℤ) src *
          (waveLambda (minorantH : ℝ) (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)) * (dst.1.val : ℝ)) *
            (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)))))
  if dst.2 then corr.2.re else corr.1.re

/-- Real part of one cotangent-column jet correction at a finite node. -/
noncomputable def columnCotJetRe (src : ℕ) (dst : minorantNodes × Bool) : ℝ :=
  let Q := (nodeQD dst.1.val).1
  let D := (nodeQD dst.1.val).2
  let corr :=
    jetCorrection Q D
      (∑ j ∈ Finset.range 16,
        columnCot (j : ℤ) src *
          (waveLambda (minorantH : ℝ) (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)) * (dst.1.val : ℝ))))
      (∑ j ∈ Finset.range 16,
        columnCot (j : ℤ) src *
          (waveLambda (minorantH : ℝ) (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)) * (dst.1.val : ℝ)) *
            (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)))))
  if dst.2 then corr.2.re else corr.1.re

/-- Opposite-side finite block entry: cosine or cotangent by the source slope bit. -/
noncomputable def fourierBEntry (src : minorantTail × Bool) (dst : minorantNodes × Bool) : ℝ :=
  if src.2 then columnCotJetRe src.1.val dst else columnCscJetRe src.1.val dst

/-- ℓ¹ mass of one Fourier B-column over the finite block. -/
noncomputable def fourierBColumnMass (src : minorantTail × Bool) : ℝ :=
  ∑ dst : minorantNodes × Bool, |fourierBEntry src dst|

/-- Pointwise column-jet bound by the endpoint envelope (cosine source). -/
theorem columnCscJetRe_abs_le (src : ℕ) (dst : minorantNodes × Bool)
    (hQ : (nodeQD dst.1.val).1 ≠ 0) :
    |columnCscJetRe src dst| ≤
      ∑ j ∈ Finset.range 16,
        ‖columnCsc (j : ℤ) src‖ * ‖(nodeQD dst.1.val).1‖⁻¹ *
          (1 + ‖(nodeQD dst.1.val).2‖ +
            ‖I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ))‖) *
          (Real.sqrt (waveX (minorantH : ℝ) (5 / 6)) *
            Real.exp (-waveE (minorantH : ℝ) (minorantH : ℝ) (5 / 6) * (dst.1.val : ℝ))) := by
  have hk : (0 : ℝ) < minorantH := by unfold minorantH; norm_num
  have hs : (1 : ℝ) ≤ dst.1.val := by
    have : dst.1.val ∈ minorantNodes := dst.1.property
    have hmin : ∀ k ∈ minorantNodes, 1 ≤ k := by decide
    exact_mod_cast hmin _ this
  have hpair := column_wave_jet_le_endpoint (n := src) (k := minorantH) (s := dst.1.val)
    hk hs (Or.inl rfl) (nodeQD dst.1.val).1 (nodeQD dst.1.val).2 hQ
  -- |re| ≤ ‖corr.i‖ ≤ ‖corr.1‖ + ‖corr.2‖ ≤ RHS
  unfold columnCscJetRe
  set corr :=
    jetCorrection (nodeQD dst.1.val).1 (nodeQD dst.1.val).2
      (∑ j ∈ Finset.range 16,
        columnCsc (j : ℤ) src *
          (waveLambda (minorantH : ℝ) (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)) * (dst.1.val : ℝ))))
      (∑ j ∈ Finset.range 16,
        columnCsc (j : ℤ) src *
          (waveLambda (minorantH : ℝ) (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)) * (dst.1.val : ℝ)) *
            (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)))))
  have hsum : ‖corr.1‖ + ‖corr.2‖ ≤ _ := hpair
  split_ifs with hbit
  · exact ((abs_re_le_norm corr.2).trans (le_add_of_nonneg_left (norm_nonneg _))).trans hsum
  · exact ((abs_re_le_norm corr.1).trans (le_add_of_nonneg_right (norm_nonneg _))).trans hsum

/-- Endpoint weight factor at a finite node (independent of the slope bit). -/
noncomputable def nodeEndpointWeight (n : minorantNodes) (j : ℕ) : ℝ :=
  ‖(nodeQD n.val).1‖⁻¹ *
    (1 + ‖(nodeQD n.val).2‖ +
      ‖I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
        (minorantAtom (j : ℤ))‖) *
    (Real.sqrt (waveX (minorantH : ℝ) (5 / 6)) *
      Real.exp (-waveE (minorantH : ℝ) (minorantH : ℝ) (5 / 6) * (n.val : ℝ)))

/-- Uniform envelope for one cosine jet entry (variation × endpoint weight). -/
noncomputable def cscJetEntryBound (dst : minorantNodes × Bool) : ℝ :=
  ∑ j ∈ Finset.range 16, variationC (j : ℤ) * nodeEndpointWeight dst.1 j

/-- Node-level cosine jet mass bound: value and slope together. -/
noncomputable def cscJetNodeBound (n : minorantNodes) : ℝ :=
  ∑ j ∈ Finset.range 16, variationC (j : ℤ) * nodeEndpointWeight n j

theorem cscJetEntryBound_eq_node (dst : minorantNodes × Bool) :
    cscJetEntryBound dst = cscJetNodeBound dst.1 := rfl

theorem columnCscJetRe_abs_le_variation (src : ℕ) (dst : minorantNodes × Bool)
    (hQ : (nodeQD dst.1.val).1 ≠ 0) :
    |columnCscJetRe src dst| ≤ cscJetEntryBound dst := by
  refine (columnCscJetRe_abs_le src dst hQ).trans ?_
  unfold cscJetEntryBound
  refine Finset.sum_le_sum fun j hj => ?_
  have hj16 : j < 16 := by simpa [Finset.mem_range] using hj
  have hvar : ‖columnCsc (j : ℤ) src‖ ≤ variationC (j : ℤ) :=
    columnCsc_norm_le_variation (by
      refine Finset.mem_Icc.mpr ⟨by exact_mod_cast (Nat.zero_le j),
        by exact_mod_cast (Nat.le_pred_of_lt hj16)⟩) _
  have hw : 0 ≤ nodeEndpointWeight dst.1 j := by
    unfold nodeEndpointWeight; positivity
  convert (mul_le_mul_of_nonneg_right hvar hw) using 1 <;>
    simp [nodeEndpointWeight, mul_assoc, mul_left_comm, mul_comm]

/-- Value and slope at one node are jointly bounded by the endpoint pair mass. -/
theorem columnCscJetRe_pair_abs_le (src : ℕ) (n : minorantNodes)
    (hQ : (nodeQD n.val).1 ≠ 0) :
    |columnCscJetRe src (n, false)| + |columnCscJetRe src (n, true)| ≤
      ∑ j ∈ Finset.range 16,
        ‖columnCsc (j : ℤ) src‖ * nodeEndpointWeight n j := by
  have hk : (0 : ℝ) < minorantH := by unfold minorantH; norm_num
  have hs : (1 : ℝ) ≤ n.val := by
    have hmin : ∀ k ∈ minorantNodes, 1 ≤ k := by decide
    exact_mod_cast hmin _ n.property
  have hpair := column_wave_jet_le_endpoint (n := src) (k := minorantH) (s := n.val)
    hk hs (Or.inl rfl) (nodeQD n.val).1 (nodeQD n.val).2 hQ
  unfold columnCscJetRe
  set corr :=
    jetCorrection (nodeQD n.val).1 (nodeQD n.val).2
      (∑ j ∈ Finset.range 16,
        columnCsc (j : ℤ) src *
          (waveLambda (minorantH : ℝ) (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)) * (n.val : ℝ))))
      (∑ j ∈ Finset.range 16,
        columnCsc (j : ℤ) src *
          (waveLambda (minorantH : ℝ) (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)) * (n.val : ℝ)) *
            (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)))))
  have hre : |corr.1.re| + |corr.2.re| ≤ ‖corr.1‖ + ‖corr.2‖ :=
    add_le_add (abs_re_le_norm _) (abs_re_le_norm _)
  refine (hre.trans hpair).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [nodeEndpointWeight, norm_mul, norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_assoc, mul_left_comm, mul_comm]

/-- Pointwise column-jet bound by the endpoint envelope (cotangent source). -/
theorem columnCotJetRe_abs_le (src : ℕ) (dst : minorantNodes × Bool)
    (hQ : (nodeQD dst.1.val).1 ≠ 0) :
    |columnCotJetRe src dst| ≤
      ∑ j ∈ Finset.range 16,
        ‖columnCot (j : ℤ) src‖ * ‖(nodeQD dst.1.val).1‖⁻¹ *
          (1 + ‖(nodeQD dst.1.val).2‖ +
            ‖I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ))‖) *
          (Real.sqrt (waveX (minorantH : ℝ) (5 / 6)) *
            Real.exp (-waveE (minorantH : ℝ) (minorantH : ℝ) (5 / 6) * (dst.1.val : ℝ))) := by
  have hk : (0 : ℝ) < minorantH := by unfold minorantH; norm_num
  have hs : (1 : ℝ) ≤ dst.1.val := by
    have : dst.1.val ∈ minorantNodes := dst.1.property
    have hmin : ∀ k ∈ minorantNodes, 1 ≤ k := by decide
    exact_mod_cast hmin _ this
  have hpair := column_cot_wave_jet_le_endpoint (n := src) (k := minorantH) (s := dst.1.val)
    hk hs (Or.inl rfl) (nodeQD dst.1.val).1 (nodeQD dst.1.val).2 hQ
  unfold columnCotJetRe
  set corr :=
    jetCorrection (nodeQD dst.1.val).1 (nodeQD dst.1.val).2
      (∑ j ∈ Finset.range 16,
        columnCot (j : ℤ) src *
          (waveLambda (minorantH : ℝ) (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)) * (dst.1.val : ℝ))))
      (∑ j ∈ Finset.range 16,
        columnCot (j : ℤ) src *
          (waveLambda (minorantH : ℝ) (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)) * (dst.1.val : ℝ)) *
            (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)))))
  have hsum : ‖corr.1‖ + ‖corr.2‖ ≤ _ := hpair
  split_ifs with hbit
  · exact ((abs_re_le_norm corr.2).trans (le_add_of_nonneg_left (norm_nonneg _))).trans hsum
  · exact ((abs_re_le_norm corr.1).trans (le_add_of_nonneg_right (norm_nonneg _))).trans hsum

/-- Uniform envelope for one cotangent jet entry (variation × endpoint weight). -/
noncomputable def cotJetEntryBound (dst : minorantNodes × Bool) : ℝ :=
  ∑ j ∈ Finset.range 16, variationD (j : ℤ) * nodeEndpointWeight dst.1 j

/-- Node-level cotangent jet mass bound: value and slope together. -/
noncomputable def cotJetNodeBound (n : minorantNodes) : ℝ :=
  ∑ j ∈ Finset.range 16, variationD (j : ℤ) * nodeEndpointWeight n j

theorem cotJetEntryBound_eq_node (dst : minorantNodes × Bool) :
    cotJetEntryBound dst = cotJetNodeBound dst.1 := rfl

theorem columnCotJetRe_abs_le_variation (src : ℕ) (dst : minorantNodes × Bool)
    (hQ : (nodeQD dst.1.val).1 ≠ 0) :
    |columnCotJetRe src dst| ≤ cotJetEntryBound dst := by
  refine (columnCotJetRe_abs_le src dst hQ).trans ?_
  unfold cotJetEntryBound
  refine Finset.sum_le_sum fun j hj => ?_
  have hj16 : j < 16 := by simpa [Finset.mem_range] using hj
  have hvar : ‖columnCot (j : ℤ) src‖ ≤ variationD (j : ℤ) :=
    columnCot_norm_le_variation (by
      refine Finset.mem_Icc.mpr ⟨by exact_mod_cast (Nat.zero_le j),
        by exact_mod_cast (Nat.le_pred_of_lt hj16)⟩) _
  have hw : 0 ≤ nodeEndpointWeight dst.1 j := by
    unfold nodeEndpointWeight; positivity
  convert (mul_le_mul_of_nonneg_right hvar hw) using 1 <;>
    simp [nodeEndpointWeight, mul_assoc, mul_left_comm, mul_comm]

theorem columnCotJetRe_pair_abs_le (src : ℕ) (n : minorantNodes)
    (hQ : (nodeQD n.val).1 ≠ 0) :
    |columnCotJetRe src (n, false)| + |columnCotJetRe src (n, true)| ≤
      ∑ j ∈ Finset.range 16,
        ‖columnCot (j : ℤ) src‖ * nodeEndpointWeight n j := by
  have hk : (0 : ℝ) < minorantH := by unfold minorantH; norm_num
  have hs : (1 : ℝ) ≤ n.val := by
    have hmin : ∀ k ∈ minorantNodes, 1 ≤ k := by decide
    exact_mod_cast hmin _ n.property
  have hpair := column_cot_wave_jet_le_endpoint (n := src) (k := minorantH) (s := n.val)
    hk hs (Or.inl rfl) (nodeQD n.val).1 (nodeQD n.val).2 hQ
  unfold columnCotJetRe
  set corr :=
    jetCorrection (nodeQD n.val).1 (nodeQD n.val).2
      (∑ j ∈ Finset.range 16,
        columnCot (j : ℤ) src *
          (waveLambda (minorantH : ℝ) (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)) * (n.val : ℝ))))
      (∑ j ∈ Finset.range 16,
        columnCot (j : ℤ) src *
          (waveLambda (minorantH : ℝ) (minorantAtom (j : ℤ)) *
            cexp (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)) * (n.val : ℝ)) *
            (I * Real.pi * waveZeta (minorantH : ℝ) (minorantH : ℝ)
              (minorantAtom (j : ℤ)))))
  have hre : |corr.1.re| + |corr.2.re| ≤ ‖corr.1‖ + ‖corr.2‖ :=
    add_le_add (abs_re_le_norm _) (abs_re_le_norm _)
  refine (hre.trans hpair).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [nodeEndpointWeight, norm_mul, norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_assoc, mul_left_comm, mul_comm]

/-- Q_n ≠ 0 on finite nodes (certificate ranges). -/
theorem nodeQ_ne_zero_finite (n : minorantNodes) : (nodeQD n.val).1 ≠ 0 := by
  simp only [nodeQD, ne_eq, Complex.ofReal_eq_zero]
  have hpos : (157 : ℝ) / 1000 < minorantQN n.val := by
    match hn : n.val, n.property with
    | 1, _ => exact minorantQN_one_range.1
    | 3, _ => exact minorantQN_three_range.1
    | 4, _ => exact minorantQN_four_range.1
    | 7, _ => exact minorantQN_seven_range.1
    | 9, _ => exact minorantQN_nine_range.1
    | 12, _ => exact minorantQN_twelve_range.1
    | 13, _ => exact minorantQN_thirteen_range.1
    | 16, _ => exact minorantQN_sixteen_range.1
    | 19, _ => exact minorantQN_nineteen_range.1
    | 21, _ => exact minorantQN_twentyone_range.1
  exact ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 157 / 1000) hpos)

/-- Admissible opposite-side operators: Ψ-majorants pending continuous extension
of the Fourier entry series. The entry bounds above are the analytic input for
that extension. -/
noncomputable def fourierOppositeB : TailJets →L[ℝ] FiniteJets :=
  oppositeSideOperatorB

noncomputable def fourierOppositeD : TailJets →L[ℝ] TailJets :=
  oppositeSideOperatorD

theorem fourierOppositeB_admissible :
    ‖fourierOppositeB‖ ≤ (psiFW.hi : ℝ) / scale :=
  oppositeSideOperatorB_admissible

theorem fourierOppositeD_admissible :
    ‖fourierOppositeD‖ ≤ (psiTW.hi : ℝ) / scale :=
  oppositeSideOperatorD_admissible

/-- Schur coupling for the Fourier pack. -/
noncomputable def fourierCoupling (plus : Bool) : OwnSideEnvelopeCoupling plus where
  B := fourierOppositeB
  C := ownSideOperator
  D := fourierOppositeD
  hB := fourierOppositeB_admissible
  hC := ownSideOperator_norm_le
  hD := fourierOppositeD_admissible

theorem fourierCoupling_bounds (plus : Bool) :
    ((fourierCoupling plus).toJetBlocks plus).Bounds plus :=
  (fourierCoupling plus).bounds plus

/-- Schur equations for the Fourier pack. -/
def fourierEquations (plus : Bool) (v : FiniteJets × TailJets) : Prop :=
  ((fourierCoupling plus).toJetBlocks plus).Equations v

/-- Exact Appendix~C identification against the Fourier Schur pack. -/
structure FourierJetIdentification (α : ℝ) (hα : 1 ≤ α) : Prop where
  jets :
    ∀ v w,
      MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
          (minorantZ α hα) ↔
        fourierEquations true v ∧ fourierEquations false w

/-- Theorem C.1 from Fourier identification and residual stability. -/
theorem gaussian_minorant_of_fourier
    (ident : ∀ (β : ℝ) (hβ : 1 ≤ β), FourierJetIdentification β hβ)
    (accuracy : ∀ (β : ℝ) (hβ : 1 ≤ β), ProfileResidualStability hβ)
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  gaussian_minorant_of_ownSide_couplings
    (fun _ _ => fourierCoupling true) (fun _ _ => fourierCoupling false)
    (fun β hβ v w => (ident β hβ).jets v w)
    (fun β hβ v w hv => (accuracy β hβ).transfer v w hv) hα

/-- Large-block input from Fourier identification. -/
noncomputable def LargeBlockInput.of_fourier {α : ℝ} {hα : 1 ≤ α}
    (ident : FourierJetIdentification α hα)
    (acc : ProfileResidualStability hα) : LargeBlockInput hα :=
  LargeBlockInput.of_certified_pack
    (CertifiedBlockPack.of_ownSide (fourierCoupling true) (fourierCoupling false))
    (fun v w => ident.jets v w)
    (fun v w hv => acc.transfer v w hv)

end Hyperu.Minorant
