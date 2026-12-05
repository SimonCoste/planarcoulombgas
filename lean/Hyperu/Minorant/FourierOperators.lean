import Hyperu.Minorant.OwnSideOperator
import Hyperu.Minorant.OppositeSideOperator
import Hyperu.Minorant.WaveProfile
import Hyperu.Minorant.PsiBracket
import Hyperu.Minorant.FourierCoupling
import Hyperu.Minorant.CertDN
import Hyperu.Minorant.IdentificationPack
import Mathlib.Analysis.Normed.Lp.lpSpace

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

/-- Admissible opposite-side operators: Ψ-majorants pending continuous extension
of the Fourier entry series. -/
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
