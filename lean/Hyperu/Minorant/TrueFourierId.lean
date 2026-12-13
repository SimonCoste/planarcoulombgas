module

public import Hyperu.Minorant.RestoreJetEq
public import Hyperu.Minorant.FourierIdBridge
public import Hyperu.Minorant.FourierBCLM
public import Hyperu.Minorant.JetIdReduction

@[expose] public section

/-!
# Analytic identification of restored jets with the true Fourier Schur pack.

Reduces `TrueFourierJetIdentification` to finite/tail Schur bridges plus the
converse direction from Schur solutions back to `MatchesJets`.
-/

open scoped FourierTransform lp

namespace Hyperu.Minorant

/-- The continuous linear map reproduces the column series. -/
theorem trueFourierOppositeB_apply (w : TailJets) :
    (trueFourierOppositeB : TailJets →L[ℝ] FiniteJets) w = fourierBApplyColumns w := by
  simp [trueFourierOppositeB, fourierBLinear]

/-- Linearity of the restored finite residual in the Schur unknowns. -/
theorem restore_finite_value_linear (v w : FiniteJets × TailJets) (m : minorantNodes) :
    (certifiedComparator₁ + (1 / 2 : ℝ) • (v.1 + w.1)) (m, false) -
        certifiedComparator₁ (m, false) =
      ((1 / 2 : ℝ) • (v.1 + w.1)) (m, false) := by
  simp [Pi.add_apply, lp.coeFn_add, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

/-- Finite half of the Schur bridge. -/
structure FiniteSchurBridge (α : ℝ) (hα : 1 ≤ α)
    (hgain : uniformBGainMax ≤ (psiFW.hi : ℝ) / scale) : Prop where
  finite_eq :
    ∀ v w,
      MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
          (minorantZ α hα) →
        v.1 = ((trueFourierCoupling true hgain).toJetBlocks true).L
            (((trueFourierCoupling true hgain).toJetBlocks true).r +
              ((trueFourierCoupling true hgain).toJetBlocks true).B v.2) ∧
        w.1 = ((trueFourierCoupling false hgain).toJetBlocks false).L
            (((trueFourierCoupling false hgain).toJetBlocks false).r +
              ((trueFourierCoupling false hgain).toJetBlocks false).B w.2)

/-- Tail half of the Schur bridge. -/
structure TailSchurBridge (α : ℝ) (hα : 1 ≤ α)
    (hgain : uniformBGainMax ≤ (psiFW.hi : ℝ) / scale) : Prop where
  tail_eq :
    ∀ v w,
      MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
          (minorantZ α hα) →
        v.2 = ((trueFourierCoupling true hgain).toJetBlocks true).s +
            ((trueFourierCoupling true hgain).toJetBlocks true).C v.1 +
              ((trueFourierCoupling true hgain).toJetBlocks true).D v.2 ∧
        w.2 = ((trueFourierCoupling false hgain).toJetBlocks false).s +
            ((trueFourierCoupling false hgain).toJetBlocks false).C w.1 +
              ((trueFourierCoupling false hgain).toJetBlocks false).D w.2

theorem TrueFourierJetIdentification.of_bridges {α : ℝ} {hα : 1 ≤ α}
    {hgain : uniformBGainMax ≤ (psiFW.hi : ℝ) / scale}
    (hfin : FiniteSchurBridge α hα hgain)
    (htail : TailSchurBridge α hα hgain)
    (hconv :
      ∀ v w,
        trueFourierEquations true hgain v ∧ trueFourierEquations false hgain w →
          MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
            (minorantZ α hα)) :
    TrueFourierJetIdentification α hα hgain where
  jets := fun v w =>
    ⟨fun hj =>
      ⟨⟨(hfin.finite_eq v w hj).1, (htail.tail_eq v w hj).1⟩,
        ⟨(hfin.finite_eq v w hj).2, (htail.tail_eq v w hj).2⟩⟩,
      fun heq => hconv v w heq⟩

/-- Assembly: gain + bridges + profile discharge Theorem C.1. -/
theorem gaussian_minorant_of_bridges
    (hgain : uniformBGainMax ≤ (psiFW.hi : ℝ) / scale)
    (hfin : ∀ (β : ℝ) (hβ : 1 ≤ β), FiniteSchurBridge β hβ hgain)
    (htail : ∀ (β : ℝ) (hβ : 1 ≤ β), TailSchurBridge β hβ hgain)
    (hconv : ∀ (β : ℝ) (hβ : 1 ≤ β),
      ∀ v w,
        trueFourierEquations true hgain v ∧ trueFourierEquations false hgain w →
          MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
            (minorantZ β hβ))
    (accuracy : ∀ (β : ℝ) (hβ : 1 ≤ β), ProfileResidualStability hβ)
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  gaussian_minorant_of_true_fourier hgain
    (fun β hβ => TrueFourierJetIdentification.of_bridges
      (hfin β hβ) (htail β hβ) (hconv β hβ))
    accuracy hα

/-- Density-admissible assembly: continuous-density column bound + Ψ soundness
replace the discrete `uniformBGainMax ≤ psiFW` comparison. -/
theorem gaussian_minorant_of_density
    (hcol : DensityColumnJetBound)
    (hpsi : PsiFinite_le_psiFW)
    (ident : ∀ (β : ℝ) (hβ : 1 ≤ β),
      ∀ v w,
        MatchesJets (restoreNodes certifiedComparator₁ certifiedComparator₂ v w)
            (minorantZ β hβ) ↔
          ((trueFourierCoupling_density true hcol hpsi).toJetBlocks true).Equations v ∧
            ((trueFourierCoupling_density false hcol hpsi).toJetBlocks false).Equations w)
    (accuracy : ∀ (β : ℝ) (hβ : 1 ≤ β), ProfileResidualStability hβ)
    {α : ℝ} (hα : 0 < α) : Nonempty (MinorantAt α) :=
  gaussian_minorant_of_ownSide_couplings
    (fun _ _ => trueFourierCoupling_density true hcol hpsi)
    (fun _ _ => trueFourierCoupling_density false hcol hpsi)
    ident
    (fun β hβ v w hv => (accuracy β hβ).transfer v w hv) hα

end Hyperu.Minorant
