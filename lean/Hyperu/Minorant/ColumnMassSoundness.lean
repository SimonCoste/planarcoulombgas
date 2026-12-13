module

public import Hyperu.Minorant.CertR
public import Hyperu.Minorant.CertFoldTight
public import Hyperu.Minorant.CertColumnSoundness
public import Hyperu.Minorant.Columns

@[expose] public section

/-!
# Soundness of `slotColumns` against folded masses.

Phase and single-term enclosures match `columnPhase` / the cosine summands.
-/

open Complex
open Hyperu.Minorant.Enclosure

namespace Hyperu.Minorant

theorem columnCsc_fifteen (n : ℝ) : columnCsc 15 n = 0 := by
  simp [columnCsc]

/-- Real form of the phase-argument identity. -/
private theorem phase_arg_real (ℓ j n : ℕ) (hle : j ≤ ℓ) :
    Real.pi * (2 * ((ℓ - j : ℕ) : ℝ) * (n : ℝ)) / 36 =
      Real.pi * ((ℓ : ℝ) - (j : ℝ)) / 18 * (n : ℝ) := by
  have hdiff : ((ℓ - j : ℕ) : ℝ) = (ℓ : ℝ) - (j : ℝ) := Nat.cast_sub hle
  rw [hdiff]
  ring

/-- Complex form matching `phase_holds` against `columnPhase`. -/
private theorem phase_arg_eq (ℓ j n : ℕ) (hle : j ≤ ℓ) :
    I * (Real.pi * ((2 * (ℓ - j) * n : ℕ) : ℝ) / 36) =
      I * Real.pi * (((ℓ : ℤ) - (j : ℤ) : ℝ)) / 18 * (n : ℝ) := by
  have hnat : ((2 * (ℓ - j) * n : ℕ) : ℝ) = 2 * ((ℓ - j : ℕ) : ℝ) * (n : ℝ) := by
    push_cast; ring
  have hr := phase_arg_real ℓ j n hle
  have hs : Real.pi * ((2 * (ℓ - j) * n : ℕ) : ℝ) / 36 =
      Real.pi * (((ℓ : ℤ) - (j : ℤ) : ℝ)) / 18 * (n : ℝ) := by
    rw [hnat, hr]
    push_cast
    ring
  have hL : I * (Real.pi * ((2 * (ℓ - j) * n : ℕ) : ℝ) / 36 : ℂ) =
      I * ↑(Real.pi * ((2 * (ℓ - j) * n : ℕ) : ℝ) / 36 : ℝ) := by
    push_cast; ring
  have hR : I * Real.pi * (((ℓ : ℤ) - (j : ℤ) : ℝ)) / 18 * (n : ℝ) =
      I * ↑(Real.pi * (((ℓ : ℤ) - (j : ℤ) : ℝ)) / 18 * (n : ℝ) : ℝ) := by
    push_cast; ring
  rw [hL, hR, hs]

/-- `phase (2(ℓ-j)n)` encloses `columnPhase ℓ j n` when `j ≤ ℓ`. -/
theorem phase_holds_columnPhase (ℓ j n : ℕ) (hle : j ≤ ℓ) :
    (phase (2 * (ℓ - j) * n)).holds (columnPhase (ℓ : ℤ) (j : ℤ) (n : ℝ)) := by
  have h1 : (phase (2 * (ℓ - j) * n)).holds
      (Complex.exp (I * (Real.pi * ((2 * (ℓ - j) * n : ℕ) : ℝ) / 36))) :=
    phase_holds (2 * (ℓ - j) * n)
  have h2 : (phase (2 * (ℓ - j) * n)).holds
      (Complex.exp (I * Real.pi * (((ℓ : ℤ) - (j : ℤ) : ℝ)) / 18 * (n : ℝ))) := by
    rwa [phase_arg_eq ℓ j n hle] at h1
  simpa [columnPhase] using h2

/-- One cosine summand is enclosed by the corresponding `slotColumns` term. -/
theorem slot_term_csc_holds (ℓ j n : ℕ) (hℓ : ℓ < 16) (hle : j ≤ ℓ) :
    (((coeffList.getD ℓ zeroC).mul (phase (2 * (ℓ - j) * n))).smul
        (ofInt (ℓ - j : ℤ))).holds
      (((ℓ - j : ℤ) : ℂ) * minorantPCoeff ℓ * columnPhase ℓ j n) := by
  have hP : (coeffList.getD ℓ zeroC).holds (minorantPCoeff ℓ) := by
    simpa using coeffList_holds ⟨ℓ, hℓ⟩
  have hph := phase_holds_columnPhase ℓ j n hle
  have hmul := CEnclosure.mul_holds hP hph
  have hsmul := CEnclosure.smul_holds (ofInt_holds (ℓ - j : ℤ)) hmul
  have heq :
      ((ℓ - j : ℤ) : ℂ) * (minorantPCoeff ℓ * columnPhase ℓ j n) =
        ((ℓ - j : ℤ) : ℂ) * minorantPCoeff ℓ * columnPhase ℓ j n := by
    ring
  exact heq ▸ hsmul

/-- Soundness package for all cosine slots. -/
structure MassCscSoundness : Prop where
  holds :
    ∀ (j : Fin 16) (n : ℕ),
      ((nodeColumns piTight coeffList certKappa n).1.getD j.val zeroC).holds
        (columnCsc (j : ℤ) n)

/-- Soundness package for all cotangent slots. -/
structure MassCotSoundness : Prop where
  holds :
    ∀ (j : Fin 16) (n : ℕ),
      ((nodeColumns piTight coeffList certKappa n).2.getD j.val zeroC).holds
        (columnCot (j : ℤ) n)

/-- Scaled zero enclosure holds the vanishing cosine mass at atom 15. -/
theorem massCsc_fifteen_scaled_holds (n : ℕ) :
    (zeroC.smul
        (((ofInt (-4)).mul (certKappa.mul certKappa)).mul (bFold 15))).holds
      (columnCsc 15 n) := by
  rw [columnCsc_fifteen]
  have hb : bFold 15 = ofInt 2 := by simp [bFold]
  rw [hb]
  have hscalar :=
    Enclosure.mul_holds
      (Enclosure.mul_holds (ofInt_holds (-4))
        (Enclosure.mul_holds certKappa_holds certKappa_holds))
      (ofInt_holds (2 : ℤ))
  have h := CEnclosure.smul_holds hscalar zeroC_holds
  simpa [mul_zero] using h

/-- `bFold` encloses the real fold weight. -/
theorem bFold_holds_foldWeight (j : ℕ) :
    (bFold j).holds (if j = 0 then (1 : ℝ) else 2) := by
  unfold bFold
  split_ifs with h
  · simpa using ofInt_holds (1 : ℤ)
  · simpa using ofInt_holds (2 : ℤ)

theorem foldWeight_re (j : ℤ) : (foldWeight j).re = if j = 0 then (1 : ℝ) else 2 := by
  unfold foldWeight
  split_ifs <;> simp

end Hyperu.Minorant
