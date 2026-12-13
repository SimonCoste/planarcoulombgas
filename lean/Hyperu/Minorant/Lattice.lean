module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic

@[expose] public section

/-!
# Triangular lattice `A₂`

Unit-covolume triangular lattice, its dual, and the shell residues of Appendix C.
-/

open scoped RealInnerProductSpace Matrix

namespace Hyperu.Minorant

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `b = √3 / 2`. -/
noncomputable def triB : ℝ := Real.sqrt 3 / 2

lemma triB_pos : 0 < triB := by
  unfold triB
  positivity

lemma triB_ne_zero : triB ≠ 0 := triB_pos.ne'

lemma triB_sq : triB ^ 2 = 3 / 4 := by
  unfold triB
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- Point with the given orthonormal coordinates. -/
def ofCoords (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] lemma ofCoords_zero (x y : ℝ) : ofCoords x y 0 = x := by
  simp [ofCoords]

@[simp] lemma ofCoords_one (x y : ℝ) : ofCoords x y 1 = y := by
  simp [ofCoords]

lemma ofCoords_coord (v : Plane) : ofCoords (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> simp

lemma inner_ofCoords (x y x' y' : ℝ) :
    ⟪ofCoords x y, ofCoords x' y'⟫ = x * x' + y * y' := by
  simp [ofCoords, PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma norm_sq_ofCoords (x y : ℝ) : ‖ofCoords x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_ofCoords]
  ring

/-- `b^{-1/2}`. -/
noncomputable def triScale : ℝ := Real.sqrt (triB⁻¹)

lemma triScale_pos : 0 < triScale :=
  Real.sqrt_pos.mpr (inv_pos.mpr triB_pos)

lemma triScale_ne_zero : triScale ≠ 0 := triScale_pos.ne'

lemma triScale_sq : triScale ^ 2 = triB⁻¹ :=
  Real.sq_sqrt (inv_nonneg.mpr triB_pos.le)

lemma triScale_mul_triB : triScale * (triScale * triB) = 1 := by
  rw [← mul_assoc, ← pow_two, triScale_sq]
  field_simp [triB_ne_zero]

/-- Basis matrix of `A₂`. -/
noncomputable def triM : Matrix (Fin 2) (Fin 2) ℝ :=
  !![triScale, triScale / 2; 0, triScale * triB]

lemma triM_det : triM.det = 1 := by
  simp only [triM, Matrix.det_fin_two_of]
  ring_nf
  rw [triScale_sq]
  field_simp [triB_ne_zero]

/-- Explicit inverse, using `det M = 1`. -/
noncomputable def triMInv : Matrix (Fin 2) (Fin 2) ℝ :=
  !![triScale * triB, -(triScale / 2); 0, triScale]

lemma triM_mul_triMInv : triM * triMInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triM, triMInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> rw [triScale_sq] <;> field_simp [triB_ne_zero]

lemma triMInv_eq : triM⁻¹ = triMInv := by
  refine Matrix.inv_eq_right_inv ?_
  simpa using triM_mul_triMInv

/-- `J` and `J⁻¹`. -/
def rotJMat : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

def rotJInvMat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

lemma rotJInvMat_mul_rotJMat : rotJInvMat * rotJMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotJMat, rotJInvMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma rotJMat_inv : rotJMat⁻¹ = rotJInvMat :=
  Matrix.inv_eq_left_inv rotJInvMat_mul_rotJMat

/-- `M^{-⊤} = J M J^{-1}`. -/
lemma triM_inv_transpose :
    (triM⁻¹)ᵀ = rotJMat * triM * rotJInvMat := by
  rw [triMInv_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triM, triMInv, rotJMat, rotJInvMat, Matrix.mul_apply, Matrix.transpose,
      Fin.sum_univ_two]

/-- Integer combination of the two basis vectors. -/
noncomputable def latticePoint (m n : ℤ) : Plane :=
  ofCoords (triM 0 0 * (m : ℝ) + triM 0 1 * (n : ℝ))
    (triM 1 0 * (m : ℝ) + triM 1 1 * (n : ℝ))

/-- `A₂ = M ℤ²`. -/
def A2 : Set Plane := Set.range fun p : ℤ × ℤ => latticePoint p.1 p.2

lemma latticePoint_mem_A2 (m n : ℤ) : latticePoint m n ∈ A2 :=
  ⟨(m, n), rfl⟩

@[simp] lemma latticePoint_zero : latticePoint 0 0 = 0 := by
  simp [latticePoint, ofCoords]

lemma latticePoint_eq_coords (m n : ℤ) :
    latticePoint m n =
      ofCoords (triScale * (m : ℝ) + triScale / 2 * (n : ℝ))
        (triScale * triB * (n : ℝ)) := by
  simp [latticePoint, triM]

/-- Right-angle rotation `(x, y) ↦ (-y, x)`. -/
def rotate (v : Plane) : Plane := ofCoords (-v 1) (v 0)

lemma rotate_ofCoords (x y : ℝ) : rotate (ofCoords x y) = ofCoords (-y) x := by
  simp [rotate]

lemma rotate_latticePoint (m n : ℤ) :
    rotate (latticePoint m n) =
      ofCoords (-(triScale * triB * (n : ℝ)))
        (triScale * (m : ℝ) + triScale / 2 * (n : ℝ)) := by
  rw [latticePoint_eq_coords, rotate_ofCoords]

/-- Dual lattice: pairings against `A₂` are integers. -/
def A2dual : Set Plane :=
  {ξ | ∀ m n : ℤ, ∃ k : ℤ, ⟪ξ, latticePoint m n⟫ = (k : ℝ)}

lemma inner_latticePoint (ξ : Plane) (m n : ℤ) :
    ⟪ξ, latticePoint m n⟫ =
      (triScale * ξ 0) * (m : ℝ) +
        (triScale / 2 * ξ 0 + triScale * triB * ξ 1) * (n : ℝ) := by
  rw [← ofCoords_coord ξ, latticePoint_eq_coords, inner_ofCoords]
  simp only [ofCoords_zero, ofCoords_one]
  ring

lemma mem_A2dual_iff_coeffs (ξ : Plane) :
    ξ ∈ A2dual ↔
      ∃ a b : ℤ,
        triScale * ξ 0 = (a : ℝ) ∧
          triScale / 2 * ξ 0 + triScale * triB * ξ 1 = (b : ℝ) := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h 1 0
    obtain ⟨b, hb⟩ := h 0 1
    have ha' := inner_latticePoint ξ 1 0
    have hb' := inner_latticePoint ξ 0 1
    simp only [Int.cast_one, mul_one, Int.cast_zero, mul_zero, add_zero, zero_add] at ha' hb'
    exact ⟨a, b, by linarith, by linarith⟩
  · rintro ⟨a, b, ha, hb⟩ m n
    refine ⟨a * m + b * n, ?_⟩
    rw [inner_latticePoint, ha, hb]
    push_cast
    ring

lemma coord0_of_dualCoeff {ξ : Plane} {a : ℤ} (ha : triScale * ξ 0 = (a : ℝ)) :
    ξ 0 = (a : ℝ) * triScale * triB := by
  apply mul_left_cancel₀ triScale_ne_zero
  calc
    triScale * ξ 0 = (a : ℝ) := ha
    _ = (a : ℝ) * (triScale * (triScale * triB)) := by rw [triScale_mul_triB, mul_one]
    _ = triScale * ((a : ℝ) * triScale * triB) := by ring

lemma coord1_of_dualCoeff {ξ : Plane} {a b : ℤ}
    (ha : triScale * ξ 0 = (a : ℝ))
    (hb : triScale / 2 * ξ 0 + triScale * triB * ξ 1 = (b : ℝ)) :
    ξ 1 = triScale * (b : ℝ) - triScale * (a : ℝ) / 2 := by
  have h0 : ξ 0 = (a : ℝ) * triScale * triB := coord0_of_dualCoeff ha
  have hden : triScale * triB ≠ 0 := mul_ne_zero triScale_ne_zero triB_ne_zero
  have hsc : triScale * triB * triScale = 1 := by
    calc
      triScale * triB * triScale = triB * (triScale * triScale) := by ring
      _ = triB * triB⁻¹ := by rw [← pow_two, triScale_sq]
      _ = 1 := by field_simp [triB_ne_zero]
  have hb' : triScale * triB * ξ 1 = (b : ℝ) - triScale / 2 * ξ 0 := by linarith
  have hξ1 : ξ 1 = triScale * ((b : ℝ) - triScale / 2 * ξ 0) := by
    apply mul_left_cancel₀ hden
    calc
      triScale * triB * ξ 1 = (b : ℝ) - triScale / 2 * ξ 0 := hb'
      _ = triScale * triB * (triScale * ((b : ℝ) - triScale / 2 * ξ 0)) := by
        rw [← mul_assoc, hsc, one_mul]
  rw [hξ1, h0]
  have hsc2 : triScale ^ 2 * triB = 1 := by
    rw [triScale_sq]
    field_simp [triB_ne_zero]
  calc
    triScale * ((b : ℝ) - triScale / 2 * ((a : ℝ) * triScale * triB))
        = triScale * (b : ℝ) - triScale ^ 3 * triB * (a : ℝ) / 2 := by ring
    _ = triScale * (b : ℝ) - triScale * (triScale ^ 2 * triB) * (a : ℝ) / 2 := by ring
    _ = triScale * (b : ℝ) - triScale * (a : ℝ) / 2 := by rw [hsc2, mul_one]

lemma A2dual_eq_rotate_A2 : A2dual = rotate '' A2 := by
  ext ξ
  constructor
  · intro h
    obtain ⟨a, b, ha, hb⟩ := (mem_A2dual_iff_coeffs ξ).1 h
    refine ⟨latticePoint b (-a), latticePoint_mem_A2 _ _, ?_⟩
    rw [← ofCoords_coord ξ, rotate_latticePoint]
    congr 1
    · rw [coord0_of_dualCoeff ha]
      simp [Int.cast_neg]
      ring
    · rw [coord1_of_dualCoeff ha hb]
      simp [Int.cast_neg]
      ring
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨⟨m, n⟩, rfl⟩ := hv
    rw [mem_A2dual_iff_coeffs]
    refine ⟨-n, m, ?_, ?_⟩
    · rw [rotate_latticePoint]
      simp only [ofCoords_zero]
      calc
        triScale * (-(triScale * triB * (n : ℝ)))
            = -((n : ℝ) * (triScale * (triScale * triB))) := by ring
        _ = -((n : ℝ)) := by rw [triScale_mul_triB, mul_one]
        _ = ((-n : ℤ) : ℝ) := by simp
    · rw [rotate_latticePoint]
      simp only [ofCoords_zero, ofCoords_one]
      have hsc : triScale ^ 2 * triB = 1 := by
        rw [triScale_sq]
        field_simp [triB_ne_zero]
      calc
        triScale / 2 * (-(triScale * triB * (n : ℝ))) +
            triScale * triB * (triScale * (m : ℝ) + triScale / 2 * (n : ℝ))
          = (m : ℝ) * (triScale ^ 2 * triB) := by ring
        _ = (m : ℝ) := by rw [hsc, mul_one]

/-- Rotation preserves the Euclidean norm, so `A₂` and `A₂*` share shell radii. -/
lemma norm_rotate (v : Plane) : ‖rotate v‖ = ‖v‖ := by
  have hsq : ‖rotate v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [show rotate v = ofCoords (-v 1) (v 0) by rfl, ← ofCoords_coord v,
      norm_sq_ofCoords, norm_sq_ofCoords]
    simp only [ofCoords_zero, ofCoords_one]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Shell index `m² + mn + n²`. -/
def quadForm (m n : ℤ) : ℤ := m ^ 2 + m * n + n ^ 2

lemma quadForm_nonneg (m n : ℤ) : 0 ≤ quadForm m n := by
  unfold quadForm
  nlinarith [sq_nonneg (2 * m + n), sq_nonneg n]

lemma shell_radius (m n : ℤ) :
    triB * ‖latticePoint m n‖ ^ 2 = (quadForm m n : ℝ) := by
  rw [latticePoint_eq_coords, norm_sq_ofCoords]
  have hfac :
      (triScale * (m : ℝ) + triScale / 2 * (n : ℝ)) ^ 2 +
        (triScale * triB * (n : ℝ)) ^ 2 =
      triScale ^ 2 * ((m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2) := by
    have hb : triB ^ 2 = 3 / 4 := triB_sq
    field_simp
    ring_nf
    rw [hb]
    ring
  rw [hfac, triScale_sq]
  unfold quadForm
  field_simp [triB_ne_zero]
  push_cast
  ring

/-- Residue set `I`. -/
def shellResidues : Finset ℕ :=
  {0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31}

/-- Every residue class of the quadratic form modulo `36` lands in `I`. -/
lemma quadForm_fin :
    ∀ m n : Fin 36,
      (m.1 * m.1 + m.1 * n.1 + n.1 * n.1) % 36 ∈ shellResidues := by
  decide

lemma quadForm_emod (m n : ℤ) :
    ((quadForm m n) % 36).toNat ∈ shellResidues := by
  have h36 : (36 : ℤ) ≠ 0 := by decide
  have hm_nonneg : 0 ≤ m % 36 := Int.emod_nonneg _ h36
  have hn_nonneg : 0 ≤ n % 36 := Int.emod_nonneg _ h36
  have hm_lt : (m % 36).toNat < 36 := by
    rw [Int.toNat_lt hm_nonneg]
    exact_mod_cast Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 36)
  have hn_lt : (n % 36).toNat < 36 := by
    rw [Int.toNat_lt hn_nonneg]
    exact_mod_cast Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 36)
  let m' : Fin 36 := ⟨(m % 36).toNat, hm_lt⟩
  let n' : Fin 36 := ⟨(n % 36).toNat, hn_lt⟩
  have hm_back : ((m'.1 : ℕ) : ℤ) = m % 36 := Int.toNat_of_nonneg hm_nonneg
  have hn_back : ((n'.1 : ℕ) : ℤ) = n % 36 := Int.toNat_of_nonneg hn_nonneg
  have hm_cong : m ≡ (m'.1 : ℤ) [ZMOD 36] := by
    rw [hm_back]
    exact (Int.mod_modEq m 36).symm
  have hn_cong : n ≡ (n'.1 : ℤ) [ZMOD 36] := by
    rw [hn_back]
    exact (Int.mod_modEq n 36).symm
  have hform : quadForm m n ≡
      (m'.1 : ℤ) ^ 2 + (m'.1 : ℤ) * (n'.1 : ℤ) + (n'.1 : ℤ) ^ 2 [ZMOD 36] := by
    simpa [quadForm, add_assoc] using
      (hm_cong.pow 2).add ((hm_cong.mul hn_cong).add (hn_cong.pow 2))
  have hnat : (m'.1 : ℤ) ^ 2 + (m'.1 : ℤ) * (n'.1 : ℤ) + (n'.1 : ℤ) ^ 2 =
      ((m'.1 * m'.1 + m'.1 * n'.1 + n'.1 * n'.1 : ℕ) : ℤ) := by
    push_cast
    ring
  have hmod : quadForm m n % 36 =
      ((m'.1 * m'.1 + m'.1 * n'.1 + n'.1 * n'.1 : ℕ) : ℤ) % 36 := by
    rw [← hnat]
    exact hform.eq
  have hto : ((((m'.1 * m'.1 + m'.1 * n'.1 + n'.1 * n'.1 : ℕ) : ℤ) % 36).toNat) =
      (m'.1 * m'.1 + m'.1 * n'.1 + n'.1 * n'.1) % 36 := by
    set N := m'.1 * m'.1 + m'.1 * n'.1 + n'.1 * n'.1
    have hcoe : ((N : ℤ) % (36 : ℤ)) = ((N % 36 : ℕ) : ℤ) := (Int.natCast_emod N 36).symm
    rw [hcoe, Int.toNat_natCast]
  rw [hmod, hto]
  exact quadForm_fin m' n'

/-- Positive shells in `𝒩 = (36ℤ + I) ∩ (0, ∞)`. -/
def shellN : Set ℕ := {k | 0 < k ∧ k % 36 ∈ shellResidues}

lemma quadForm_toNat_mod (m n : ℤ) :
    (quadForm m n).toNat % 36 = ((quadForm m n) % 36).toNat := by
  have hq : 0 ≤ quadForm m n := quadForm_nonneg m n
  have hl : (((quadForm m n).toNat % 36 : ℕ) : ℤ) = quadForm m n % 36 := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hq]
    rfl
  have hr : ((((quadForm m n) % 36).toNat : ℕ) : ℤ) = quadForm m n % 36 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (36 : ℤ) ≠ 0))
  exact Nat.cast_injective (hl.trans hr.symm)

lemma quadForm_mem_shellN {m n : ℤ} (h0 : quadForm m n ≠ 0) :
    (quadForm m n).toNat ∈ shellN := by
  have hq : 0 ≤ quadForm m n := quadForm_nonneg m n
  have hpos : 0 < quadForm m n := lt_of_le_of_ne hq (Ne.symm h0)
  have hnat : 0 < (quadForm m n).toNat := by
    have : (quadForm m n).toNat ≠ 0 := by
      intro hz
      have : quadForm m n ≤ 0 := by
        have hcast : ((quadForm m n).toNat : ℤ) = quadForm m n := Int.toNat_of_nonneg hq
        rw [← hcast, hz, Nat.cast_zero]
      exact absurd hpos (not_lt_of_ge this)
    omega
  refine ⟨hnat, ?_⟩
  rw [quadForm_toNat_mod]
  exact quadForm_emod m n

lemma latticePoint_eq_zero_iff (m n : ℤ) :
    latticePoint m n = 0 ↔ quadForm m n = 0 := by
  constructor
  · intro h
    have hrad := shell_radius m n
    rw [h, norm_zero] at hrad
    have : (quadForm m n : ℝ) = 0 := by simpa using hrad.symm
    exact_mod_cast this
  · intro h
    have hrad := shell_radius m n
    rw [h, Int.cast_zero] at hrad
    have : ‖latticePoint m n‖ ^ 2 = 0 := by
      apply mul_left_cancel₀ triB_ne_zero
      simpa using hrad
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)

/-- A nonzero point of `A₂` has shell index in `𝒩`. -/
lemma nonzero_shell_mem_N {m n : ℤ} (h : latticePoint m n ≠ 0) :
    (quadForm m n).toNat ∈ shellN :=
  quadForm_mem_shellN (by
    intro hz
    exact h ((latticePoint_eq_zero_iff m n).mpr hz))

end Hyperu.Minorant
