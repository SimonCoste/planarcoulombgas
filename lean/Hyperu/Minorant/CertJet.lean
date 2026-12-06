import Hyperu.Minorant.CertR
import Hyperu.Minorant.CertW

/-!
# Jet envelopes and replication bounds (Lemma~\ref{lem:cert}(3)).
-/

open Hyperu.Minorant.Enclosure

namespace Hyperu.Minorant

def t0Nodes : List ℕ :=
  [25, 27, 28, 31, 36, 37, 39, 40, 43, 45, 48, 49, 52, 55, 57]

def etaEnc : Enclosure := ofRat 1 5 (by decide)

def piTight : Enclosure := piEnclosure 30 8

def certKappa : Enclosure :=
  piTight.div (ofInt 36)
    (Or.inl (by simpa [ofInt] using mul_pos (by decide : (0 : ℤ) < 36) scale_pos))

lemma hi_nonneg_add (a b : Enclosure) (ha : 0 ≤ a.hi) (hb : 0 ≤ b.hi) : 0 ≤ (a.add b).hi := by
  simp [add]
  omega

def encSqrt (I : Enclosure) : Enclosure :=
  if h : 0 ≤ I.lo then I.sqrt h
  else (ofInt 0).sqrt (by simp [ofInt])

def wSlotC (j : ℕ) : Enclosure :=
  if j = 0 then ofInt 0 else factorC.mul (innerC j)

def wSlotD (j : ℕ) : Enclosure :=
  if j = 0 then ofInt 0 else factorD.mul (innerD j)

def wColC : List Enclosure := (List.range 16).map wSlotC
def wColD : List Enclosure := (List.range 16).map wSlotD

def envParams (k v t : Enclosure) : Enclosure × Enclosure × Enclosure × Enclosure × Enclosure :=
  let denom := k.mul k |>.add (t.mul t)
  let Xk := divOr bConst denom
  let ell := encSqrt Xk
  let kh := k.sub hSmall
  let innerA := (t.mul t).add (kh.mul kh)
  let da := piTight.mul (encSqrt innerA)
  let innerB := (v.mul v).add ((bConst.sub (((ofInt 2).mul k).mul v)).mul Xk)
  let db := piTight.mul (encSqrt innerB)
  let Ea := piTight.mul kh
  let Eb := piTight.mul (Xk.mul k |>.sub v)
  (ell, da, db, Ea, Eb)

def expNeg (I : Enclosure) : Enclosure :=
  expEnc I.neg

def jetNodeAcc (pi : Enclosure) (cs : List CEnclosure) (k v : Enclosure) (j n : ℕ) (acc : Enclosure) : Enclosure :=
  let (ell, _, db, _, Eb) := envParams k v (tFreq j)
  let nm := n % 36
  let q := qAt pi cs nm
  let d := dAt pi cs nm
  let fac := (ofInt 1).add ((d.abs).add db)
  let num := (fac.mul ell).mul (expNeg (Eb.mul (ofInt (n : ℤ))))
  acc.add (divOr num q)

def jetRow (pi : Enclosure) (cs : List CEnclosure) (nodes : List ℕ) (k v : Enclosure) (j : ℕ)
    (periodic : Bool) : Enclosure :=
  let base := nodes.foldl (fun acc n => jetNodeAcc pi cs k v j n acc) (ofInt 0)
  if periodic then
    let (_, _, _, _, Eb) := envParams k v (tFreq j)
    let denom := (ofInt 1).sub (expNeg ((ofInt 36).mul Eb))
    divOr base denom
  else base

def dotCol (row col : List Enclosure) : Enclosure :=
  (List.range 16).foldl (fun acc j =>
    acc.add ((row.getD j (ofInt 0)).mul (col.getD j (ofInt 0)))) (ofInt 0)

def encMax (a b : Enclosure) : Enclosure :=
  if b.hi < a.hi then a else b

def jetEnvSum (nodes : List ℕ) (k v : Enclosure) (cols : List (List Enclosure))
    (periodic : Bool) : Enclosure :=
  let row := (List.range 16).map fun j =>
    jetRow piTight coeffList nodes k v j periodic
  cols.foldl (fun best col => encMax best (dotCol row col)) (ofInt 0)

def mAbsCols : List (List Enclosure) :=
  -- The envelope is over all of L, including the two fixed origin columns.
  -- Only construction of the variable-node matrix R drops these columns.
  let cols := allColumns piTight coeffList certKappa
  cols.map fun col => col.map CEnclosure.norm

def vAbsCol : List Enclosure :=
  (vColumn coeffList).map CEnclosure.norm

def wCols : List (List Enclosure) := [wColC, wColD]

def psiFW : Enclosure := jetEnvSum fNodes hSmall hLarge wCols false
def psiTM : Enclosure := jetEnvSum t0Nodes hLarge hSmall mAbsCols true
def psiTW : Enclosure := jetEnvSum t0Nodes hSmall hSmall wCols true
def psiTV : Enclosure := jetEnvSum t0Nodes hSmall hSmall [vAbsCol] true

def repBound : Enclosure :=
  let num := (ofInt 1).add (piTight.mul etaEnc)
  let den := (expEnc ((ofInt 36).mul (piTight.mul etaEnc))).sub (ofInt 1)
  divOr num den

def jetOk : Bool :=
  decide (psiFW.hi < 335 * scale ∧
    psiTM.hi * (10 ^ 15 : ℤ) < 7 * scale ∧
    psiTW.hi * (10 ^ 9 : ℤ) < 23 * scale ∧
    psiTV.hi * (10 ^ 9 : ℤ) < 127 * scale ∧
    repBound.hi * (10 ^ 11 : ℤ) < 25 * scale)

set_option maxHeartbeats 0 in
theorem jet_ok : jetOk = true := by
  native_decide

set_option maxHeartbeats 0 in
theorem psi_fW_hi_lt : psiFW.hi < 335 * scale := by
  have h := jet_ok
  simp only [jetOk, decide_eq_true_iff] at h
  exact h.1

theorem psi_fW_lt : (psiFW.hi : ℝ) / scale < (335 : ℝ) := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have h := psi_fW_hi_lt
  rw [div_lt_iff₀ hs]
  exact_mod_cast h

private theorem jet_ok_parts :
    psiFW.hi < 335 * scale ∧
      psiTM.hi * (10 ^ 15 : ℤ) < 7 * scale ∧
      psiTW.hi * (10 ^ 9 : ℤ) < 23 * scale ∧
      psiTV.hi * (10 ^ 9 : ℤ) < 127 * scale ∧
      repBound.hi * (10 ^ 11 : ℤ) < 25 * scale := by
  have h := jet_ok
  simpa only [jetOk, decide_eq_true_iff] using h

theorem psi_TM_hi_lt : psiTM.hi * (10 ^ 15 : ℤ) < 7 * scale := jet_ok_parts.2.1
theorem psi_TW_hi_lt : psiTW.hi * (10 ^ 9 : ℤ) < 23 * scale := jet_ok_parts.2.2.1
theorem psi_TV_hi_lt : psiTV.hi * (10 ^ 9 : ℤ) < 127 * scale := jet_ok_parts.2.2.2.1
theorem repBound_hi_lt : repBound.hi * (10 ^ 11 : ℤ) < 25 * scale := jet_ok_parts.2.2.2.2

private lemma scale_pos_real : (0 : ℝ) < scale := by exact_mod_cast scale_pos

theorem psi_TM_lt : (psiTM.hi : ℝ) / scale < (7 : ℝ) / 10 ^ 15 := by
  have hcast : (psiTM.hi : ℝ) * (10 ^ 15 : ℝ) < 7 * scale := by exact_mod_cast psi_TM_hi_lt
  have hs := scale_pos_real
  rw [div_lt_div_iff₀ hs (by positivity : (0 : ℝ) < 10 ^ 15)]
  linarith

theorem psi_TW_lt : (psiTW.hi : ℝ) / scale < (23 : ℝ) / 10 ^ 9 := by
  have hcast : (psiTW.hi : ℝ) * (10 ^ 9 : ℝ) < 23 * scale := by exact_mod_cast psi_TW_hi_lt
  have hs := scale_pos_real
  rw [div_lt_div_iff₀ hs (by positivity : (0 : ℝ) < 10 ^ 9)]
  linarith

theorem psi_TV_lt : (psiTV.hi : ℝ) / scale < (127 : ℝ) / 10 ^ 9 := by
  have hcast : (psiTV.hi : ℝ) * (10 ^ 9 : ℝ) < 127 * scale := by exact_mod_cast psi_TV_hi_lt
  have hs := scale_pos_real
  rw [div_lt_div_iff₀ hs (by positivity : (0 : ℝ) < 10 ^ 9)]
  linarith

theorem repBound_lt : (repBound.hi : ℝ) / scale < (25 : ℝ) / 10 ^ 11 := by
  have hcast : (repBound.hi : ℝ) * (10 ^ 11 : ℝ) < 25 * scale := by exact_mod_cast repBound_hi_lt
  have hs := scale_pos_real
  rw [div_lt_div_iff₀ hs (by positivity : (0 : ℝ) < 10 ^ 11)]
  linarith

end Hyperu.Minorant
