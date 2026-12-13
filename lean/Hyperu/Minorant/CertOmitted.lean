module

public import Hyperu.Minorant.CertJet

@[expose] public section

/-!
# Omitted target envelopes (Lemma~\ref{lem:cert}(3)).
-/

open Hyperu.Minorant.Enclosure

namespace Hyperu.Minorant

def zEnc : Enclosure := ofRat 391 1000 (by decide)

def omFNode (pi : Enclosure) (cs : List CEnclosure) (n : ℕ) : Enclosure :=
  let q1 := qAt pi cs 1
  let qn := qAt pi cs n
  let dn := dAt pi cs n
  let ratio := divOr q1 qn
  let bracket := (ofInt 1).add zEnc |>.add (zEnc.mul ((piTight.mul etaEnc).sub dn).abs)
  let expArg :=
    (piTight.mul etaEnc).mul (ofInt (n : ℤ)) |>.add (divOr (ofInt (1 - n : ℤ)) zEnc)
  (ratio.mul bracket).mul (expEnc expArg)

def omFNodes : List ℕ := [9, 12, 13, 16, 19, 21]

def omF : Enclosure :=
  omFNodes.foldl (fun acc n => acc.add (omFNode piTight coeffList n)) (ofInt 0)

def omTNode (pi : Enclosure) (cs : List CEnclosure) (n : ℕ) : Enclosure :=
  let nm := n % 36
  let q1 := qAt pi cs 1
  let qn := qAt pi cs nm
  let dn := dAt pi cs nm
  let ratio := divOr q1 qn
  let bracket := (ofInt 1).add zEnc |>.add (zEnc.mul dn.abs)
  let expArg := divOr (ofInt (1 - n : ℤ)) zEnc
  (ratio.mul bracket).mul (expEnc expArg)

def omTBase : Enclosure :=
  t0Nodes.foldl (fun acc n => acc.add (omTNode piTight coeffList n)) (ofInt 0)

def omT : Enclosure :=
  let negArg := (ofInt (-36)).mul (divOr (ofInt 1) zEnc)
  let denom := (ofInt 1).sub (expEnc negArg)
  divOr omTBase denom

def omittedOk : Bool :=
  decide (omF.hi * (10 ^ 9 : ℤ) < 81 * scale ∧
    omT.hi * (10 ^ 30 : ℤ) < 92 * scale)

set_option maxHeartbeats 0 in
theorem omitted_ok : omittedOk = true := by
  decide +kernel

theorem om_f_scale_lt : omF.hi * (10 ^ 9 : ℤ) < 81 * scale := by
  have h := omitted_ok
  simp only [omittedOk, decide_eq_true_iff] at h
  exact h.1

theorem om_t_scale_lt : omT.hi * (10 ^ 30 : ℤ) < 92 * scale := by
  have h := omitted_ok
  simp only [omittedOk, decide_eq_true_iff] at h
  exact h.2

end Hyperu.Minorant