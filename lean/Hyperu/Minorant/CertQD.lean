module

public import Hyperu.Minorant.CertW
public import Hyperu.Minorant.Angle

@[expose] public section

/-!
# Fourier enclosures of `Q_n` and `D_n`.

`Q_n` is `∑_j -Re(P_j e^{i π j n / 18}) (π j / 18)^2` and `D_n` is the third-power
sum divided by `3 Q_n`. Both are the sums that enter the wave jet.
-/

open Hyperu.Minorant.Enclosure

namespace Hyperu.Minorant

def nodesI : List ℕ := [0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]

set_option maxHeartbeats 0 in
theorem baseReady : ∀ m ∈ smallAngles,
    0 ≤ (quarterAngle m 30 8).lo ∧ (quarterAngle m 30 8).hi * 4 ≤ scale := by
  decide +kernel

def tightAngles : List ℕ := [2, 6, 8, 14, 18, 20, 24, 26, 32]

set_option maxHeartbeats 0 in
theorem tightReady : ∀ m ∈ tightAngles,
    0 ≤ (quarterAngle m 30 8).lo ∧ (quarterAngle m 30 8).hi * 4 ≤ scale := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem tightAngles_pos : ∀ m ∈ tightAngles, 0 < m := by
  decide +kernel

def pairDirectT (m : ℕ) (hm : m ∈ tightAngles) : CEnclosure × CEnclosure :=
  let sc := sinCosPi36 m 30 8 8 (tightReady m hm).1
  (⟨sc.cosEnc, sc.sinEnc.neg⟩, ⟨sc.cosEnc, sc.sinEnc⟩)

def pairShiftT (m : ℕ) (hm : m ∈ tightAngles) : CEnclosure × CEnclosure :=
  let sc := sinCosPi36 m 30 8 8 (tightReady m hm).1
  let cn := sc.cosEnc.neg
  (⟨cn, sc.sinEnc⟩, ⟨cn, sc.sinEnc.neg⟩)

/-- Tight `(exp(-i π a / 18), exp(i π a / 18))`. -/
def expPairT (a : ℕ) : CEnclosure × CEnclosure :=
  match a with
  | 0 => (oneC, oneC)
  | 1 => pairDirectT 2 (by decide)
  | 3 => pairDirectT 6 (by decide)
  | 4 => pairDirectT 8 (by decide)
  | 7 => pairDirectT 14 (by decide)
  | 9 => pairDirectT 18 (by decide)
  | 12 => pairDirectT 24 (by decide)
  | 13 => pairDirectT 26 (by decide)
  | 16 => pairDirectT 32 (by decide)
  | 19 => pairShiftT 2 (by decide)
  | 21 => pairShiftT 6 (by decide)
  | 25 => pairShiftT 14 (by decide)
  | 27 => pairShiftT 18 (by decide)
  | 28 => pairShiftT 20 (by decide)
  | 31 => pairShiftT 26 (by decide)
  | _ => (zeroC, zeroC)

def foldTight : List ℕ → Window
  | [] => unitW
  | a :: as => convWindow (expPairT a).1 (expPairT a).2 (foldTight as)

def coeffList : List CEnclosure :=
  let w := foldTight residueList
  List.ofFn (fun i : Fin 16 => readW w (i.val : ℤ))

/-- Sine and cosine of `π m / 36` from the tight Machin enclosure. -/
def cosSinTight (m : ℕ) : SinCos :=
  if h : 0 < angleBase m then
    let sc := sinCosPi36 (angleBase m) 30 8 8 (baseReady _ (angleBase_mem m h)).1
    if angleFlip m then ⟨sc.sinEnc.neg, sc.cosEnc⟩ else sc
  else ⟨ofInt 0, ofInt 1⟩

def phase (m : ℕ) : CEnclosure :=
  let sc := cosSinTight m
  ⟨sc.cosEnc, sc.sinEnc⟩

def ptEnc (pi : Enclosure) (j : ℕ) : Enclosure :=
  (pi.mul (ofInt (j : ℤ))).div (ofInt 18)
    (Or.inl (by simpa [ofInt] using mul_pos (by decide : (0 : ℤ) < 18) scale_pos))

def qTerm (pi : Enclosure) (cs : List CEnclosure) (n j : ℕ) : Enclosure :=
  let pj := (cs.getD j zeroC).mul (phase (2 * j * n))
  let pt := ptEnc pi j
  (pj.re.mul pt).mul pt

def dTerm (pi : Enclosure) (cs : List CEnclosure) (n j : ℕ) : Enclosure :=
  let pj := (cs.getD j zeroC).mul (phase (2 * j * n))
  let pt := ptEnc pi j
  pj.im.mul ((pt.mul pt).mul pt)

def qAt (pi : Enclosure) (cs : List CEnclosure) (n : ℕ) : Enclosure :=
  (List.range 16).foldl (fun acc j => acc.sub (qTerm pi cs n j)) (ofInt 0)

def dNum (pi : Enclosure) (cs : List CEnclosure) (n : ℕ) : Enclosure :=
  (List.range 16).foldl (fun acc j => acc.add (dTerm pi cs n j)) (ofInt 0)

def divOr (I J : Enclosure) : Enclosure :=
  if h : 0 < J.lo then I.div J (Or.inl h)
  else if h : J.hi < 0 then I.div J (Or.inr h)
  else ofInt 0

def dAt (pi : Enclosure) (cs : List CEnclosure) (n : ℕ) : Enclosure :=
  divOr (dNum pi cs n) ((ofInt 3).mul (qAt pi cs n))

def qInRange (q : Enclosure) : Bool :=
  decide (157 * scale < q.lo * 1000 ∧ q.hi < 40 * scale)

def dInRange (d : Enclosure) : Bool :=
  decide ((d.abs).hi * 100 < 283 * scale)

def qdOk : Bool :=
  let pi := piEnclosure 30 8
  let cs := coeffList
  nodesI.all (fun n => qInRange (qAt pi cs n) && dInRange (dAt pi cs n)) &&
    decide (16 * scale < (qAt pi cs 16).lo) &&
    decide (16 * scale < (qAt pi cs 19).lo) &&
    decide (16 * scale < (qAt pi cs 21).lo)

set_option maxHeartbeats 0 in
theorem qd_ok : qdOk = true := by
  decide +kernel

end Hyperu.Minorant
