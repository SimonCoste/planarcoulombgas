import Hyperu.Minorant.CertOmitted

/-!
# Curvature envelopes (Lemma~\ref{lem:cert}(4)).
-/

open Hyperu.Minorant.Enclosure

namespace Hyperu.Minorant

def sPts : List Enclosure :=
  [ofInt 0, ofInt 1, ofInt 2, ofRat 29 2 (by decide), ofInt 23]

def lLim : List Enclosure :=
  [ofInt 1498, ofRat 451 10 (by decide), ofRat 138 10 (by decide),
    ofRat 458 100000 (by decide), ofRat 22 1000000 (by decide)]

def cLim : List Enclosure :=
  [ofInt 13530, ofInt 151, ofInt 31, ofRat 122 100000 (by decide),
    ofRat 4 1000000 (by decide)]

def tLim : List Enclosure :=
  [ofInt 26500, ofInt 1160, ofInt 800, ofInt 800, ofInt 800]

def curvRowA (s0 : Enclosure) (j : ℕ) : Enclosure :=
  let (_, da, _, Ea, _) := envParams hLarge hSmall (tFreq j)
  (da.mul da).mul (expEnc (Ea.neg.mul s0))

def curvRowB (s0 : Enclosure) (j : ℕ) : Enclosure :=
  let (ell, _, db, _, Eb) := envParams hLarge hSmall (tFreq j)
  (((db.mul db).mul ell)).mul (expEnc (Eb.neg.mul s0))

def curvRowCb (s0 : Enclosure) (j : ℕ) : Enclosure :=
  let (ell, _, db, _, Eb) := envParams hSmall hSmall (tFreq j)
  (((db.mul db).mul ell)).mul (expEnc (Eb.neg.mul s0))

def dotMAbs (row : List Enclosure) : Enclosure :=
  (mAbsCols.map (dotCol row)).foldl encMax (ofInt 0)

def valL (s0 : Enclosure) : Enclosure :=
  let rowA := (List.range 16).map fun j => curvRowA s0 j
  let rowB := (List.range 16).map fun j => curvRowB s0 j
  (dotMAbs rowA |>.add (dotMAbs rowB)).mul (ofRat 1 2 (by decide))

def valC (s0 : Enclosure) : Enclosure :=
  let rowCb := (List.range 16).map fun j => curvRowCb s0 j
  (dotCol rowCb vAbsCol).mul (ofRat 1 2 (by decide))

def tStarEnc : Enclosure := ofRat 5 6 (by decide)

def valT (s0 : Enclosure) : Enclosure :=
  let (_, da56, _, _, _) := envParams hSmall hSmall tStarEnc
  -- The transformed envelope has its maximum at zero frequency for s₀ = 0.
  let tStar := if s0.hi = 0 then ofInt 0 else tStarEnc
  let (ellT, _, dbT, _, EbT) := envParams hSmall hSmall tStar
  let term := ((dbT.mul dbT).mul ellT).mul (expEnc (EbT.neg.mul s0))
  (ofInt 60).mul (da56.mul da56 |>.add term)

def curvAt (s0 lL cL tL : Enclosure) : Bool :=
  decide ((valL s0).hi < lL.lo ∧
    (valC s0).hi < cL.lo ∧
    (valT s0).hi < tL.lo)

def curvStepsZip : List (Enclosure × Enclosure × Enclosure × Enclosure) :=
  (List.range 5).map fun i =>
    (sPts.getD i (ofInt 0), lLim.getD i (ofInt 0), cLim.getD i (ofInt 0), tLim.getD i (ofInt 0))

def curvOk : Bool :=
  curvStepsZip.all fun (s0, lL, cL, tL) => curvAt s0 lL cL tL

set_option maxHeartbeats 0 in
theorem curv_ok : curvOk = true := by
  native_decide

end Hyperu.Minorant