module

public import Hyperu.Minorant.CertOmitted

@[expose] public section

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

private lemma envParams_hLS (j : ℕ) (hj : j < 16) :
    envParams hLarge hSmall (tFreq j) = envLSLit.getD j envZero := by
  rw [← envLS_eq]; simp [List.getD_eq_getElem?_getD, hj]

private lemma envParams_hSS (j : ℕ) (hj : j < 16) :
    envParams hSmall hSmall (tFreq j) = envSSLit.getD j envZero := by
  rw [← envSS_eq]; simp [List.getD_eq_getElem?_getD, hj]

private def curvRowAFast (s0 : Enclosure) (j : ℕ) : Enclosure :=
  let (_, da, _, Ea, _) := envLSLit.getD j envZero
  (da.mul da).mul (expEnc (Ea.neg.mul s0))

private def curvRowBFast (s0 : Enclosure) (j : ℕ) : Enclosure :=
  let (ell, _, db, _, Eb) := envLSLit.getD j envZero
  (((db.mul db).mul ell)).mul (expEnc (Eb.neg.mul s0))

private def curvRowCbFast (s0 : Enclosure) (j : ℕ) : Enclosure :=
  let (ell, _, db, _, Eb) := envSSLit.getD j envZero
  (((db.mul db).mul ell)).mul (expEnc (Eb.neg.mul s0))

private lemma valL_eq_fast (s0 : Enclosure) :
    valL s0 =
      let rowA := (List.range 16).map fun j => curvRowAFast s0 j
      let rowB := (List.range 16).map fun j => curvRowBFast s0 j
      (((mAbsColsLit.map (dotCol rowA)).foldl encMax (ofInt 0)).add
        ((mAbsColsLit.map (dotCol rowB)).foldl encMax (ofInt 0))).mul (ofRat 1 2 (by decide)) := by
  unfold valL dotMAbs
  rw [mAbsCols_eq]
  have hA : (List.range 16).map (fun j => curvRowA s0 j) = (List.range 16).map (fun j => curvRowAFast s0 j) :=
    List.map_congr_left fun j hj => by
      unfold curvRowA curvRowAFast; rw [envParams_hLS j (List.mem_range.mp hj)]
  have hB : (List.range 16).map (fun j => curvRowB s0 j) = (List.range 16).map (fun j => curvRowBFast s0 j) :=
    List.map_congr_left fun j hj => by
      unfold curvRowB curvRowBFast; rw [envParams_hLS j (List.mem_range.mp hj)]
  rw [hA, hB]

private lemma valC_eq_fast (s0 : Enclosure) :
    valC s0 =
      let rowCb := (List.range 16).map fun j => curvRowCbFast s0 j
      (dotCol rowCb vAbsColLit).mul (ofRat 1 2 (by decide)) := by
  unfold valC
  rw [vAbsCol_eq]
  have hC : (List.range 16).map (fun j => curvRowCb s0 j) = (List.range 16).map (fun j => curvRowCbFast s0 j) :=
    List.map_congr_left fun j hj => by
      unfold curvRowCb curvRowCbFast; rw [envParams_hSS j (List.mem_range.mp hj)]
  rw [hC]

set_option maxHeartbeats 0 in
theorem curv_ok : curvOk = true := by
  unfold curvOk curvStepsZip curvAt valT envParams
  simp only [valL_eq_fast, valC_eq_fast, piTight_eq]
  decide +kernel

end Hyperu.Minorant