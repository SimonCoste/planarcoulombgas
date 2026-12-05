import Hyperu.Minorant.CertPoly
import Hyperu.Minorant.CertJet
import Hyperu.Minorant.TrigEnc

/-!
# Taylor remainders and Bernstein sign rows (Lemma~\ref{lem:cert}(4)-(5)).
-/

open Hyperu.Minorant.Enclosure

namespace Hyperu.Minorant

def fact23 : Enclosure := ofInt (Nat.factorial 23)

def inv24 : Enclosure := ofRat 1 24 (by decide)

def halfC : CEnclosure := ⟨ofRat 1 2 (by decide), ofInt 0⟩

def waveData (k v t : Enclosure) : CEnclosure × CEnclosure :=
  let denom := (k.mul k).add (t.mul t)
  let Xk := divOr bConst denom
  let lam := ⟨divOr k (bEnc.mul denom), divOr t (bEnc.mul denom)⟩
  let zeta := ⟨(t.mul Xk).neg, (k.mul Xk).sub v⟩
  (lam, zeta)

def waveSpec (k : Enclosure) (j : ℕ) : CEnclosure × CEnclosure × CEnclosure :=
  let (lam, zeta) := waveData k hSmall (tFreq j)
  let wa := ⟨piTight.neg.mul (k.sub hSmall), piTight.mul (tFreq j)⟩
  let wb := ⟨piTight.neg.mul zeta.im, piTight.mul zeta.re⟩
  (wa, wb, lam)

def specsH : List (CEnclosure × CEnclosure × CEnclosure) :=
  (List.range 16).map fun j => waveSpec hLarge j

def specsHh : List (CEnclosure × CEnclosure × CEnclosure) :=
  (List.range 16).map fun j => waveSpec hSmall j

def mColsC : List (List CEnclosure) :=
  allColumns piTight coeffList certKappa

def spectralSlot (cols : List (List CEnclosure)) (aRows : List (List Enclosure)) (j cIdx : ℕ) : CEnclosure :=
  (List.range cols.length).foldl (fun acc kIdx =>
    acc.add (((cols.getD kIdx []).getD j zeroC).smul ((aRows.getD kIdx []).getD cIdx (ofInt 0))))
    zeroC

def spectralC (cols : List (List CEnclosure)) (aRows : List (List Enclosure)) : List (List CEnclosure) :=
  (List.range 16).map fun j =>
    (List.range 8).map fun cIdx => spectralSlot cols aRows j cIdx

def spectralRe (cols : List (List CEnclosure)) (aRows : List (List Enclosure)) : List (List Enclosure) :=
  (spectralC cols aRows).map fun row => row.map (·.re)

def sa1M : List (List CEnclosure) := spectralC mColsC (a1Matrix.take 22)
def sa2M : List (List CEnclosure) := spectralC mColsC (a2Matrix.take 22)
def sa1V : List (List CEnclosure) := spectralC [vColumn coeffList] [a1Matrix.getD 22 []]
def sa2V : List (List CEnclosure) := spectralC [vColumn coeffList] [a2Matrix.getD 22 []]

def powRows0 : List (List Enclosure) :=
  (List.range 21).map fun _ => (List.range 8).map fun _ => ofInt 0

def addAt (xs : List Enclosure) (i : ℕ) (x : Enclosure) : List Enclosure :=
  (List.range (max xs.length 8)).map fun k =>
    if k = i then (xs.getD k (ofInt 0)).add x else xs.getD k (ofInt 0)

def setRow (rows : List (List Enclosure)) (r : ℕ) (row : List Enclosure) : List (List Enclosure) :=
  setAt rows r row

def invStepDen : List Enclosure :=
  [ ofRat 1 3 (by decide), ofRat 1 4 (by decide), ofRat 1 5 (by decide), ofRat 1 6 (by decide)
  , ofRat 1 7 (by decide), ofRat 1 8 (by decide), ofRat 1 9 (by decide), ofRat 1 10 (by decide)
  , ofRat 1 11 (by decide), ofRat 1 12 (by decide), ofRat 1 13 (by decide), ofRat 1 14 (by decide)
  , ofRat 1 15 (by decide), ofRat 1 16 (by decide), ofRat 1 17 (by decide), ofRat 1 18 (by decide)
  , ofRat 1 19 (by decide), ofRat 1 20 (by decide), ofRat 1 21 (by decide), ofRat 1 22 (by decide) ]

def atRow (rows : List (List Enclosure)) (r col : ℕ) (x : Enclosure) : List (List Enclosure) :=
  setRow rows r (addAt (rows.getD r (List.replicate 8 (ofInt 0))) col x)

def contribSlot (j : ℕ) (sa1 sa2 : List (List CEnclosure)) (aR bR : CEnclosure)
    (r : ℕ) (t1 t2 : List (List Enclosure)) : List (List Enclosure) × List (List Enclosure) :=
  (List.range 8).foldl (fun (acc1, acc2) col =>
    let c1 := (sa1.getD j []).getD col zeroC
    let c2 := (sa2.getD j []).getD col zeroC
    let term1 := (aR.mul c1).add (bR.mul c2)
    let term2 := (aR.mul c2).add (bR.mul c1)
    (atRow acc1 r col term1.re, atRow acc2 r col term2.re)) (t1, t2)

def contribJ (m : ℕ) (y : Enclosure) (j : ℕ) (wa wb lam : CEnclosure)
    (sa1 sa2 : List (List CEnclosure)) (t1 t2 : List (List Enclosure)) : List (List Enclosure) × List (List Enclosure) :=
  let a0 := ((wa.mul wa).mul (cexp (wa.smul (ofInt (m : ℤ))))).mul halfC
  let b0 := (((wb.mul wb).mul (cexp (wb.smul (ofInt (m : ℤ))))).mul lam).mul halfC
  let (_, _, t1f, t2f) :=
    (List.range 21).foldl (fun (aR, bR, t1, t2) r =>
      let (t1', t2') := contribSlot j sa1 sa2 aR bR r t1 t2
      let (aR', bR') :=
        if r < 20 then
          let den := invStepDen.getD r (ofRat 1 3 (by decide))
          (aR.mul (wa.smul (y.mul den)), bR.mul (wb.smul (y.mul den)))
        else (aR, bR)
      (aR', bR', t1', t2')) (a0, b0, t1, t2)
  (t1f, t2f)

def addSpecBundle (m : ℕ) (y : Enclosure)
    (specs : List (CEnclosure × CEnclosure × CEnclosure))
    (sa1 sa2 : List (List CEnclosure)) (t1 t2 : List (List Enclosure)) : List (List Enclosure) × List (List Enclosure) :=
  (List.range 16).foldl (fun (t1, t2) j =>
    let (wa, wb, lam) := specs.getD j (zeroC, zeroC, zeroC)
    contribJ m y j wa wb lam sa1 sa2 t1 t2) (t1, t2)

def buildT1T2 (m : ℕ) (y : Enclosure) : List (List Enclosure) × List (List Enclosure) :=
  let (t1, t2) := addSpecBundle m y specsH sa1M sa2M powRows0 powRows0
  addSpecBundle m y specsHh sa1V sa2V t1 t2

def polyMinOnE (row : List Enclosure) : Enclosure :=
  let b0 := row.getD 0 (ofInt 0)
  let c0 := row.getD 1 (ofInt 0)
  let l0 := row.getD 2 (ofInt 0)
  let d0 := row.getD 3 (ofInt 0)
  let k0 := row.getD 4 (ofInt 0)
  let j0 := row.getD 5 (ofInt 0)
  let n0 := row.getD 6 (ofInt 0)
  let r0 := row.getD 7 (ofInt 0)
  let uTerm := ((ofInt 0).minWith j0).minWith (j0.add (zEnc.mul k0))
  c0
    |>.add (zEnc.mul (b0.minWith (ofInt 0)))
    |>.add (wStar.mul ((d0.add (zEnc.mul l0)).minWith (ofInt 0)))
    |>.add (deltaStar.mul ((l0.neg).minWith (ofInt 0)))
    |>.add (uStar.mul uTerm)
    |>.add (pStar.mul ((n0.minWith (ofInt 0)).add (r0.minWith (ofInt 0))))

def bernCoeff (i r deg : ℕ) : Enclosure :=
  let d := Nat.choose deg r
  if hd : 0 < d then
    ofRat (Nat.choose i r) d (by exact_mod_cast hd)
  else ofInt 0

def ratComb (powerRows : List (List Enclosure)) (i deg : ℕ) : List Enclosure :=
  (List.range 8).map fun col =>
    (List.range (i + 1)).foldl (fun acc r =>
      acc.add (((powerRows.getD r []).getD col (ofInt 0)).mul (bernCoeff i r deg))) (ofInt 0)

def bernsteinMinE (powerRows : List (List Enclosure)) (deg : ℕ) : Enclosure :=
  (List.range (deg + 1)).foldl (fun bmin i =>
    bmin.minWith (polyMinOnE (ratComb powerRows i deg))) (ofInt (10 ^ 9))

def eMyTerms (k : Enclosure) (yAbs : Enclosure) (m : ℕ) (j : ℕ) : Enclosure × Enclosure :=
  let (ell, da, db, Ea, Eb) := envParams k hSmall (tFreq j)
  let ya := yAbs.mul da
  let yb := yAbs.mul db
  let pA := mulPow ya 21
  let pB := mulPow yb 21
  let denomA := (ofInt 1).sub (ya.mul inv24)
  let denomB := (ofInt 1).sub (yb.mul inv24)
  let numA := ((da.mul da).mul pA).mul (expNeg (Ea.mul (ofInt (m : ℤ))))
  let numB := (((db.mul db).mul ell).mul pB).mul (expNeg (Eb.mul (ofInt (m : ℤ))))
  let ga := divOr numA (fact23.mul denomA)
  let gb := divOr numB (fact23.mul denomB)
  (ga, gb)

def eMyRow (k : Enclosure) (yAbs : Enclosure) (m : ℕ) (j : ℕ) : Enclosure :=
  let (ga, gb) := eMyTerms k yAbs m j
  ga.add gb

def eMy (k : Enclosure) (yAbs : Enclosure) (m : ℕ) (sAbs : List (List Enclosure)) : Enclosure :=
  let rows := (List.range 16).map fun j => eMyTerms k yAbs m j
  let maxCol (row : List Enclosure) :=
    sAbs.foldl (fun best col => encMax best (dotCol row col)) (ofInt 0)
  -- The direct and transformed waves have independent coefficient lists.
  (maxCol (rows.map Prod.fst)).add (maxCol (rows.map Prod.snd))

def taylorLim (m : ℕ) : Enclosure :=
  if m = 1 then ofRat 161 100000 (by decide) else ofRat 75 10000000 (by decide)

def trem (m : ℕ) (y : Enclosure) : Enclosure :=
  let yAbs := y.abs
  (ofInt 3).mul (eMy hLarge yAbs m mAbsCols) |>.add
    ((ofRat 6 1000 (by decide)).mul (eMy hSmall yAbs m [vAbsCol]))

def taylorDenomsOk (k y : Enclosure) : Bool :=
  (List.range 16).all fun j =>
    let (_, da, db, _, _) := envParams k hSmall (tFreq j)
    decide (0 < ((ofInt 1).sub ((y.abs.mul da).mul inv24)).lo ∧
      0 < ((ofInt 1).sub ((y.abs.mul db).mul inv24)).lo)

def taylorOk (m : ℕ) (y : Enclosure) : Bool :=
  decide ((trem m y).hi < (taylorLim m).lo) &&
    (taylorDenomsOk hLarge y && taylorDenomsOk hSmall y)

def ySignZ (y : Enclosure) : ℤ :=
  if 0 < y.lo then 1 else -1

def ordTgt2 (m : ℕ) (sign : ℤ) : Enclosure :=
  match m, sign with
  | 1, -1 => ofRat 174 1000 (by decide)
  | 1, 1 => ofRat 11 1000 (by decide)
  | 3, _ => ofRat 97 100000 (by decide)
  | 4, _ => ofRat 97 100000 (by decide)
  | 7, _ => ofRat 28 10000 (by decide)
  | 9, _ => ofRat 39 10000 (by decide)
  | 12, _ => ofRat 20 10000 (by decide)
  | 13, _ => ofRat 20 10000 (by decide)
  | _, _ => ofInt 0

def ordTgt1 (m : ℕ) (sign : ℤ) : Option Enclosure :=
  match m, sign with
  | 1, -1 => some (ofRat 57 1000 (by decide))
  | 1, 1 => none
  | 3, -1 => some (ofRat 55 100000 (by decide))
  | 3, 1 => some (ofRat 55 100000 (by decide))
  | 4, -1 => some (ofRat 47 100000 (by decide))
  | 4, 1 => some (ofRat 47 100000 (by decide))
  | 7, -1 => some (ofRat 28 10000 (by decide))
  | 7, 1 => some (ofRat 28 10000 (by decide))
  | 9, -1 => some (ofRat 39 10000 (by decide))
  | 9, 1 => some (ofRat 39 10000 (by decide))
  | 12, -1 => some (ofRat 20 10000 (by decide))
  | 12, 1 => some (ofRat 20 10000 (by decide))
  | 13, -1 => some (ofRat 20 10000 (by decide))
  | 13, 1 => some (ofRat 20 10000 (by decide))
  | _, _ => some (ofInt 0)

def negRows (rows : List (List Enclosure)) : List (List Enclosure) :=
  rows.map fun row => row.map Enclosure.neg

def patchNegT1 (m : ℕ) (sign : ℤ) (negT1 : List (List Enclosure)) : List (List Enclosure) :=
  let q1 := qAt piTight coeffList 1
  if m = 1 ∧ sign = -1 then
    setRow negT1 0 (addAt (negT1.getD 0 (List.replicate 8 (ofInt 0))) 1 (divOr q1 ((ofInt 2).mul zEnc)))
  else if m = 3 then
    setRow negT1 0 (addAt (negT1.getD 0 (List.replicate 8 (ofInt 0))) 3 ((ofRat 4 5 (by decide)).mul q1))
  else negT1

def ordinaryOk (m : ℕ) (y : Enclosure) : Bool :=
  let (t1, t2) := buildT1T2 m y
  let sign := ySignZ y
  let ok2 := decide ((bernsteinMinE t2 20).lo > (ordTgt2 m sign).hi)
  let ok1 := match ordTgt1 m sign with
    | none => true
    | some tgt1 =>
      let negT1 := patchNegT1 m sign (negRows t1)
      decide ((bernsteinMinE negT1 20).lo > tgt1.hi)
  ok2 && ok1

def cells : List (ℕ × Enclosure) :=
  [ (1, ofInt (-1)), (1, ofInt 1)
  , (3, ofInt (-1)), (3, ofRat 1 2 (by decide))
  , (4, ofRat (-1) 2 (by decide)), (4, ofRat 3 2 (by decide))
  , (7, ofRat (-3) 2 (by decide)), (7, ofInt 1)
  , (9, ofInt (-1)), (9, ofRat 3 2 (by decide))
  , (12, ofRat (-3) 2 (by decide)), (12, ofRat 1 2 (by decide))
  , (13, ofRat (-1) 2 (by decide)), (13, ofRat 3 2 (by decide)) ]

def taylorCellsOk : Bool :=
  cells.all fun (m, y) => taylorOk m y

def ordinaryCellsOk : Bool :=
  cells.all fun (m, y) => ordinaryOk m y

def pow23zeros : List (List Enclosure) :=
  (List.range 23).map fun _ => (List.range 8).map fun _ => ofInt 0

def addPoly2 (P Q : List (List Enclosure)) : List (List Enclosure) :=
  (List.range 23).map fun r =>
    (List.range 8).map fun col =>
      ((P.getD r (List.replicate 8 (ofInt 0))).getD col (ofInt 0)).add
        ((Q.getD r (List.replicate 8 (ofInt 0))).getD col (ofInt 0))

def addPolys : List (List (List Enclosure)) → List (List Enclosure)
  | [] => pow23zeros
  | P :: Ps => addPoly2 P (addPolys Ps)

def shiftPoly (P : List (List Enclosure)) (sh : ℕ) (mult : Enclosure := ofInt 1) : List (List Enclosure) :=
  (List.range 23).map fun r =>
    if r ≥ sh then
      (List.range 8).map fun col => ((P.getD (r - sh) (List.replicate 8 (ofInt 0))).getD col (ofInt 0)).mul mult
    else List.replicate 8 (ofInt 0)

def constLinPoly (c0 c1 : Enclosure) : List (List Enclosure) :=
  let row0 := addAt (List.replicate 8 (ofInt 0)) 1 c0
  let row1 := addAt (List.replicate 8 (ofInt 0)) 1 c1
  setRow (setRow pow23zeros 0 row0) 1 row1

def mulB0 (P : List (List Enclosure)) : List (List Enclosure) := shiftPoly P 2

def mulB1 (P : List (List Enclosure)) : List (List Enclosure) :=
  addPolys [shiftPoly P 2, shiftPoly P 1 ((ofInt 2).mul zEnc)]

def mulB2 (P : List (List Enclosure)) : List (List Enclosure) :=
  addPolys [ shiftPoly P 2
           , shiftPoly P 1 ((ofInt 4).mul zEnc)
           , shiftPoly P 0 ((ofInt 6).mul (zEnc.mul zEnc)) ]

def aPoly (excT1 : List (List Enclosure)) : List (List Enclosure) :=
  (List.range 23).map fun r =>
    if r ≥ 21 then List.replicate 8 (ofInt 0)
    else
      (List.range 8).map fun col =>
        if col = 0 then ofInt 0
        else ((excT1.getD r (List.replicate 8 (ofInt 0))).getD col (ofInt 0)).neg

def dPoly (excT1 : List (List Enclosure)) : List (List Enclosure) :=
  (List.range 23).map fun r =>
    if r ≥ 21 then List.replicate 8 (ofInt 0)
    else
      (List.range 8).map fun col =>
        if col = 0 then ofInt 0
        else if col = 1 then
          (((excT1.getD r (List.replicate 8 (ofInt 0))).getD col (ofInt 0)).neg).sub
            (zEnc.mul ((excT1.getD r (List.replicate 8 (ofInt 0))).getD 0 (ofInt 0)))
        else ((excT1.getD r (List.replicate 8 (ofInt 0))).getD col (ofInt 0)).neg

def excT1Rows : List (List Enclosure) := (buildT1T2 1 (ofInt 1)).1

def excPoly (idx : ℕ) : List (List Enclosure) :=
  let q1 := qAt piTight coeffList 1
  let inv3 := ofRat 1 3 (by decide)
  let A := aPoly excT1Rows
  let D := dPoly excT1Rows
  match idx with
  | 0 => addPolys [constLinPoly q1 (ofInt 0), shiftPoly A 1]
  | 1 =>
    addPolys [ constLinPoly (q1.mul zEnc) q1
             , shiftPoly (addPolys [mulB1 A, mulB1 A, mulB0 D]) 0 inv3 ]
  | 2 =>
    addPolys [ constLinPoly ((ofInt 2).mul (q1.mul zEnc)) q1
             , shiftPoly (addPolys [mulB2 A, mulB1 D, mulB1 D]) 0 inv3 ]
  | _ => addPolys [constLinPoly ((ofInt 3).mul (q1.mul zEnc)) q1, mulB2 D]

def excTgt (idx : ℕ) : Enclosure :=
  match idx with
  | 0 => ofRat 46 1000 (by decide)
  | 1 => ofRat 56 1000 (by decide)
  | 2 => ofRat 24 1000 (by decide)
  | _ => ofRat 27 1000 (by decide)

def excOk (idx : ℕ) : Bool :=
  decide ((bernsteinMinE (excPoly idx) 22).lo > (excTgt idx).hi)

def exceptionalOk : Bool :=
  (List.range 4).all excOk

def signOk : Bool :=
  taylorCellsOk && ordinaryCellsOk && exceptionalOk

set_option maxHeartbeats 0 in
theorem sign_ok : signOk = true := by
  native_decide

end Hyperu.Minorant