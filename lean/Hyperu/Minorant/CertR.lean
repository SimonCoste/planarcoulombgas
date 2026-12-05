import Hyperu.Minorant.CertQD
import Hyperu.Minorant.TransEval

/-!
# The wave-jet matrix and its resolvent.

`R` is the `20 × 20` matrix of finite columns in the block decomposition of the
node system. Gauss–Jordan elimination with outward interval arithmetic produces
enclosures of `(I - R)⁻¹` and `(I + R)⁻¹`, and the column-sum norms of those
enclosures lie under `16.16` and `3.89`.
-/

open Hyperu.Minorant.Enclosure

namespace Hyperu.Minorant

def zipIdx {α : Type} (xs : List α) : List (ℕ × α) :=
  (List.range xs.length).zip xs

def fNodes : List ℕ := [1, 3, 4, 7, 9, 12, 13, 16, 19, 21]

def lNodes : List ℕ := 0 :: fNodes

def sqrt3Enc : Enclosure :=
  (ofInt 3).sqrt (by simpa [ofInt] using (mul_pos (by decide : (0 : ℤ) < 3) scale_pos).le)

def bEnc : Enclosure := sqrt3Enc.mul (ofRat 1 2 (by decide))

def bConst : Enclosure := ofRat 4 3 (by decide)

def hSmall : Enclosure := ofRat 17 50 (by decide)

def hLarge : Enclosure := ofRat 27 50 (by decide)

def bFold (j : ℕ) : Enclosure := if j = 0 then ofInt 1 else ofInt 2

def tFreq (j : ℕ) : Enclosure := ofRat (j : ℤ) 18 (by decide)

/-- One complex exponential `exp(x + i y)`. -/
def cexp (z : CEnclosure) : CEnclosure :=
  let e := expEnc z.re
  let sc := cosSinAny z.im
  (⟨sc.cosEnc, sc.sinEnc⟩ : CEnclosure).smul e

/-- The two atomic columns at one node, each of length 16. -/
def slotColumns (pi : Enclosure) (cs : List CEnclosure) (kappa : Enclosure) (n j : ℕ) :
    CEnclosure × CEnclosure :=
  let rec accum (fuel ell : ℕ) (sc sd : CEnclosure) : CEnclosure × CEnclosure :=
    match fuel with
    | 0 => (sc, sd)
    | fuel + 1 =>
      if ell ≥ 16 then (sc, sd) else
        let term := (cs.getD ell zeroC).mul (phase (2 * (ell - j) * n))
        accum fuel (ell + 1)
          (sc.add (term.smul (ofInt (ell - j : ℤ))))
          (sd.add term)
  let bf := bFold j
  let (sc, sd) := accum 16 (j + 1) zeroC zeroC
  let mc := sc.smul (((ofInt (-4)).mul (kappa.mul kappa)).mul bf)
  let inner := (cs.getD j zeroC).add (sd.smul (ofInt 2))
  let md := (⟨inner.im.neg, inner.re⟩ : CEnclosure).smul (kappa.mul bf)
  (mc, md)

def nodeColumns (pi : Enclosure) (cs : List CEnclosure) (kappa : Enclosure) (n : ℕ) :
    List CEnclosure × List CEnclosure :=
  let slots := (List.range 16).map (slotColumns pi cs kappa n)
  (slots.map Prod.fst, slots.map Prod.snd)

def allColumns (pi : Enclosure) (cs : List CEnclosure) (kappa : Enclosure) :
    List (List CEnclosure) :=
  lNodes.foldl (fun acc n =>
    let cols := nodeColumns pi cs kappa n
    acc ++ [cols.1, cols.2]) []

def vColumn (cs : List CEnclosure) : List CEnclosure :=
  (List.range 16).map fun j => (cs.getD j zeroC).smul (bFold j)

/-- One row-pair of `R_{k,v}(n)` applied to a column. -/
def applyColumn (pi : Enclosure) (dInv qInv : Enclosure) (n : ℕ) (k v : Enclosure)
    (col : List CEnclosure) : Enclosure × Enclosure :=
  let stepped := (List.range 16).foldl (fun (rc, rd) j =>
    let t := tFreq j
    let denom := (k.mul k).add (t.mul t)
    let Xk := divOr bConst denom
    let lam : CEnclosure := ⟨divOr k (bEnc.mul denom), divOr t (bEnc.mul denom)⟩
    let zetaRe := (t.mul Xk).neg
    let zetaIm := (k.mul Xk).sub v
    let phase := cexp ⟨((pi.mul zetaIm).mul (ofInt (n : ℤ))).neg,
      (pi.mul zetaRe).mul (ofInt (n : ℤ))⟩
    let base := (lam.mul phase).mul (col.getD j zeroC)
    let fac : CEnclosure := ⟨dInv.add (pi.mul zetaIm), (pi.mul zetaRe).neg⟩
    (rc.sub base.re, rd.add (fac.mul base).re)) (ofInt 0, ofInt 0)
  (stepped.1.mul qInv, stepped.2.mul qInv)

def lookupQD (qds : List (ℕ × Enclosure × Enclosure)) (n : ℕ) : Enclosure × Enclosure :=
  match qds.find? (fun p => p.1 = n) with
  | some p => (p.2.1, p.2.2)
  | none => (ofInt 1, ofInt 0)

/-- The twenty rows of `R`. -/
def matrixR (pi : Enclosure) (qds : List (ℕ × Enclosure × Enclosure))
    (cols : List (List CEnclosure)) : List (List Enclosure) :=
  fNodes.foldl (fun acc n =>
    let qd := lookupQD qds n
    let qInv := divOr (ofInt 1) qd.1
    let rows := cols.foldl (fun (rc, rd) col =>
      let e := applyColumn pi qd.2 qInv n hLarge hLarge col
      (rc ++ [e.1], rd ++ [e.2])) ([], [])
    acc ++ [rows.1, rows.2]) []

/-- `I + sign · R`. -/
def shiftIdentity (sign : ℤ) (rows : List (List Enclosure)) : List (List Enclosure) :=
  (zipIdx rows).map fun (i, row) =>
    (zipIdx row).map fun (j, x) =>
      let diag := if i = j then ofInt 1 else ofInt 0
      diag.add ((ofInt sign).mul x)

def scaleTail (invP : Enclosure) (k : ℕ) (row : List Enclosure) : List Enclosure :=
  (zipIdx row).map fun (j, x) => if j < k then x else x.mul invP

def clearRow (k : ℕ) (pivRow row : List Enclosure) : List Enclosure :=
  let fac := row.getD k (ofInt 0)
  (zipIdx row).map fun (j, x) => if j < k then x else x.sub (fac.mul (pivRow.getD j (ofInt 0)))

def gjStep (k : ℕ) (a : List (List Enclosure)) : List (List Enclosure) :=
  let pivRow := scaleTail (divOr (ofInt 1) ((a.getD k []).getD k (ofInt 0))) k (a.getD k [])
  (zipIdx a).map fun (i, row) => if i = k then pivRow else clearRow k pivRow row

def gjAll (n : ℕ) (a : List (List Enclosure)) : List (List Enclosure) :=
  let rec go (k : ℕ) (a : List (List Enclosure)) : List (List Enclosure) :=
    match k with
    | 0 => a
    | k + 1 => go k (gjStep (n - (k + 1)) a)
  go n a

def inverseBlock (a : List (List Enclosure)) : List (List Enclosure) :=
  let n := a.length
  let aug := a.mapIdx fun i row =>
    row ++ (List.range n).map fun j => if i = j then ofInt 1 else ofInt 0
  (gjAll n aug).map fun row => row.drop n

def columnNorm (rows : List (List Enclosure)) : Enclosure :=
  let n := rows.length
  (List.range n).foldl (fun best j =>
    let s := rows.foldl (fun acc row => acc.add (row.getD j (ofInt 0)).abs) (ofInt 0)
    if best.hi < s.hi then s else best) (ofInt 0)

def dotAcc (ys : ℕ → Enclosure) (acc : Enclosure) (k : ℕ) : List Enclosure → Enclosure
  | [] => acc
  | x :: xs => dotAcc ys (acc.add (x.mul (ys k))) (k + 1) xs

def matMul (a b : List (List Enclosure)) : List (List Enclosure) :=
  let cols := (b.getD 0 []).length
  a.map fun row =>
    (List.range cols).map fun j =>
      dotAcc (fun k => (b.getD k []).getD j (ofInt 0)) (ofInt 0) 0 row

def setAt {α : Type} (xs : List α) (i : ℕ) (a : α) : List α :=
  (zipIdx xs).map fun (k, x) => if k = i then a else x

def setMat (rows : List (List Enclosure)) (i j : ℕ) (a : Enclosure) : List (List Enclosure) :=
  setAt rows i (setAt (rows.getD i []) j a)

def zeros (r c : ℕ) : List (List Enclosure) :=
  (List.range r).map fun _ => (List.range c).map fun _ => ofInt 0

/-- The twenty-by-three block of fixed columns. -/
def matrixR0 (pi : Enclosure) (qds : List (ℕ × Enclosure × Enclosure))
    (fixed : List (List CEnclosure)) (vcol : List CEnclosure) : List (List Enclosure) :=
  let specs : List (List CEnclosure × Enclosure) :=
    [(fixed.getD 0 [], hLarge), (fixed.getD 1 [], hLarge), (vcol, hSmall)]
  fNodes.foldl (fun acc n =>
    let qd := lookupQD qds n
    let qInv := divOr (ofInt 1) qd.1
    let rows := specs.foldl (fun (rc, rd) spec =>
      let e := applyColumn pi qd.2 qInv n spec.2 hLarge spec.1
      (rc ++ [e.1], rd ++ [e.2])) ([], [])
    acc ++ [rows.1, rows.2]) []

def yfBlock (pi : Enclosure) (qds : List (ℕ × Enclosure × Enclosure)) : List (List Enclosure) :=
  let q1 := (lookupQD qds 1).1
  let eta := ofRat 1 5 (by decide)
  [(0, 1), (1, 3), (2, 4), (3, 7)].foldl (fun mat (pos, n) =>
    let qd := lookupQD qds n
    let fac := (divOr q1 qd.1).mul
      (expEnc ((pi.mul eta).mul (ofInt (n : ℤ))))
    let mat := setMat mat (2 * pos) (2 * pos) fac
    let mat := setMat mat (2 * pos + 1) (2 * pos)
      (fac.mul ((pi.mul eta).sub qd.2))
    setMat mat (2 * pos + 1) (2 * pos + 1) fac.neg) (zeros 20 8)

def gammaRow (c1 : Enclosure) : List Enclosure :=
  setAt ((List.range 8).map fun _ => ofInt 0) 1 c1

def gamma1 : List (List Enclosure) :=
  [gammaRow (ofRat 11 25 (by decide)),
    (List.range 8).map fun _ => ofInt 0,
    gammaRow (ofRat (-3) 500 (by decide))]

def gamma2 : List (List Enclosure) :=
  [gammaRow (ofRat 11 25 (by decide)),
    (List.range 8).map fun _ => ofInt 0,
    gammaRow (ofRat 3 500 (by decide))]

def entrywise (op : Enclosure → Enclosure → Enclosure)
    (a b : List (List Enclosure)) : List (List Enclosure) :=
  (zipIdx a).map fun (i, rowA) =>
    (zipIdx rowA).map fun (j, x) => op x ((b.getD i []).getD j (ofInt 0))

def matAdd (a b : List (List Enclosure)) : List (List Enclosure) :=
  entrywise Enclosure.add a b

def matSub (a b : List (List Enclosure)) : List (List Enclosure) :=
  entrywise Enclosure.sub a b

def half (a : List (List Enclosure)) : List (List Enclosure) :=
  a.map fun row => row.map fun x => x.mul (ofRat 1 2 (by decide))

def fullA (g rows : List (List Enclosure)) : List (List Enclosure) :=
  [g.getD 0 [], g.getD 1 []] ++ rows ++ [g.getD 2 []]

def abNorm (rows : List (List Enclosure)) : Enclosure :=
  let z : Enclosure := ofRat 391 1000 (by decide)
  let tail : List Enclosure :=
    [ofRat 24 10000 (by decide), ofRat 61 10000 (by decide),
      z.mul (ofRat 48 100000 (by decide)), ofRat 48 100000 (by decide),
      ofRat 3 10000000 (by decide), ofRat 3 10000000 (by decide)]
  let colSum (j : ℕ) : Enclosure :=
    rows.foldl (fun acc row => acc.add (row.getD j (ofInt 0)).abs) (ofInt 0)
  let colSumZ : Enclosure :=
    rows.foldl (fun acc row =>
      acc.add ((row.getD 1 (ofInt 0)).add (z.mul (row.getD 0 (ofInt 0)))).abs) (ofInt 0)
  let base := if (colSum 1).hi < colSumZ.hi then colSumZ else colSum 1
  (zipIdx tail).foldl (fun acc (k, bnd) =>
    acc.add ((colSum (k + 2)).mul bnd)) base

/-- Largest absolute deviation of a product from the identity, on the scale `10^60`. -/
def identityGap (p : List (List Enclosure)) : Int :=
  (zipIdx p).foldl (fun best (i, row) =>
    (zipIdx row).foldl (fun best (j, x) =>
      let gap := if i = j then (x.sub (ofInt 1)).abs.hi else x.abs.hi
      max best gap) best) 0

/-- The two shifted matrices and the two Gauss–Jordan blocks. -/
structure ResolventPack where
  minusA : List (List Enclosure)
  plusA : List (List Enclosure)
  minusB : List (List Enclosure)
  plusB : List (List Enclosure)

def resolventPack : ResolventPack :=
  let pi := piEnclosure 30 8
  let cs := coeffList
  let kappa := pi.div (ofInt 36)
    (Or.inl (by simpa [ofInt] using mul_pos (by decide : (0 : ℤ) < 36) scale_pos))
  let qds := nodesI.map fun n => (n, qAt pi cs n, dAt pi cs n)
  let r := matrixR pi qds ((allColumns pi cs kappa).drop 2)
  let minusA := shiftIdentity (-1) r
  let plusA := shiftIdentity 1 r
  { minusA, plusA, minusB := inverseBlock minusA, plusB := inverseBlock plusA }

/-- Column-sum norms of the two resolvents, then the two identity gaps. -/
def resolventNorms : Int × Int × Int × Int :=
  let p := resolventPack
  ( (columnNorm p.minusB).hi, (columnNorm p.plusB).hi
  , identityGap (matMul p.minusA p.minusB), identityGap (matMul p.plusA p.plusB) )

/-- Upper endpoints of `sup ‖A₁ e‖` and `sup ‖A₂ e‖`. -/
def blockNorms : Int × Int :=
  let pi := piEnclosure 30 8
  let cs := coeffList
  let kappa := pi.div (ofInt 36)
    (Or.inl (by simpa [ofInt] using mul_pos (by decide : (0 : ℤ) < 36) scale_pos))
  let qds := nodesI.map fun n => (n, qAt pi cs n, dAt pi cs n)
  let cols := allColumns pi cs kappa
  let r := matrixR pi qds (cols.drop 2)
  let r0 := matrixR0 pi qds (cols.take 2) (vColumn cs)
  let minusB := inverseBlock (shiftIdentity (-1) r)
  let plusB := inverseBlock (shiftIdentity 1 r)
  let yf := yfBlock pi qds
  let gp := matAdd gamma2 gamma1
  let gm := matSub gamma2 gamma1
  let up := matMul minusB (matAdd yf (matMul r0 gp))
  let um := matMul plusB (matAdd yf (matMul r0 gm))
  let a1 := fullA gamma1 (half (matAdd up um))
  let a2 := fullA gamma2 (half (matSub up um))
  ((abNorm a1).hi, (abNorm a2).hi)

set_option maxHeartbeats 0 in
theorem resolvent_norms_lt :
    resolventNorms.1 * 100 < 1616 * scale ∧ resolventNorms.2.1 * 100 < 389 * scale ∧
      resolventNorms.2.2.1 * 20 < scale ∧ resolventNorms.2.2.2 * 20 < scale := by
  native_decide

set_option maxHeartbeats 0 in
theorem block_norms_lt :
    blockNorms.1 * 100 < 258 * scale ∧ blockNorms.2 * 100 < 280 * scale := by
  native_decide

set_option maxHeartbeats 0 in
theorem resolvent_slack :
    resolventNorms.1 * 100 < 1616 * (scale - 20 * resolventNorms.2.2.1) ∧
      resolventNorms.2.1 * 100 < 389 * (scale - 20 * resolventNorms.2.2.2) := by
  native_decide

theorem resolventMinus_lt : (resolventNorms.1 : ℝ) / scale < (1616 : ℝ) / 100 := by
  have h := resolvent_norms_lt.1
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  rw [div_lt_div_iff₀ hs (by norm_num : (0 : ℝ) < 100)]
  exact_mod_cast h

theorem resolventPlus_lt : (resolventNorms.2.1 : ℝ) / scale < (389 : ℝ) / 100 := by
  have h := resolvent_norms_lt.2.1
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  rw [div_lt_div_iff₀ hs (by norm_num : (0 : ℝ) < 100)]
  exact_mod_cast h

theorem blockOne_lt : (blockNorms.1 : ℝ) / scale < (258 : ℝ) / 100 := by
  have h := block_norms_lt.1
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  rw [div_lt_div_iff₀ hs (by norm_num : (0 : ℝ) < 100)]
  exact_mod_cast h

theorem blockTwo_lt : (blockNorms.2 : ℝ) / scale < (280 : ℝ) / 100 := by
  have h := block_norms_lt.2
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  rw [div_lt_div_iff₀ hs (by norm_num : (0 : ℝ) < 100)]
  exact_mod_cast h

/-- The `23 × 8` interpolation matrices `A₁` and `A₂` from Proposition~\ref{prop:infinite}. -/
def interpolationMatrices : List (List Enclosure) × List (List Enclosure) :=
  let pi := piEnclosure 30 8
  let cs := coeffList
  let kappa := pi.div (ofInt 36)
    (Or.inl (by simpa [ofInt] using mul_pos (by decide : (0 : ℤ) < 36) scale_pos))
  let qds := nodesI.map fun n => (n, qAt pi cs n, dAt pi cs n)
  let cols := allColumns pi cs kappa
  let r := matrixR pi qds (cols.drop 2)
  let r0 := matrixR0 pi qds (cols.take 2) (vColumn cs)
  let minusB := inverseBlock (shiftIdentity (-1) r)
  let plusB := inverseBlock (shiftIdentity 1 r)
  let yf := yfBlock pi qds
  let gp := matAdd gamma2 gamma1
  let gm := matSub gamma2 gamma1
  let up := matMul minusB (matAdd yf (matMul r0 gp))
  let um := matMul plusB (matAdd yf (matMul r0 gm))
  (fullA gamma1 (half (matAdd up um)), fullA gamma2 (half (matSub up um)))

def a1Matrix : List (List Enclosure) := interpolationMatrices.1

def a2Matrix : List (List Enclosure) := interpolationMatrices.2

end Hyperu.Minorant
