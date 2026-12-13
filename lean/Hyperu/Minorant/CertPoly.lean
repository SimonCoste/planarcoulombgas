module

public import Hyperu.Minorant.CertCurv

@[expose] public section

/-!
# Polytope enclosure for `α ≥ 1` (Lemma~\ref{lem:cert}, block 2).
-/

open Hyperu.Minorant.Enclosure

namespace Hyperu.Minorant

def wStar : Enclosure := ofRat 61 10000 (by decide)

def deltaStar : Enclosure := ofRat 18 100000 (by decide)

def uStar : Enclosure := ofRat 48 100000 (by decide)

def pStar : Enclosure := ofRat 3 10000000 (by decide)

def zMaxEnc : Enclosure :=
  divOr (ofInt 1) (piTight.mul ((divOr (ofInt 1) bEnc).sub hSmall))

def zCritEnc : Enclosure :=
  (encSqrt ((ofInt 1).add ((ofInt 2).mul zEnc))).sub (ofInt 1)

def deltaMaxEnc : Enclosure :=
  (zEnc.sub zCritEnc).mul (expEnc (divOr (ofInt (-2)) zCritEnc))

def polytopeOk : Bool :=
  decide (zMaxEnc.hi < zEnc.lo ∧
    (expEnc (divOr (ofInt (-2)) zEnc)).hi < wStar.lo ∧
    (expEnc (divOr (ofInt (-3)) zEnc)).hi < uStar.lo ∧
    (expEnc (divOr (ofInt (-6)) zEnc)).hi < pStar.lo ∧
    deltaMaxEnc.hi < (ofRat 15 100000 (by decide)).lo ∧
    (ofRat 15 100000 (by decide)).hi < deltaStar.lo)

set_option maxHeartbeats 0 in
theorem polytope_ok : polytopeOk = true := by
  decide +kernel

end Hyperu.Minorant