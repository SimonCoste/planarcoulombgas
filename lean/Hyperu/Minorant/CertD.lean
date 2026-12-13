module

public import Hyperu.Minorant.CertQ

@[expose] public section

open Hyperu.Minorant Hyperu.Minorant.Enclosure

/-!
# Cotangent enclosure for `D_0`.
-/

def d0Diffs : List ℕ := [1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]


def cot1 : Enclosure :=
  let hlo : 0 ≤ (quarterAngle 1 4 2).lo := by decide +kernel
  let hpos : 0 < (sinCosPi36 1 4 2 4 hlo).sinEnc.lo := by decide +kernel
  ((sinCosPi36 1 4 2 4 hlo).cosEnc).div
    ((sinCosPi36 1 4 2 4 hlo).sinEnc) (Or.inl hpos)


def cot3 : Enclosure :=
  let hlo : 0 ≤ (quarterAngle 3 4 2).lo := by decide +kernel
  let hpos : 0 < (sinCosPi36 3 4 2 4 hlo).sinEnc.lo := by decide +kernel
  ((sinCosPi36 3 4 2 4 hlo).cosEnc).div
    ((sinCosPi36 3 4 2 4 hlo).sinEnc) (Or.inl hpos)


def cot4 : Enclosure :=
  let hlo : 0 ≤ (quarterAngle 4 4 2).lo := by decide +kernel
  let hpos : 0 < (sinCosPi36 4 4 2 4 hlo).sinEnc.lo := by decide +kernel
  ((sinCosPi36 4 4 2 4 hlo).cosEnc).div
    ((sinCosPi36 4 4 2 4 hlo).sinEnc) (Or.inl hpos)


def cot7 : Enclosure :=
  let hlo : 0 ≤ (quarterAngle 7 4 2).lo := by decide +kernel
  let hpos : 0 < (sinCosPi36 7 4 2 4 hlo).sinEnc.lo := by decide +kernel
  ((sinCosPi36 7 4 2 4 hlo).cosEnc).div
    ((sinCosPi36 7 4 2 4 hlo).sinEnc) (Or.inl hpos)


def cot9 : Enclosure :=
  let hlo : 0 ≤ (quarterAngle 9 4 2).lo := by decide +kernel
  let hpos : 0 < (sinCosPi36 9 4 2 4 hlo).sinEnc.lo := by decide +kernel
  ((sinCosPi36 9 4 2 4 hlo).cosEnc).div
    ((sinCosPi36 9 4 2 4 hlo).sinEnc) (Or.inl hpos)


def cot12 : Enclosure :=
  let hlo : 0 ≤ (quarterAngle 12 4 2).lo := by decide +kernel
  let hpos : 0 < (sinCosPi36 12 4 2 4 hlo).sinEnc.lo := by decide +kernel
  ((sinCosPi36 12 4 2 4 hlo).cosEnc).div
    ((sinCosPi36 12 4 2 4 hlo).sinEnc) (Or.inl hpos)


def cot13 : Enclosure :=
  let hlo : 0 ≤ (quarterAngle 13 4 2).lo := by decide +kernel
  let hpos : 0 < (sinCosPi36 13 4 2 4 hlo).sinEnc.lo := by decide +kernel
  ((sinCosPi36 13 4 2 4 hlo).cosEnc).div
    ((sinCosPi36 13 4 2 4 hlo).sinEnc) (Or.inl hpos)


def cot16 : Enclosure :=
  let hlo : 0 ≤ (quarterAngle 16 4 2).lo := by decide +kernel
  let hpos : 0 < (sinCosPi36 16 4 2 4 hlo).sinEnc.lo := by decide +kernel
  ((sinCosPi36 16 4 2 4 hlo).cosEnc).div
    ((sinCosPi36 16 4 2 4 hlo).sinEnc) (Or.inl hpos)


def cot19 : Enclosure :=
  let hlo : 0 ≤ (quarterAngle 19 4 2).lo := by decide +kernel
  let hpos : 0 < (sinCosPi36 19 4 2 4 hlo).sinEnc.lo := by decide +kernel
  ((sinCosPi36 19 4 2 4 hlo).cosEnc).div
    ((sinCosPi36 19 4 2 4 hlo).sinEnc) (Or.inl hpos)


def cot21 : Enclosure :=
  let hlo : 0 ≤ (quarterAngle 21 4 2).lo := by decide +kernel
  let hpos : 0 < (sinCosPi36 21 4 2 4 hlo).sinEnc.lo := by decide +kernel
  ((sinCosPi36 21 4 2 4 hlo).cosEnc).div
    ((sinCosPi36 21 4 2 4 hlo).sinEnc) (Or.inl hpos)


def cot25 : Enclosure :=
  let hlo : 0 ≤ (quarterAngle 25 4 2).lo := by decide +kernel
  let hpos : 0 < (sinCosPi36 25 4 2 4 hlo).sinEnc.lo := by decide +kernel
  ((sinCosPi36 25 4 2 4 hlo).cosEnc).div
    ((sinCosPi36 25 4 2 4 hlo).sinEnc) (Or.inl hpos)


def cot27 : Enclosure :=
  let hlo : 0 ≤ (quarterAngle 27 4 2).lo := by decide +kernel
  let hpos : 0 < (sinCosPi36 27 4 2 4 hlo).sinEnc.lo := by decide +kernel
  ((sinCosPi36 27 4 2 4 hlo).cosEnc).div
    ((sinCosPi36 27 4 2 4 hlo).sinEnc) (Or.inl hpos)


def cot28 : Enclosure :=
  let hlo : 0 ≤ (quarterAngle 28 4 2).lo := by decide +kernel
  let hpos : 0 < (sinCosPi36 28 4 2 4 hlo).sinEnc.lo := by decide +kernel
  ((sinCosPi36 28 4 2 4 hlo).cosEnc).div
    ((sinCosPi36 28 4 2 4 hlo).sinEnc) (Or.inl hpos)


def cot31 : Enclosure :=
  let hlo : 0 ≤ (quarterAngle 31 4 2).lo := by decide +kernel
  let hpos : 0 < (sinCosPi36 31 4 2 4 hlo).sinEnc.lo := by decide +kernel
  ((sinCosPi36 31 4 2 4 hlo).cosEnc).div
    ((sinCosPi36 31 4 2 4 hlo).sinEnc) (Or.inl hpos)

def cotSum0 : Enclosure := (((((((((((((cot1).add cot3).add cot4).add cot7).add cot9).add cot12).add cot13).add cot16).add cot19).add cot21).add cot25).add cot27).add cot28).add cot31

def d0Scale : Enclosure :=
  (piEnclosure 4 2).div (ofInt 18)
    (Or.inl (by simpa [ofInt] using mul_pos (by decide : (0 : ℤ) < 18) scale_pos))

def d0Enc : Enclosure := (d0Scale.mul cotSum0).neg

theorem d0_abs : (d0Scale.mul cotSum0).hi * 100 < 283 * scale := by
  decide +kernel

