module

public import Hyperu.Minorant.CertQ

@[expose] public section

open Hyperu.Minorant Hyperu.Minorant.Enclosure

/-!
# The remaining nodal constants.

Each residue uses the same sine-product enclosure as `Q_3`.
-/

def qDiffs_zero : List ℕ := [1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]

theorem qDiffs_zero_ready : ∀ m ∈ qDiffs_zero,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem qDiffs_zero_cmp : (157 : ℤ) * scale < (nodeEnc qDiffs_zero qDiffs_zero_ready).lo * 1000 ∧
    (nodeEnc qDiffs_zero qDiffs_zero_ready).hi < 40 * scale := by
  decide +kernel

theorem minorantQN_zero_range : (157 : ℝ) / 1000 < minorantQN 0 ∧ minorantQN 0 < 40 :=
  minorantQN_in_range qDiffs_zero qDiffs_zero_ready
    (by decide : qDiffs_zero =
      List.map (fun a : ℕ => Int.natAbs (((0 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 0) residueList))
    qDiffs_zero_cmp.1 qDiffs_zero_cmp.2

def qDiffs_one : List ℕ := [1, 2, 3, 6, 8, 11, 12, 15, 18, 20, 24, 26, 27, 30]

theorem qDiffs_one_ready : ∀ m ∈ qDiffs_one,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem qDiffs_one_cmp : (157 : ℤ) * scale < (nodeEnc qDiffs_one qDiffs_one_ready).lo * 1000 ∧
    (nodeEnc qDiffs_one qDiffs_one_ready).hi < 40 * scale := by
  decide +kernel

theorem minorantQN_one_range : (157 : ℝ) / 1000 < minorantQN 1 ∧ minorantQN 1 < 40 :=
  minorantQN_in_range qDiffs_one qDiffs_one_ready
    (by decide : qDiffs_one =
      List.map (fun a : ℕ => Int.natAbs (((1 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 1) residueList))
    qDiffs_one_cmp.1 qDiffs_one_cmp.2

def qDiffs_four : List ℕ := [4, 3, 1, 3, 5, 8, 9, 12, 15, 17, 21, 23, 24, 27]

theorem qDiffs_four_ready : ∀ m ∈ qDiffs_four,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem qDiffs_four_cmp : (157 : ℤ) * scale < (nodeEnc qDiffs_four qDiffs_four_ready).lo * 1000 ∧
    (nodeEnc qDiffs_four qDiffs_four_ready).hi < 40 * scale := by
  decide +kernel

theorem minorantQN_four_range : (157 : ℝ) / 1000 < minorantQN 4 ∧ minorantQN 4 < 40 :=
  minorantQN_in_range qDiffs_four qDiffs_four_ready
    (by decide : qDiffs_four =
      List.map (fun a : ℕ => Int.natAbs (((4 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 4) residueList))
    qDiffs_four_cmp.1 qDiffs_four_cmp.2

def qDiffs_seven : List ℕ := [7, 6, 4, 3, 2, 5, 6, 9, 12, 14, 18, 20, 21, 24]

theorem qDiffs_seven_ready : ∀ m ∈ qDiffs_seven,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem qDiffs_seven_cmp : (157 : ℤ) * scale < (nodeEnc qDiffs_seven qDiffs_seven_ready).lo * 1000 ∧
    (nodeEnc qDiffs_seven qDiffs_seven_ready).hi < 40 * scale := by
  decide +kernel

theorem minorantQN_seven_range : (157 : ℝ) / 1000 < minorantQN 7 ∧ minorantQN 7 < 40 :=
  minorantQN_in_range qDiffs_seven qDiffs_seven_ready
    (by decide : qDiffs_seven =
      List.map (fun a : ℕ => Int.natAbs (((7 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 7) residueList))
    qDiffs_seven_cmp.1 qDiffs_seven_cmp.2

def qDiffs_nine : List ℕ := [9, 8, 6, 5, 2, 3, 4, 7, 10, 12, 16, 18, 19, 22]

theorem qDiffs_nine_ready : ∀ m ∈ qDiffs_nine,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem qDiffs_nine_cmp : (157 : ℤ) * scale < (nodeEnc qDiffs_nine qDiffs_nine_ready).lo * 1000 ∧
    (nodeEnc qDiffs_nine qDiffs_nine_ready).hi < 40 * scale := by
  decide +kernel

theorem minorantQN_nine_range : (157 : ℝ) / 1000 < minorantQN 9 ∧ minorantQN 9 < 40 :=
  minorantQN_in_range qDiffs_nine qDiffs_nine_ready
    (by decide : qDiffs_nine =
      List.map (fun a : ℕ => Int.natAbs (((9 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 9) residueList))
    qDiffs_nine_cmp.1 qDiffs_nine_cmp.2

def qDiffs_twelve : List ℕ := [12, 11, 9, 8, 5, 3, 1, 4, 7, 9, 13, 15, 16, 19]

theorem qDiffs_twelve_ready : ∀ m ∈ qDiffs_twelve,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem qDiffs_twelve_cmp : (157 : ℤ) * scale < (nodeEnc qDiffs_twelve qDiffs_twelve_ready).lo * 1000 ∧
    (nodeEnc qDiffs_twelve qDiffs_twelve_ready).hi < 40 * scale := by
  decide +kernel

theorem minorantQN_twelve_range : (157 : ℝ) / 1000 < minorantQN 12 ∧ minorantQN 12 < 40 :=
  minorantQN_in_range qDiffs_twelve qDiffs_twelve_ready
    (by decide : qDiffs_twelve =
      List.map (fun a : ℕ => Int.natAbs (((12 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 12) residueList))
    qDiffs_twelve_cmp.1 qDiffs_twelve_cmp.2

def qDiffs_thirteen : List ℕ := [13, 12, 10, 9, 6, 4, 1, 3, 6, 8, 12, 14, 15, 18]

theorem qDiffs_thirteen_ready : ∀ m ∈ qDiffs_thirteen,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem qDiffs_thirteen_cmp : (157 : ℤ) * scale < (nodeEnc qDiffs_thirteen qDiffs_thirteen_ready).lo * 1000 ∧
    (nodeEnc qDiffs_thirteen qDiffs_thirteen_ready).hi < 40 * scale := by
  decide +kernel

theorem minorantQN_thirteen_range : (157 : ℝ) / 1000 < minorantQN 13 ∧ minorantQN 13 < 40 :=
  minorantQN_in_range qDiffs_thirteen qDiffs_thirteen_ready
    (by decide : qDiffs_thirteen =
      List.map (fun a : ℕ => Int.natAbs (((13 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 13) residueList))
    qDiffs_thirteen_cmp.1 qDiffs_thirteen_cmp.2

def qDiffs_sixteen : List ℕ := [16, 15, 13, 12, 9, 7, 4, 3, 3, 5, 9, 11, 12, 15]

theorem qDiffs_sixteen_ready : ∀ m ∈ qDiffs_sixteen,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem qDiffs_sixteen_cmp : (157 : ℤ) * scale < (nodeEnc qDiffs_sixteen qDiffs_sixteen_ready).lo * 1000 ∧
    (nodeEnc qDiffs_sixteen qDiffs_sixteen_ready).hi < 40 * scale := by
  decide +kernel

theorem minorantQN_sixteen_range : (157 : ℝ) / 1000 < minorantQN 16 ∧ minorantQN 16 < 40 :=
  minorantQN_in_range qDiffs_sixteen qDiffs_sixteen_ready
    (by decide : qDiffs_sixteen =
      List.map (fun a : ℕ => Int.natAbs (((16 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 16) residueList))
    qDiffs_sixteen_cmp.1 qDiffs_sixteen_cmp.2


theorem qDiffs_sixteen_big : (16 : ℤ) * scale < (nodeEnc qDiffs_sixteen qDiffs_sixteen_ready).lo := by
  decide +kernel

theorem minorantQN_sixteen_gt_sixteen : (16 : ℝ) < minorantQN 16 :=
  minorantQN_gt_of_lo qDiffs_sixteen qDiffs_sixteen_ready
    (by decide : qDiffs_sixteen =
      List.map (fun a : ℕ => Int.natAbs (((16 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 16) residueList))
    qDiffs_sixteen_big

def qDiffs_nineteen : List ℕ := [19, 18, 16, 15, 12, 10, 7, 6, 3, 2, 6, 8, 9, 12]

theorem qDiffs_nineteen_ready : ∀ m ∈ qDiffs_nineteen,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem qDiffs_nineteen_cmp : (157 : ℤ) * scale < (nodeEnc qDiffs_nineteen qDiffs_nineteen_ready).lo * 1000 ∧
    (nodeEnc qDiffs_nineteen qDiffs_nineteen_ready).hi < 40 * scale := by
  decide +kernel

theorem minorantQN_nineteen_range : (157 : ℝ) / 1000 < minorantQN 19 ∧ minorantQN 19 < 40 :=
  minorantQN_in_range qDiffs_nineteen qDiffs_nineteen_ready
    (by decide : qDiffs_nineteen =
      List.map (fun a : ℕ => Int.natAbs (((19 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 19) residueList))
    qDiffs_nineteen_cmp.1 qDiffs_nineteen_cmp.2


theorem qDiffs_nineteen_big : (16 : ℤ) * scale < (nodeEnc qDiffs_nineteen qDiffs_nineteen_ready).lo := by
  decide +kernel

theorem minorantQN_nineteen_gt_sixteen : (16 : ℝ) < minorantQN 19 :=
  minorantQN_gt_of_lo qDiffs_nineteen qDiffs_nineteen_ready
    (by decide : qDiffs_nineteen =
      List.map (fun a : ℕ => Int.natAbs (((19 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 19) residueList))
    qDiffs_nineteen_big

def qDiffs_twentyone : List ℕ := [21, 20, 18, 17, 14, 12, 9, 8, 5, 2, 4, 6, 7, 10]

theorem qDiffs_twentyone_ready : ∀ m ∈ qDiffs_twentyone,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem qDiffs_twentyone_cmp : (157 : ℤ) * scale < (nodeEnc qDiffs_twentyone qDiffs_twentyone_ready).lo * 1000 ∧
    (nodeEnc qDiffs_twentyone qDiffs_twentyone_ready).hi < 40 * scale := by
  decide +kernel

theorem minorantQN_twentyone_range : (157 : ℝ) / 1000 < minorantQN 21 ∧ minorantQN 21 < 40 :=
  minorantQN_in_range qDiffs_twentyone qDiffs_twentyone_ready
    (by decide : qDiffs_twentyone =
      List.map (fun a : ℕ => Int.natAbs (((21 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 21) residueList))
    qDiffs_twentyone_cmp.1 qDiffs_twentyone_cmp.2


theorem qDiffs_twentyone_big : (16 : ℤ) * scale < (nodeEnc qDiffs_twentyone qDiffs_twentyone_ready).lo := by
  decide +kernel

theorem minorantQN_twentyone_gt_sixteen : (16 : ℝ) < minorantQN 21 :=
  minorantQN_gt_of_lo qDiffs_twentyone qDiffs_twentyone_ready
    (by decide : qDiffs_twentyone =
      List.map (fun a : ℕ => Int.natAbs (((21 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 21) residueList))
    qDiffs_twentyone_big

def qDiffs_twentyfive : List ℕ := [25, 24, 22, 21, 18, 16, 13, 12, 9, 6, 4, 2, 3, 6]

theorem qDiffs_twentyfive_ready : ∀ m ∈ qDiffs_twentyfive,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem qDiffs_twentyfive_cmp : (157 : ℤ) * scale < (nodeEnc qDiffs_twentyfive qDiffs_twentyfive_ready).lo * 1000 ∧
    (nodeEnc qDiffs_twentyfive qDiffs_twentyfive_ready).hi < 40 * scale := by
  decide +kernel

theorem minorantQN_twentyfive_range : (157 : ℝ) / 1000 < minorantQN 25 ∧ minorantQN 25 < 40 :=
  minorantQN_in_range qDiffs_twentyfive qDiffs_twentyfive_ready
    (by decide : qDiffs_twentyfive =
      List.map (fun a : ℕ => Int.natAbs (((25 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 25) residueList))
    qDiffs_twentyfive_cmp.1 qDiffs_twentyfive_cmp.2

def qDiffs_twentyseven : List ℕ := [27, 26, 24, 23, 20, 18, 15, 14, 11, 8, 6, 2, 1, 4]

theorem qDiffs_twentyseven_ready : ∀ m ∈ qDiffs_twentyseven,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem qDiffs_twentyseven_cmp : (157 : ℤ) * scale < (nodeEnc qDiffs_twentyseven qDiffs_twentyseven_ready).lo * 1000 ∧
    (nodeEnc qDiffs_twentyseven qDiffs_twentyseven_ready).hi < 40 * scale := by
  decide +kernel

theorem minorantQN_twentyseven_range : (157 : ℝ) / 1000 < minorantQN 27 ∧ minorantQN 27 < 40 :=
  minorantQN_in_range qDiffs_twentyseven qDiffs_twentyseven_ready
    (by decide : qDiffs_twentyseven =
      List.map (fun a : ℕ => Int.natAbs (((27 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 27) residueList))
    qDiffs_twentyseven_cmp.1 qDiffs_twentyseven_cmp.2

def qDiffs_twentyeight : List ℕ := [28, 27, 25, 24, 21, 19, 16, 15, 12, 9, 7, 3, 1, 3]

theorem qDiffs_twentyeight_ready : ∀ m ∈ qDiffs_twentyeight,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem qDiffs_twentyeight_cmp : (157 : ℤ) * scale < (nodeEnc qDiffs_twentyeight qDiffs_twentyeight_ready).lo * 1000 ∧
    (nodeEnc qDiffs_twentyeight qDiffs_twentyeight_ready).hi < 40 * scale := by
  decide +kernel

theorem minorantQN_twentyeight_range : (157 : ℝ) / 1000 < minorantQN 28 ∧ minorantQN 28 < 40 :=
  minorantQN_in_range qDiffs_twentyeight qDiffs_twentyeight_ready
    (by decide : qDiffs_twentyeight =
      List.map (fun a : ℕ => Int.natAbs (((28 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 28) residueList))
    qDiffs_twentyeight_cmp.1 qDiffs_twentyeight_cmp.2

def qDiffs_thirtyone : List ℕ := [31, 30, 28, 27, 24, 22, 19, 18, 15, 12, 10, 6, 4, 3]

theorem qDiffs_thirtyone_ready : ∀ m ∈ qDiffs_thirtyone,
    0 ≤ (quarterAngle m 4 2).lo ∧ (quarterAngle m 4 2).hi * 4 ≤ scale ∧ 0 < m := by
  decide +kernel

theorem qDiffs_thirtyone_cmp : (157 : ℤ) * scale < (nodeEnc qDiffs_thirtyone qDiffs_thirtyone_ready).lo * 1000 ∧
    (nodeEnc qDiffs_thirtyone qDiffs_thirtyone_ready).hi < 40 * scale := by
  decide +kernel

theorem minorantQN_thirtyone_range : (157 : ℝ) / 1000 < minorantQN 31 ∧ minorantQN 31 < 40 :=
  minorantQN_in_range qDiffs_thirtyone qDiffs_thirtyone_ready
    (by decide : qDiffs_thirtyone =
      List.map (fun a : ℕ => Int.natAbs (((31 : ℕ) : ℤ) - (a : ℤ)))
        (List.filter (fun a : ℕ => a ≠ 31) residueList))
    qDiffs_thirtyone_cmp.1 qDiffs_thirtyone_cmp.2

