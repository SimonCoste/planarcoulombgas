module

public import Hyperu.Minorant.Interval

@[expose] public section

/-!
# Literal-equality helpers for kernel `decide` certificate checking.

These decidable structural equality predicates allow intermediate `Enclosure`
values, lists, and matrices to be proved equal to concrete integer-literal
representations via `decide +kernel`, eliminating exponential recomputation
during kernel reduction.
-/

namespace Hyperu.Minorant.CertLit

open Hyperu.Minorant Enclosure

/-- Build a literal `Enclosure` with kernel-checked `lo ≤ hi`. -/
abbrev mkE (lo hi : ℤ) (h : lo ≤ hi := by decide) : Enclosure := ⟨lo, hi, h⟩

/-- Build a literal `CEnclosure`. -/
abbrev mkC (reLo reHi imLo imHi : ℤ)
    (hre : reLo ≤ reHi := by decide) (him : imLo ≤ imHi := by decide) : CEnclosure :=
  ⟨⟨reLo, reHi, hre⟩, ⟨imLo, imHi, him⟩⟩

def encEqB (a b : Enclosure) : Bool :=
  a.lo == b.lo && a.hi == b.hi

lemma encEqB_eq {a b : Enclosure} (h : encEqB a b = true) : a = b := by
  cases a; cases b
  simp only [encEqB, Bool.and_eq_true, beq_iff_eq] at h
  simp [h.1, h.2]

def cencEqB (a b : CEnclosure) : Bool :=
  encEqB a.re b.re && encEqB a.im b.im

lemma cencEqB_eq {a b : CEnclosure} (h : cencEqB a b = true) : a = b := by
  cases a; cases b
  simp only [cencEqB, Bool.and_eq_true] at h
  simp [encEqB_eq h.1, encEqB_eq h.2]

def listEqB {α : Type} (eqB : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqB x y && listEqB eqB xs ys
  | _, _ => false

lemma listEqB_eq {α : Type} {eqB : α → α → Bool}
    (heq : ∀ {x y}, eqB x y = true → x = y) :
    ∀ {xs ys : List α}, listEqB eqB xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [listEqB, Bool.and_eq_true] at h
      rw [heq h.1, listEqB_eq heq h.2]
  | [], _ :: _, h => by simp [listEqB] at h
  | _ :: _, [], h => by simp [listEqB] at h

abbrev encListEqB : List Enclosure → List Enclosure → Bool := listEqB encEqB
abbrev cencListEqB : List CEnclosure → List CEnclosure → Bool := listEqB cencEqB
abbrev matEqB : List (List Enclosure) → List (List Enclosure) → Bool := listEqB encListEqB
abbrev cmatEqB : List (List CEnclosure) → List (List CEnclosure) → Bool := listEqB cencListEqB

lemma encListEqB_eq {xs ys : List Enclosure} (h : encListEqB xs ys = true) : xs = ys :=
  listEqB_eq encEqB_eq h

lemma cencListEqB_eq {xs ys : List CEnclosure} (h : cencListEqB xs ys = true) : xs = ys :=
  listEqB_eq cencEqB_eq h

lemma matEqB_eq {xs ys : List (List Enclosure)} (h : matEqB xs ys = true) : xs = ys :=
  listEqB_eq encListEqB_eq h

lemma cmatEqB_eq {xs ys : List (List CEnclosure)} (h : cmatEqB xs ys = true) : xs = ys :=
  listEqB_eq cencListEqB_eq h

def qdEntryEqB (a b : ℕ × Enclosure × Enclosure) : Bool :=
  a.1 == b.1 && encEqB a.2.1 b.2.1 && encEqB a.2.2 b.2.2

lemma qdEntryEqB_eq {a b : ℕ × Enclosure × Enclosure} (h : qdEntryEqB a b = true) : a = b := by
  rcases a with ⟨n1, q1, d1⟩
  rcases b with ⟨n2, q2, d2⟩
  simp only [qdEntryEqB, Bool.and_eq_true, beq_iff_eq] at h
  simp [h.1.1, encEqB_eq h.1.2, encEqB_eq h.2]

abbrev qdsEqB : List (ℕ × Enclosure × Enclosure) → List (ℕ × Enclosure × Enclosure) → Bool :=
  listEqB qdEntryEqB

lemma qdsEqB_eq {xs ys : List (ℕ × Enclosure × Enclosure)} (h : qdsEqB xs ys = true) : xs = ys :=
  listEqB_eq qdEntryEqB_eq h

end Hyperu.Minorant.CertLit
