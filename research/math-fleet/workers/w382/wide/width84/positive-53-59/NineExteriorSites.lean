import Sparse33Logic

namespace Erdos142Interval90.NineExteriorSites
open Erdos142Interval90.SparseMidpoint (Free Known extend_known)

/-- Bits 0, 2, 4, 5, 84, 85, 86, 88, and 89. -/
def seed : Nat := 1063854721260873673741434933
def withOne : Nat := seed ||| 2^1
def off53 : Nat := 154742504910672534362390538
def off55 : Nat := 154742504910672534362390536

def Missing (s : Nat → Bool) (w : Nat) : Prop :=
  ∀ i < 90, w.testBit i = true → s i = false

/-- Two adjacent four-term progressions force the two common negative literals inside the twelve exterior sites. -/
theorem forced {s : Nat → Bool} (free : Free s 90) (known : Known s 90 seed) :
    s 3 = false ∧ s 87 = false := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro bad
    exact free 2 1 (by decide) (by decide) (known 2 (by decide)).2 bad
      (known 4 (by decide)).2 (known 5 (by decide)).2
  · apply Bool.eq_false_iff.mpr
    intro bad
    exact free 84 1 (by decide) (by decide) (known 84 (by decide)).2
      (known 85 (by decide)).2 (known 86 (by decide)).2 bad

/-- Every admissible board omits these five sites, including three outside the exterior blocks. -/
theorem forced_five {s : Nat → Bool} (free : Free s 90) (known : Known s 90 seed) :
    s 3 = false ∧ s 6 = false ∧ s 82 = false ∧ s 83 = false ∧ s 87 = false := by
  obtain ⟨off3,off87⟩ := forced free known
  refine ⟨off3, ?_, ?_, ?_, off87⟩
  · apply Bool.eq_false_iff.mpr
    intro present
    exact free 0 2 (by decide) (by decide) (known 0 (by decide)).2
      (known 2 (by decide)).2 (known 4 (by decide)).2 present
  · apply Bool.eq_false_iff.mpr
    intro present
    exact free 82 2 (by decide) (by decide) present (known 84 (by decide)).2
      (known 86 (by decide)).2 (known 88 (by decide)).2
  · apply Bool.eq_false_iff.mpr
    intro present
    exact free 83 1 (by decide) (by decide) present (known 84 (by decide)).2
      (known 85 (by decide)).2 (known 86 (by decide)).2

/-- The status of site 1 selects exactly one six-bit exterior on each end. -/
theorem split {s : Nat → Bool} (free : Free s 90) (known : Known s 90 seed) :
    (Known s 90 seed ∧ Missing s off53) ∨ (Known s 90 withOne ∧ Missing s off55) := by
  obtain ⟨off3,off87⟩ := forced free known
  have small : ∀ i : Fin 90, off53.testBit i.val = true → i.val = 1 ∨ i.val = 3 ∨ i.val = 87 := by decide +kernel
  have large : ∀ i : Fin 90, off55.testBit i.val = true → i.val = 3 ∨ i.val = 87 := by decide +kernel
  cases one : s 1 with
  | false =>
    left
    refine ⟨known, ?_⟩
    intro i hi bit
    obtain a | b | c := small ⟨i,hi⟩ bit
    · simpa only [a] using one
    · simpa only [b] using off3
    · simpa only [c] using off87
  | true =>
    right
    refine ⟨extend_known known (by decide : 1 < 90) one, ?_⟩
    intro i hi bit
    obtain a | b := large ⟨i,hi⟩ bit
    · simpa only [a] using off3
    · simpa only [b] using off87

theorem incompatible {s : Nat → Bool} (off : Missing s off53) (known : Known s 90 withOne) : False :=
  Bool.noConfusion ((off 1 (by decide) (by decide)).symm.trans (known 1 (by decide)).2)

/-- A property holds on the nine-site family exactly when it holds on both complete exteriors. -/
theorem all_iff (P : (Nat → Bool) → Prop) :
    (∀ s, Free s 90 → Known s 90 seed → P s) ↔
    ((∀ s, Free s 90 → Known s 90 seed → Missing s off53 → P s) ∧
     (∀ s, Free s 90 → Known s 90 withOne → Missing s off55 → P s)) := by
  constructor
  · intro h
    refine ⟨fun s free known _ => h s free known, ?_⟩
    intro s free known _
    apply h s free
    intro i bit
    apply known i
    rw [withOne,Nat.testBit_or,Bool.or_eq_true]
    exact Or.inl bit
  · rintro ⟨first, second⟩ s free known
    rcases split free known with ⟨present,absent⟩ | ⟨present,absent⟩
    · exact first s free present absent
    · exact second s free present absent

end Erdos142Interval90.NineExteriorSites
