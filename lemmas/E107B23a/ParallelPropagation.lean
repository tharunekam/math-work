import Std

/-!
A bit of a literal's mask records a unit deduction under one starting assignment.
The same sequence of clause applications can be evaluated for many assignments.
-/
namespace E107.ParallelPropagation

abbrev Masks := Array Nat
abbrev Rows := Array (Array Nat)

def lookup (m : Masks) (l : Nat) : Nat := m[l]?.getD 0

def Sound (P : Nat → Prop) (i : Nat) (m : Masks) : Prop :=
  ∀ l, (lookup m l).testBit i = true → P l

def blockers (m : Masks) (pivot window : Nat) : List Nat → Nat
  | [] => window
  | l :: tail =>
    if l = pivot then blockers m pivot window tail
    else lookup m (l ^^^ 1) &&& blockers m pivot window tail

private theorem blocker_bit {m : Masks} {pivot window i l : Nat}
    (xs : List Nat) (mem : l ∈ xs) (ne : l ≠ pivot)
    (bit : (blockers m pivot window xs).testBit i = true) :
    (lookup m (l ^^^ 1)).testBit i = true := by
  induction xs with
  | nil => simp at mem
  | cons a tail ih =>
    by_cases e : a = pivot
    · subst a
      exact ih ((List.mem_cons.mp mem).resolve_left ne) (by simpa [blockers] using bit)
    · simp only [blockers, if_neg e, Nat.testBit_and, Bool.and_eq_true] at bit
      rcases List.mem_cons.mp mem with eq | ht
      · simpa [eq] using bit.1
      · exact ih ht bit.2

def write (m : Masks) (pivot bits : Nat) : Masks :=
  m.setIfInBounds pivot (lookup m pivot ||| bits)

private theorem sound_write {P : Nat → Prop} {i pivot bits : Nat} {m : Masks}
    (hm : Sound P i m) (hp : bits.testBit i = true → P pivot) :
    Sound P i (write m pivot bits) := by
  intro l hl
  by_cases h : pivot < m.size
  · simp only [write, Array.setIfInBounds, dif_pos h] at hl
    by_cases e : pivot = l
    · subst l
      simp [lookup, h, Nat.testBit_or] at hl
      exact hl.elim (fun b => hm pivot (by simpa [lookup, h] using b)) hp
    · apply hm l
      simpa [lookup, Array.getElem?_set, e] using hl
  · apply hm l
    simpa [write, Array.setIfInBounds, h] using hl

def step (db : Rows) (window : Nat) (m : Masks) (instruction : Nat × Nat) : Masks :=
  match db[instruction.1]? with
  | none => m
  | some row =>
    let pivot := row[instruction.2]?.getD 0
    write m pivot (blockers m pivot window row.toList)

theorem sound_step {P : Nat → Prop} (opposite : ∀ l, P l → P (l ^^^ 1) → False)
    {db : Rows} (valid : ∀ row ∈ db, ∃ l ∈ row, P l)
    {window i : Nat} {m : Masks} (hm : Sound P i m) (instruction : Nat × Nat) :
    Sound P i (step db window m instruction) := by
  unfold step
  split
  · exact hm
  next row h =>
    apply sound_write hm
    intro bit
    obtain ⟨l, hl, yes⟩ := valid row (Array.mem_of_getElem? h)
    by_cases e : l = row[instruction.2]?.getD 0
    · simpa [← e] using yes
    · exact False.elim (opposite l yes (hm _ (blocker_bit row.toList (by simpa using hl) e bit)))

def replay (db : Rows) (window : Nat) (m : Masks) (schedule : List (Nat × Nat)) : Masks :=
  schedule.foldl (step db window) m

theorem sound_replay {P : Nat → Prop} (opposite : ∀ l, P l → P (l ^^^ 1) → False)
    {db : Rows} (valid : ∀ row ∈ db, ∃ l ∈ row, P l)
    {window i : Nat} {m : Masks} (hm : Sound P i m) (schedule : List (Nat × Nat)) :
    Sound P i (replay db window m schedule) := by
  induction schedule generalizing m with
  | nil => exact hm
  | cons s ss ih => exact ih (sound_step opposite valid hm s)

theorem conflict {P : Nat → Prop} (opposite : ∀ l, P l → P (l ^^^ 1) → False)
    {i : Nat} {m : Masks} (hm : Sound P i m) (l : Nat)
    (hit : ((lookup m l) &&& (lookup m (l ^^^ 1))).testBit i = true) : False := by
  simp only [Nat.testBit_and, Bool.and_eq_true] at hit
  exact opposite l (hm l hit.1) (hm _ hit.2)

/-- The even code represents a positive literal and the odd code its negation. -/
def Literal (v : Nat → Bool) (l : Nat) : Prop := v (l / 2) = decide (l % 2 = 0)

theorem opposite_literal (v : Nat → Bool) (l : Nat) :
    Literal v l → Literal v (l ^^^ 1) → False := by
  unfold Literal
  have div : (l ^^^ 1) / 2 = l / 2 := by simp [Nat.xor_div_two]
  have parity := Nat.xor_mod_two_eq_one (a := l) (b := 1)
  simp only [Nat.reduceMod, iff_true] at parity
  rw [div]
  have upper := Nat.mod_lt (l ^^^ 1) (by decide : 0 < 2)
  have lower := Nat.mod_lt l (by decide : 0 < 2)
  by_cases h : l % 2 = 0
  · have e : (l ^^^ 1) % 2 ≠ 0 := by omega
    simp [h, e]
  · have e : (l ^^^ 1) % 2 = 0 := by omega
    simp [h, e]

theorem refute_lane {v : Nat → Bool} {db : Rows} {i window : Nat} {m : Masks}
    (valid : ∀ row ∈ db, ∃ l ∈ row, Literal v l)
    (initial : Sound (Literal v) i m) (steps : List (Nat × Nat)) (l : Nat)
    (hit : let result := replay db window m steps
           ((lookup result l) &&& (lookup result (l ^^^ 1))).testBit i = true) : False :=
  conflict (opposite_literal v) (sound_replay (opposite_literal v) valid initial steps) l hit

end E107.ParallelPropagation
