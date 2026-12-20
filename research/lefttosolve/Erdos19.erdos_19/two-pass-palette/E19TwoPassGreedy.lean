import E19FastPacked
import Init.Data.List.Perm

namespace E19TwoPassGreedy

/-- The uncolored value is 12. The domain lists the available labels in its low twelve bits. -/
structure Slot where
  mask : Nat
  domain : Nat
  free : Nat
  color : Nat

def countBits : Nat → Nat → Nat
  | 0,_ => 0
  | fuel+1,m => if m == 0 then 0 else 1 + countBits fuel (m &&& (m-1))

def initial (m : Nat) : Slot :=
  let d := 4095 ^^^ (m &&& 4095)
  ⟨m,d,countBits 12 d,12⟩

/-- Ties use the first row in the list. -/
def pick : List Slot → Option Slot
  | [] => none
  | s :: rest =>
    let other := pick rest
    if s.color != 12 then other else
      match other with
      | none => some s
      | some t => if s.free ≤ t.free then some s else some t

def mark (chosen : Slot) (c : Nat) (s : Slot) : Slot :=
  if s.mask == chosen.mask then {s with color := c}
  else if s.color == 12 && (s.mask &&& chosen.mask) != 0 && s.domain.testBit c then
    {s with domain := s.domain ^^^ (2^c), free := s.free-1}
  else s

def fill (priority : List Nat) : Nat → List Slot → Option (List Slot)
  | 0,slots => some slots
  | fuel+1,slots =>
    match pick slots with
    | none => some slots
    | some chosen =>
      match priority.find? chosen.domain.testBit with
      | none => none
      | some c => fill priority fuel (slots.map (mark chosen c))

def word (slots : List Slot) : Nat :=
  ((slots.map Slot.color) ++ List.range 12).foldr (fun c rest => c + 16*rest) 0

private def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

private theorem insertSorted_perm (x : Nat) : ∀ xs, (x :: xs).Perm (insertSorted x xs)
  | [] => .refl _
  | y :: ys => by
    unfold insertSorted
    split
    · exact .refl _
    · exact (List.Perm.swap y x ys).trans ((insertSorted_perm x ys).cons y)

def ordered : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (ordered xs)

theorem ordered_perm : ∀ (rows : List Nat), rows.Perm (ordered rows)
  | [] => .refl _
  | x :: xs => ((ordered_perm xs).cons x).trans (insertSorted_perm x (ordered xs))

def generate (large : List Nat) : Option Nat :=
  let full := E19Packed.keys large
  let ordinary := (full.take (full.length-12)).map initial
  let first := List.range 12
  match fill first ordinary.length ordinary with
  | some slots => some (word slots)
  | none => (fill (first.map fun i => (7*i)%12) ordinary.length ordinary).map word

/-- Verify the generated digits against the original, independently sound palette predicate. -/
def accepts (rows : List Nat) : Bool :=
  let large := ordered rows
  match generate large with
  | some c => E19Packed.Fast.quick 12 (large,c)
  | none => false

private theorem scan_mono {lo hi : Nat} (le : lo ≤ hi) (xs : List E19Packed.Fast.Row) (used : Nat → Nat)
    (ok : E19Packed.Fast.scan lo xs used = true) : E19Packed.Fast.scan hi xs used = true := by
  induction xs generalizing used with
  | nil => rfl
  | cons a xs ih =>
    have allFacts : a.2 < lo ∧ (used a.2 &&& a.1) = 0 ∧
        E19Packed.Fast.scan lo xs (E19Packed.Fast.mark used a) = true := by
      simpa only [E19Packed.Fast.scan,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using ok
    simp only [E19Packed.Fast.scan,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc]
    exact ⟨Nat.lt_of_lt_of_le allFacts.1 le,allFacts.2.1,ih _ allFacts.2.2⟩

theorem sound {rows : List Nat} (checked : accepts rows = true) :
    ∃ c, rows.Perm (ordered rows) ∧ E19Packed.good 12 (ordered rows,c) = true ∧
      E19Packed.good 13 (ordered rows,c) = true := by
  cases generated : generate (ordered rows) with
  | none => simp [accepts,generated] at checked
  | some c =>
    have twelve : E19Packed.Fast.quick 12 (ordered rows,c) = true := by
      simpa only [accepts,generated] using checked
    have thirteen : E19Packed.Fast.quick 13 (ordered rows,c) = true :=
      scan_mono (by decide : 12 ≤ 13) _ _ twelve
    exact ⟨c,ordered_perm rows,E19Packed.Fast.quick_sound _ _ twelve,
      E19Packed.Fast.quick_sound _ _ thirteen⟩

end E19TwoPassGreedy
#print axioms E19TwoPassGreedy.sound
