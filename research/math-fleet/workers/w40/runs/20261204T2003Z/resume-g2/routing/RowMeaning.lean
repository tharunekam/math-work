import RouteSound

/-! A four-slot clause, including false padding, supplies the gates for every replicated lane. -/
namespace W40BitRoute

structure Slot where
  key : Nat
  sign : Bool
  deriving DecidableEq

structure Tag where
  key : Nat
  sign : Bool
  lane : Nat
  deriving DecidableEq

structure Four where
  a : Slot
  b : Slot
  c : Slot
  d : Slot

def atomValue (v : Nat → Bool) (i : Nat) : Bool := if i = 0 then false else v i

def literal (v : Nat → Bool) (p : Slot) : Prop := atomValue v p.key = p.sign
def models (v : Nat → Bool) (c : Four) : Prop :=
  literal v c.a ∨ literal v c.b ∨ literal v c.c ∨ literal v c.d

def meaning (v : Nat → Bool) (lane : Nat) (t : Tag) : Prop :=
  t.lane ≠ lane ∨ atomValue v t.key = t.sign

def markSlot (p : Slot) (row : Nat) (positive : Bool) : Tag :=
  ⟨p.key,if positive then p.sign else !p.sign,row⟩

structure RowAt (atPort : Nat → Tag) (base row : Nat) (r : Four) : Prop where
  a0 : atPort base = markSlot r.a row false
  a1 : atPort (base+1) = markSlot r.a row true
  b0 : atPort (base+2) = markSlot r.b row false
  b1 : atPort (base+3) = markSlot r.b row true
  c0 : atPort (base+4) = markSlot r.c row false
  c1 : atPort (base+5) = markSlot r.c row true
  d0 : atPort (base+6) = markSlot r.d row false
  d1 : atPort (base+7) = markSlot r.d row true

theorem truth_iff (v : Nat → Bool) (j : Nat) (s : Slot) :
    meaning v j (markSlot s j true) ↔ literal v s := by simp [meaning,markSlot,literal]

theorem opposite_excludes (v : Nat → Bool) (j : Nat) (s : Slot) :
    meaning v j (markSlot s j false) → ¬ meaning v j (markSlot s j true) := by
  cases hs : s.sign <;> simp [meaning,markSlot,hs]

theorem row_satisfied {atPort : Nat → Tag} {base row : Nat} {r : Four} (p : RowAt atPort base row r)
    (v : Nat → Bool) (h : models v r) : Satisfied (fun i => meaning v row (atPort i)) base := by
  constructor
  · simpa only [p.a1,p.b1,p.c1,p.d1,truth_iff,models] using h
  · simpa only [p.a0,p.a1] using opposite_excludes v row r.a
  · simpa only [p.b0,p.b1] using opposite_excludes v row r.b
  · simpa only [p.c0,p.c1] using opposite_excludes v row r.c
  · simpa only [p.d0,p.d1] using opposite_excludes v row r.d

theorem row_gates {atPort : Nat → Tag} {base row : Nat} {r : Four} (p : RowAt atPort base row r)
    (v : Nat → Bool) (lane : Nat) (h : models v r) : Gates (fun i => meaning v lane (atPort i)) base := by
  by_cases equal : row = lane
  · subst lane
    exact gates_of_model (row_satisfied p v h)
  · constructor
    · intro _ _ _; exact Or.inl (by rw [p.a1]; exact equal)
    · intro _ _ _; exact Or.inl (by rw [p.b1]; exact equal)
    · intro _ _ _; exact Or.inl (by rw [p.c1]; exact equal)
    · intro _ _ _; exact Or.inl (by rw [p.d1]; exact equal)

end W40BitRoute
#print axioms W40BitRoute.row_gates
#print axioms W40BitRoute.row_satisfied
