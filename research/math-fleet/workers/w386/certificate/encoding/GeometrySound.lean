import FiniteRules
import BitResolution

namespace W386Geometry
open W386Resolution W40Coloring W40Atoms W40Rules

def addLit (l : Nat) (c : Clause) : Clause :=
  if l % 2 = 1 then ⟨c.pos ||| (1 <<< (l/2)), c.neg⟩
  else ⟨c.pos, c.neg ||| (1 <<< (l/2))⟩

def maskOf (r : List Nat) := r.foldr addLit bottom

theorem sat_add {v : Nat → Prop} {c : Clause} (l : Nat) (hc : Sat v c) : Sat v (addLit l c) := by
  obtain ⟨j,⟨hj,hv⟩ | ⟨hj,hv⟩⟩ := hc
  · refine ⟨j,Or.inl ⟨?_,hv⟩⟩
    by_cases h : l%2=1 <;> simp [addLit,h,Nat.testBit_or,hj]
  · refine ⟨j,Or.inr ⟨?_,hv⟩⟩
    by_cases h : l%2=1 <;> simp [addLit,h,Nat.testBit_or,hj]

theorem sat_of_literal {v : Nat → Prop} {r : List Nat} {l : Nat} (hm : l ∈ r)
    (lit : (l%2=1 ∧ v (l/2)) ∨ (l%2≠1 ∧ ¬v (l/2))) : Sat v (maskOf r) := by
  induction r with
  | nil => simp at hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with h | h
    · subst x
      rcases lit with ⟨eq,hv⟩ | ⟨eq,hv⟩
      · exact ⟨l/2,Or.inl ⟨by simp [maskOf,addLit,eq,Nat.testBit_or,Nat.one_shiftLeft],hv⟩⟩
      · exact ⟨l/2,Or.inr ⟨by simp [maskOf,addLit,eq,Nat.testBit_or,Nat.one_shiftLeft],hv⟩⟩
    · exact sat_add x (ih h)

def translate (atom : Nat → Atom) (l : Nat) : Atom × Bool :=
  (atom (l/2), decide (l%2=1))

def correct (atom : Nat → Atom) (units : List W40Rules.Unit)
    (r : Rule) (ls : List Nat) : Bool :=
  decide (r.Valid units) && decide (r.clause = ls.map (translate atom)) &&
    ls.all (fun l => decide (l/2 < 1040))

theorem primitive {atom : Nat → Atom} {units : List W40Rules.Unit} {r : Rule}
    {ls : List Nat} {g : Coloring} {v : Nat → Prop}
    (agree : ∀ j, j < 1040 → (v j ↔ atomValue g (atom j) = true))
    (hp : Packet g) (hn : ¬ Outcome g) (hu : UnitsHold g units)
    (checked : correct atom units r ls = true) : Sat v (maskOf ls) := by
  have outer := Bool.and_eq_true_iff.mp checked
  have inner := Bool.and_eq_true_iff.mp outer.1
  have hv : r.Valid units := of_decide_eq_true inner.1
  have he : r.clause = ls.map (translate atom) := of_decide_eq_true inner.2
  obtain ⟨e, em, val⟩ := List.any_eq_true.mp (clause_sound hp hn hu hv)
  rw [he] at em
  obtain ⟨l,mem,rfl⟩ := List.mem_map.mp em
  have small : l/2 < 1040 := of_decide_eq_true (List.all_eq_true.mp outer.2 l mem)
  have hval : atomValue g (atom (l/2)) = decide (l%2=1) := by simpa [translate] using val
  apply sat_of_literal mem
  by_cases h : l%2=1
  · exact Or.inl ⟨h,(agree _ small).mpr (by simpa [h] using hval)⟩
  · refine Or.inr ⟨h,fun hl => ?_⟩
    have yes := (agree _ small).mp hl
    simp [h,yes] at hval
end W386Geometry
