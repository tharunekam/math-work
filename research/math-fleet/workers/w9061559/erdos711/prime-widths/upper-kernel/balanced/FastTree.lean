prelude
import HallDag

namespace PrimeWidth.FastTree

open PrimeWidth.Hall

abbrev Cell := Nat × Nat

/-- The search path is only a hint; a successful search always returns a stored pair. -/
inductive Tree where
  | empty
  | node (left : Tree) (key : Cell) (right : Tree)

def Tree.cells : Tree → List Cell
  | .empty => []
  | .node lo key hi => lo.cells ++ key :: hi.cells

def Tree.check (x : Cell) : Tree → Bool
  | .empty => false
  | .node lo key hi =>
    if x=key then true else if x.2<key.2 ∨ (x.2=key.2 ∧ x.1<key.1) then lo.check x else hi.check x

theorem check_sound (x : Cell) (t : Tree) (found : t.check x = true) : x ∈ t.cells := by
  induction t with
  | empty => simp [Tree.check] at found
  | node lo k hi ihlo ihhi =>
    by_cases same : x=k
    · subst x
      simp [Tree.cells]
    by_cases lt : x.2<k.2 ∨ (x.2=k.2 ∧ x.1<k.1)
    · have h : lo.check x = true := by simpa [Tree.check,same,lt] using found
      exact List.mem_append.mpr (Or.inl (ihlo h))
    · have h : hi.check x = true := by simpa [Tree.check,same,lt] using found
      exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ (ihhi h)))

def ack (size : Nat → Nat) (target left : Nat) (next : Tree) (need bits : Nat) :=
  decide (target≤size bits ∨ left<need) || next.check (need,bits)

private theorem ack_sound {size : Nat → Nat} {target left : Nat} {next : Tree} {need bits : Nat}
    (listed : List Cell)
    (ids : next.cells = listed) (ok : ack size target left next need bits = true) :
    acknowledged size target left listed need bits = true := by
  simp only [ack,Bool.or_eq_true_iff,decide_eq_true_eq] at ok
  simp only [acknowledged,decide_eq_true_eq]
  rcases ok with (done|short)|included
  · exact Or.inl done
  · exact Or.inr (Or.inl short)
  · exact Or.inr (Or.inr (ids ▸ check_sound _ _ included))

def cell (join : Nat → Nat → Nat) (size : Nat → Nat) (target left : Nat)
    (row : List Nat) (next : Tree) (c : Cell) : Bool :=
  if target≤size c.2 then true else if left+1<c.1 then true else match c.1 with
  | 0 => false
  | k+1 => ack size target left next (k+1) c.2 &&
      row.all (fun x => ack size target left next k (join c.2 x))

theorem cell_sound (join : Nat → Nat → Nat) (size : Nat → Nat) (target left : Nat)
    (row : List Nat) (next : Tree) (listed : List Cell) (ids : next.cells = listed)
    (c : Cell) (valid : cell join size target left row next c = true) :
    checkedCell join size target left row listed c = true := by
  obtain ⟨need,bits⟩ := c
  by_cases enough : target ≤ size bits
  · simp [checkedCell,enough]
  by_cases short : left+1<need
  · simp [checkedCell,enough,short]
  cases need with
  | zero => simp [cell,enough,short] at valid
  | succ k =>
    simp only [cell,if_neg enough,if_neg short,Bool.and_eq_true] at valid
    simp only [checkedCell,if_neg enough,if_neg short,Bool.and_eq_true]
    exact ⟨ack_sound listed ids valid.1,
      List.all_eq_true.mpr (fun x hx => ack_sound listed ids (List.all_eq_true.mp valid.2 x hx))⟩

#print axioms cell_sound

end PrimeWidth.FastTree
