import RowMeaning
import GroupClause

namespace W40BitRoute

def toDense (p : Slot) : Option (Nat × Bool) :=
  match p.key with
  | 0 => none
  | n+1 => some (n,p.sign)

def denseClause (r : Four) :=
  [r.a,r.b,r.c,r.d].filterMap toDense

theorem dense_models (v : Nat → Bool) (r : Four)
    (sat : W40PackedBoard.modelsClause v (denseClause r)) :
    models (fun k => v (k-1)) r := by
  obtain ⟨l,hl,hv⟩ := sat
  obtain ⟨p,hp,heq⟩ := List.mem_filterMap.mp hl
  have satSlot : literal (fun k => v (k-1)) p := by
    obtain ⟨key,sgn⟩ := p
    cases key with
    | zero => simp [toDense] at heq
    | succ n =>
      simp only [toDense,Option.some.injEq] at heq
      subst l
      simpa [literal,atomValue] using hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Or.inl satSlot
  · exact Or.inr (Or.inl satSlot)
  · exact Or.inr (Or.inr (Or.inl satSlot))
  · exact Or.inr (Or.inr (Or.inr satSlot))

theorem refutes_dense (rows : List (Nat × Four))
    (closed : ∀ u, (∀ p ∈ rows, models u p.2) → False) (v : Nat → Bool) :
    ¬ ∀ c ∈ rows.map (fun p => denseClause p.2), W40PackedBoard.modelsClause v c := by
  intro sat
  apply closed (fun k => v (k-1))
  intro p hp
  exact dense_models v _ (sat _ (List.mem_map_of_mem hp))

end W40BitRoute
#print axioms W40BitRoute.refutes_dense
