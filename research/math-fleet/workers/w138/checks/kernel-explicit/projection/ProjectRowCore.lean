prelude
import CanonicalRup

namespace W138Projection

open W93Rup

def flip (l : Nat) := if l % 2 = 0 then l + 1 else l - 1

def relabel (variables : Nat → Nat) (l : Nat) := 2 * variables (l / 2) + l % 2

theorem relabel_flip (variables : Nat → Nat) (l : Nat) :
    relabel variables (flip l) = flip (relabel variables l) := by
  unfold flip relabel
  by_cases h : l % 2 = 0
  · rw [if_pos h, show (l + 1) / 2 = l / 2 by omega]
    split <;> omega
  · rw [if_neg h, show (l - 1) / 2 = l / 2 by omega]
    split <;> omega

theorem satisfied_map (p : Nat → Prop) (rename : Nat → Nat) (c : Clause) :
    Satisfied p (c.map rename) ↔ Satisfied (fun x => p (rename x)) c := by
  constructor
  · rintro ⟨v,hv,hp⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact ⟨x,hx,hp⟩
  · rintro ⟨x,hx,hp⟩
    exact ⟨rename x,List.mem_map.mpr ⟨x,hx,rfl⟩,hp⟩

/-- Independent checks can rename literals injectively within a single row and number
its antecedents in propagation order. The conclusion concerns the original global row. -/
theorem global_row
    (db : Nat → Clause) (bound : Nat) (head : Nat → Nat)
    (predecessors : List Clause) (claim : Clause) (rename localOpp globalOpp : Nat → Nat)
    (opposite : ∀ x, rename (localOpp x) = globalOpp (rename x))
    (agrees : ∀ j, j < predecessors.length →
      ((predecessors.getD j []).map rename) = db (head j))
    (before : ∀ j, j < predecessors.length → head j < bound)
    (target : claim.map rename = db bound)
    (computation : run (fun j => predecessors.getD j []) localOpp predecessors.length
       (claim.foldl mark 0) (List.range predecessors.length) = true)
    (p : Nat → Prop) (incompatible : ∀ l, p l → ¬p (globalOpp l))
    (valid : ∀ j, j < bound → Satisfied p (db j)) :
    Satisfied p (db bound) := by
  let q := fun l => p (rename l)
  have hop (l : Nat) : q l → ¬q (localOpp l) := by
    dsimp only [q]
    rw [opposite]
    exact incompatible (rename l)
  have earlier (j : Nat) (hj : j < predecessors.length) : Satisfied q (predecessors.getD j []) := by
    apply (satisfied_map p rename _).mp
    rw [agrees j hj]
    exact valid _ (before j hj)
  rw [← target]
  apply (satisfied_map p rename _).mpr
  exact W93Rup.consequence hop earlier claim (List.range predecessors.length) computation

end W138Projection

#print axioms W138Projection.relabel_flip
#print axioms W138Projection.satisfied_map
#print axioms W138Projection.global_row
