prelude
import ProjectRowCore
import Init.Data.List.Nat.Range

namespace W138Projection

open W93Rup

noncomputable def covers (source destination : Clause) : Bool :=
  source.all (fun v => destination.contains v)

theorem satisfied_of_covers (p : Nat → Prop) {a b : Clause} (h : covers a b = true)
    (ha : Satisfied p a) : Satisfied p b := by
  obtain ⟨v, hv, hp⟩ := ha
  have incl := List.all_eq_true.mp h v hv
  exact ⟨v, by simpa using incl, hp⟩

/-- A concrete table can store a clause in any literal order. These two finite inclusion
checks transport the claimed consequence and all earlier clauses across the local renaming. -/
theorem global_row_covers
    (db : Nat → Clause) (bound : Nat) (heads variables : Nat → Nat)
    (predecessors : List Clause) (claim : Clause)
    (prior : (List.range predecessors.length).all (fun j =>
      decide (heads j < bound) && covers (db (heads j)) ((predecessors.getD j []).map (relabel variables))) = true)
    (target : covers (claim.map (relabel variables)) (db bound) = true)
    (computation : run (fun j => predecessors.getD j []) flip predecessors.length
      (claim.foldl mark 0) (List.range predecessors.length) = true)
    (p : Nat → Prop) (incompatible : ∀ l, p l → ¬p (flip l))
    (valid : ∀ j, j < bound → Satisfied p (db j)) : Satisfied p (db bound) := by
  let q := fun l => p (relabel variables l)
  have hop (l : Nat) : q l → ¬q (flip l) := by
    dsimp only [q]
    rw [relabel_flip]
    exact incompatible _
  have earlier (j : Nat) (hj : j < predecessors.length) : Satisfied q (predecessors.getD j []) := by
    have visit := List.all_eq_true.mp prior j (List.mem_range.mpr hj)
    have pair := Bool.and_eq_true_iff.mp visit
    apply (satisfied_map p (relabel variables) _).mp
    exact satisfied_of_covers p pair.2 (valid _ (of_decide_eq_true pair.1))
  apply satisfied_of_covers p target
  apply (satisfied_map p (relabel variables) _).mpr
  exact W93Rup.consequence hop earlier claim (List.range predecessors.length) computation

theorem prefix_of_rows (db : Nat → Clause) (a b : Nat) (p : Nat → Prop)
    (base : ∀ j, j < a → Satisfied p (db j))
    (step : ∀ j, a ≤ j → j < b →
      (∀ i, i < j → Satisfied p (db i)) → Satisfied p (db j)) :
    ∀ j, j < b → Satisfied p (db j) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    by_cases before : j < a
    · exact base j before
    · exact step j (by omega) hj (fun i hi => ih i hi (by omega))

end W138Projection

#print axioms W138Projection.satisfied_of_covers
#print axioms W138Projection.global_row_covers
#print axioms W138Projection.prefix_of_rows
