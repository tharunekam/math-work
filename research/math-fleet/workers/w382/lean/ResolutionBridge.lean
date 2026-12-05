import AnnotatedRows
import Resolution

namespace Erdos142Interval90.Resolution

open Std.Sat

def code (l : Nat × Bool) : Nat := 2*l.1 + if l.2 then 1 else 0

private theorem live_literal (v : Valuation) (c : CNF.Clause Nat)
    (h : c.eval v = true) : ∃ l ∈ c, v l.1 = l.2 := by
  induction c with
  | nil => simp at h
  | cons a xs ih =>
    by_cases yes : v a.1 = a.2
    · exact ⟨a, List.mem_cons_self, yes⟩
    · have tail : CNF.Clause.eval v xs = true := by simpa [CNF.Clause.eval_cons, yes] using h
      obtain ⟨l, mem, value⟩ := ih tail
      exact ⟨l, List.mem_cons_of_mem _ mem, value⟩

theorem encode_clause_sat (v : Valuation) (c : CNF.Clause Nat) (h : c.eval v = true) :
    Sat v (encode (c.map code)) := by
  obtain ⟨⟨i,b⟩, member, value⟩ := live_literal v c h
  refine encode_sat v (List.mem_map.mpr ⟨(i,b),member,rfl⟩) ?_
  have coord : code (i,b) / 2 = i := by cases b <;> simp [code] <;> omega
  have sign : decide (code (i,b) % 2 = 1) = b := by cases b <;> simp [code, Nat.add_mod]
  rw [coord, sign]
  exact value

def fromFormula (f : CNF Nat) (i : Nat) : Clause :=
  encode (((f.clauses[i]?).getD []).map code)

/-- A replay ending in the empty signed clause refutes every valuation of the
original formula. Each input is fetched directly from its original clause array. -/
theorem unsat_of_replay (f : CNF Nat) (parents : Nat → List Nat) (k j : Nat)
    (done : lookup f.clauses.size (fromFormula f)
      (build f.clauses.size (fromFormula f) parents k) j = (0,0)) : f.Unsat := by
  intro v
  cases hv : f.eval v with
  | false => rfl
  | true =>
    exfalso
    apply contradiction (v := v) _ done
    intro i hi
    have hit := Array.all_eq_true.mp hv i hi
    simpa [fromFormula, hi] using encode_clause_sat v f.clauses[i] hit

#print axioms unsat_of_replay
end Erdos142Interval90.Resolution
