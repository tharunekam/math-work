module
prelude
public import Std.Sat.CNF.Basic

@[expose] public section

/-
The statement targets the upstream Lean 4.33.1 standard-library CNF interface.
The seven-clause argument passed an independent Lean 4.37.0-rc2 check using
its verbatim logical definitions. Replay against the exact pinned Std import
and the complete 670-clause instance is pending.
-/

namespace W868.CriticalRUP

open Std.Sat

/-- Seven jointly inconsistent clauses in the degree profile (1,1,2,6).
The names on the hypotheses use one-based DIMACS variable numbers. -/
theorem pilot_core (f : CNF Nat)
    (h14 : [(13,true)] ∈ f.clauses)
    (h11 : [(10,true)] ∈ f.clauses)
    (h22 : [(10,false),(13,false),(21,false)] ∈ f.clauses)
    (h12 : [(11,true)] ∈ f.clauses)
    (h29 : [(11,false),(13,false),(28,false)] ∈ f.clauses)
    (hp : [(21,true),(243,true)] ∈ f.clauses)
    (hn : [(28,true),(243,false)] ∈ f.clauses) : f.Unsat := by
  intro a
  cases h : f.eval a with
  | false => rfl
  | true =>
    exfalso
    have sat : ∀ c ∈ f.clauses, c.eval a = true := Array.all_eq_true'.mp h
    have x14 : a 13 = true := by simpa using sat _ h14
    have x11 : a 10 = true := by simpa using sat _ h11
    have x12 : a 11 = true := by simpa using sat _ h12
    have x22 : a 21 = false := by simpa [x11, x14] using sat _ h22
    have x29 : a 28 = false := by simpa [x12, x14] using sat _ h29
    have x244 : a 243 = true := by simpa [x22] using sat _ hp
    have clash := sat _ hn
    simp [x29, x244] at clash

end W868.CriticalRUP

#print axioms W868.CriticalRUP.pilot_core
