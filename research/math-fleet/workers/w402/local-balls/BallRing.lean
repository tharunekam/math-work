import BallLift

/-! Both ends of every edge in a simple cyclic list have distinct, bounded
indices. A forbidden physical cycle therefore supplies a missing matrix edge. -/
namespace W402.BallRing
open SimpleGraph W402.BallNames W402.BallModel

private theorem tail_edge_ne (first a : Nat) (rest : List Nat) (distinct : (a :: rest).Nodup)
    (absent : first ∉ a :: rest) (p : Nat × Nat)
    (member : p ∈ (a :: rest).zip (rest ++ [first])) : p.1 ≠ p.2 := by
  induction rest generalizing a with
  | nil =>
    have equal : p = (a,first) := List.mem_singleton.mp member
    subst p
    intro same
    exact absent (List.mem_cons.mpr (Or.inl same.symm))
  | cons b bs ih =>
    rcases List.mem_cons.mp member with equal | tail
    · subst p
      intro same
      exact (List.nodup_cons.mp distinct).1 (List.mem_cons.mpr (Or.inl same))
    · exact ih b (List.nodup_cons.mp distinct).2
        (fun inside => absent (List.mem_cons_of_mem a inside)) tail

theorem endpoints {vs : List Nat} (long : 2 ≤ vs.length) (distinct : vs.Nodup)
    (p : Nat × Nat) (member : p ∈ ringEdges vs) : p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2 := by
  cases vs with
  | nil => simp at long
  | cons a tail =>
    cases tail with
    | nil => simp at long
    | cons b bs =>
      have valid : (p.1,p.2) ∈ (a :: b :: bs).zip ((b :: bs) ++ [a]) := member
      obtain ⟨left,right⟩ := List.of_mem_zip valid
      have target : p.2 ∈ a :: b :: bs := by
        rcases List.mem_append.mp right with inside | last
        · exact List.mem_cons_of_mem a inside
        · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp last))
      refine ⟨left,target,?_⟩
      rcases List.mem_cons.mp member with equal | later
      · subst p
        intro same
        exact (List.nodup_cons.mp distinct).1 (List.mem_cons.mpr (Or.inl same))
      · exact tail_edge_ne a b bs (List.nodup_cons.mp distinct).2
          (List.nodup_cons.mp distinct).1 p later

theorem missing {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (names : List V)
    (distinctNames : names.Nodup) (fallback : V)
    (forbidden : ∀ n : Nat, n = 4 ∨ n = 8 → ¬ cycleGraph n ⊑ G)
    (cycle_intro : ∀ l : List V, 3 ≤ l.length → l.Nodup → l.IsChain G.Adj →
      (∀ ne : l ≠ [], G.Adj (l.getLast ne) (l.head ne)) → cycleGraph l.length ⊑ G)
    (vs : List Nat) (size : vs.length = 4 ∨ vs.length = 8) (distinct : vs.Nodup)
    (bounded : ∀ v ∈ vs, v < 10) : ∃ p ∈ ringEdges vs,
      p.1 < 10 ∧ p.2 < 10 ∧ p.1 ≠ p.2 ∧ indexed G names p.1 p.2 = false := by
  apply Classical.byContradiction
  intro none
  apply forbidden vs.length size
  refine BallLift.lift_ring G names distinctNames fallback vs (by omega) distinct ?_ cycle_intro
  intro p member
  have ⟨left,right,ne⟩ := endpoints (by omega) distinct p member
  cases actual : indexed G names p.1 p.2 with
  | true => rfl
  | false => exact (none ⟨p,member,bounded _ left,bounded _ right,ne,actual⟩).elim

end W402.BallRing
#print axioms W402.BallRing.endpoints
#print axioms W402.BallRing.missing
