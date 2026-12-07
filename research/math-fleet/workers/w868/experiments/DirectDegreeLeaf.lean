import W868Draft.DimacsCanonical
import W868Draft.GraphLeaves

namespace W868.GraphLeaves

open W868.DimacsPairs W868.CriticalBlocks W868.SatProfiles Std.Sat

/-- If at most d-1 possible neighbours are outside a positive degree
clause, a vertex of degree at least d satisfies the clause. Prescribed
nonedges may be discarded before counting the exceptions. -/
theorem degree_leaf {n : Nat} [NeZero n] (w : Supported n) (G : SimpleGraph (Fin n))
    (p : Profile) (numbering : ∀ (x y : Fin n) b, prescribed p x y = some b →
      (G.Adj x y ↔ b=true)) (a : Nat → Bool)
    (agrees : ∀ k ∈ allVariables n, a k = edgeValue G k)
    (d : Nat) (u : Fin n) (degree : d ≤ Nat.card (G.neighborSet u))
    (c : Clause) (exceptions : Finset (Fin n)) (few : exceptions.card < d)
    (cover : ∀ v : Fin n, v ≠ u → prescribed p u v = some false ∨
       v ∈ exceptions ∨ (edgeNumber n u v,true) ∈ c) :
    CNF.Clause.eval a c = true := by
  classical
  have enough : d ≤ (G.neighborFinset u).card := by
    simpa only [G.card_neighborFinset_eq_degree,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree] using degree
  by_contra bad
  have subset : G.neighborFinset u ⊆ exceptions := by
    intro v mem
    have adj := (G.mem_neighborFinset _ _).mp mem
    rcases cover v adj.ne.symm with fixed | escape | member
    · exact False.elim (Bool.noConfusion ((numbering u v false fixed).mp adj))
    · exact escape
    · exfalso
      apply bad
      have idx := (incident_roundtrip w u.isLt v.isLt (fun h => adj.ne (Fin.ext h))).1
      have yes := (agrees (edgeNumber n u v) idx).trans ((matrix_edge w G u v adj.ne).mpr adj)
      exact List.any_eq_true.mpr ⟨(_,true),member,by simp [yes]⟩
  exact (Nat.not_lt_of_ge (enough.trans (Finset.card_le_card subset))) few

end W868.GraphLeaves

#print axioms W868.GraphLeaves.degree_leaf
