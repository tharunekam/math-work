import RamseyNativeThreshold

namespace Erdos77Pivot

/-- A vertex-Ramsey alternative for arbitrary vertex sets, potentially
in different graphs. The two sets need only be large enough in total,
and the fixed blue clique size must be absent in both graphs. -/
theorem classicalRamsey_vertex_alternative {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (s : Finset V) (t : Finset W) (a b l : ℕ) (ap : 0<a) (bp : 0<b) (two : 2≤l)
    (blueG : Gᶜ.CliqueFree (l+1)) (blueH : Hᶜ.CliqueFree (l+1))
    (large : SimpleGraph.classicalRamsey (a+b+1) (l+1)≤s.card+t.card+1) :
    (∃ u ⊆ s,G.IsNClique (a+1) u) ∨ (∃ v ⊆ t,H.IsNClique (b+1) v) := by
  by_contra neither
  have left : s.card < SimpleGraph.classicalRamsey (a+1) (l+1) := by
    apply Nat.lt_of_not_ge
    intro hs
    rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G (a+1) (l+1) s hs with hit|⟨w,_,bad⟩
    · exact neither (Or.inl hit)
    · exact blueG w bad
  have right : t.card < SimpleGraph.classicalRamsey (b+1) (l+1) := by
    apply Nat.lt_of_not_ge
    intro ht
    rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card H (b+1) (l+1) t ht with hit|⟨w,_,bad⟩
    · exact neither (Or.inr hit)
    · exact blueH w bad
  have glue:=classicalRamsey_superadditive a b l ap bp two
  omega

/-- In a graph without blue K_(l+1) at any order one below the full
Ramsey number or higher, every red/blue *vertex coloring* admits a red
graph clique of size a+1 in its first class or b+1 in its second. -/
theorem classicalRamsey_vertex_folkman {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : Finset V) (a b l : ℕ) (ap : 0<a) (bp : 0<b) (two : 2≤l)
    (blue : Gᶜ.CliqueFree (l+1))
    (large : SimpleGraph.classicalRamsey (a+b+1) (l+1)≤Fintype.card V+1) :
    (∃ u ⊆ s,G.IsNClique (a+1) u) ∨ (∃ v ⊆ sᶜ,G.IsNClique (b+1) v) := by
  apply classicalRamsey_vertex_alternative G G s sᶜ a b l ap bp two blue blue
  have bound:=Finset.card_le_univ s
  rw [Finset.card_compl]
  omega

end Erdos77Pivot

#print axioms Erdos77Pivot.classicalRamsey_vertex_alternative
#print axioms Erdos77Pivot.classicalRamsey_vertex_folkman
