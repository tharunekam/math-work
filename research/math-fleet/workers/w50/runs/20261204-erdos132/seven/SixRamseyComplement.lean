module
public import SixRamsey
public section
namespace Erdos132.DiameterSeparation

/-- Three distinct indices among six leave another three distinct indices. -/
private theorem complement_three :
    ∀ i j k : Fin 6, i≠j → i≠k → j≠k → ∃ a b c : Fin 6,
      a≠b ∧ a≠c ∧ b≠c ∧
      (a≠i ∧ a≠j ∧ a≠k) ∧ (b≠i ∧ b≠j ∧ b≠k) ∧ (c≠i ∧ c≠j ∧ c≠k) := by
  decide

/-- If no edge is disjoint from a triangle, six vertices contain an
independent triple. For a seven-site diameter graph with an isolated
vertex, the triple together with the isolated site gives four anchors. -/
theorem independent_triple_of_triangle_hits_edges (E : Fin 6 → Fin 6 → Prop) [DecidableRel E]
    (hits : ∀ i j k a b : Fin 6, i≠j → i≠k → j≠k →
      E i j → E i k → E j k → a≠b →
      (a≠i ∧ a≠j ∧ a≠k) → (b≠i ∧ b≠j ∧ b≠k) → ¬ E a b) :
    ∃ i j k : Fin 6, i≠j ∧ i≠k ∧ j≠k ∧ ¬E i j ∧ ¬E i k ∧ ¬E j k := by
  obtain ⟨i,j,k,ij,ik,jk,tri|ind⟩ := ramsey_six E
  · obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := complement_three i j k ij ik jk
    obtain ⟨t₁,t₂,t₃⟩ := tri
    have h := fun a b => hits i j k a b ij ik jk t₁ t₂ t₃
    exact ⟨a,b,c,ab,ac,bc,h _ _ ab ha hb,h _ _ ac ha hc,h _ _ bc hb hc⟩
  · exact ⟨i,j,k,ij,ik,jk,ind⟩

end Erdos132.DiameterSeparation
#print axioms Erdos132.DiameterSeparation.independent_triple_of_triangle_hits_edges
