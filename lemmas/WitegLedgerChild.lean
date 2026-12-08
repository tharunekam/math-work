import WitegFiniteAbundance
import WitegTagConsume

namespace WitegTagConsume

/-- The actual quotient-based resource list used by the traversal preserves
the divisibility invariant for the next slab. -/
theorem advance {tags : List Nat} {used remaining newVertices later : Nat}
    (positive : ∀ q ∈ tags, 0 < q)
    (prime : ∀ q ∈ tags, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (used_pos : 0 < used) (disjoint : Nat.Coprime used (newVertices * later))
    (ledger : used * remaining ∣ tags.prod * (newVertices * later)) :
    let child := consume tags (tags.prod / used)
    child.1 = 1 ∧ remaining ∣ (child.2.prod * newVertices) * later := by
  obtain ⟨paid, rem⟩ := WitegFiniteAbundance.advance_tag_ledger used_pos disjoint ledger
  have quotient : tags.prod / used ∣ tags.prod :=
    ⟨used, by rw [Nat.mul_comm, Nat.mul_div_cancel' paid]⟩
  obtain ⟨one, product, _⟩ := consume_exact positive prime quotient
  exact ⟨one, by simpa only [product] using rem⟩

end WitegTagConsume
