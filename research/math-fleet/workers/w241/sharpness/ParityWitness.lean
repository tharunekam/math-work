import ConvexWitness
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-! Realize the middle-vertex orientation witness as the finite sets and even
four-point packets used in the upstream seventeen-label reduction. -/

namespace W241Bounds.OrderedRun

open W40Coloring

def AllEven (h : Coloring) (s : Finset Point) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s, a < b → b < c → c < d →
    (((h a b c).xor (h a b d)).xor (h a c d)).xor (h b c d) = false

def BoundedEvenSet (h : Coloring) (count bound : Nat) : Prop :=
  ∃ (lo hi : Point) (s : Finset Point), s.card = count ∧
    (∀ p ∈ s, lo ≤ p ∧ p ≤ hi) ∧ hi.val - lo.val ≤ bound ∧ AllEven h s

theorem even_set_of_witness {h : Coloring} {count bound : Nat}
    (w : ConvexWitness h count bound) : BoundedEvenSet h count bound := by
  obtain ⟨lo, hi, f, inj, bounds, span, turns⟩ := w
  let emb : Fin count ↪ Point := ⟨f, inj⟩
  let s : Finset Point := Finset.univ.map emb
  have index : ∀ p ∈ s, ∃ i, f i = p := by
    intro p hp
    obtain ⟨i, _, eq⟩ := Finset.mem_map.mp hp
    exact ⟨i, eq⟩
  refine ⟨lo, hi, s, by simp [s], ?_, span, ?_⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := index p hp
    exact bounds i
  · intro a ha b hb c hc d hd ab bc cd
    obtain ⟨i, rfl⟩ := index a ha
    obtain ⟨j, rfl⟩ := index b hb
    obtain ⟨k, rfl⟩ := index c hc
    obtain ⟨l, rfl⟩ := index d hd
    rw [turns i j k ab bc, turns i j l ab (lt_trans bc cd),
      turns i k l (lt_trans ab bc) cd, turns j k l bc cd]
    cases h lo (f j) hi <;> cases h lo (f k) hi <;> rfl

/-- Preserve which chain shape yields which span. The finite set satisfies
the four-point condition on all fifteen quadruples of its six vertices. -/
theorem even_six_of_joined {h : Coloring} (packet : Packet h)
    (both : Joined h 4 4 11 ∨ Joined h 5 3 12) :
    (Joined h 4 4 11 ∧ BoundedEvenSet h 6 11) ∨
    (Joined h 5 3 12 ∧ BoundedEvenSet h 6 12) := by
  rcases both with four | five
  · exact Or.inl ⟨four, even_set_of_witness (convex_witness_of_joined packet (by decide) (by decide) four)⟩
  · exact Or.inr ⟨five, even_set_of_witness (convex_witness_of_joined packet (by decide) (by decide) five)⟩

#print axioms even_set_of_witness
#print axioms even_six_of_joined

end W241Bounds.OrderedRun
