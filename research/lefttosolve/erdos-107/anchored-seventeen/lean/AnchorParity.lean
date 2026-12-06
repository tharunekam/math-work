import JoinedOrientation

/-! Anchored parity certificates for sorted finite triple colorings. The
five-point boundary identity is the Boolean identity used by the registered
Erdős 107 seventeen-point reduction. Here it applies to any finite subset.
Every prescribed assignment to the anchored quartet tests can occur for a
raw coloring, even when all triples starting at the anchor have color false. -/

namespace E107Geometry

def quartet {n : Nat} (g : Coloring n) (a b c d : Fin n) : Bool :=
  (((g a b c).xor (g a b d)).xor (g a c d)).xor (g b c d)

def AllEven {n : Nat} (g : Coloring n) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
    quartet g a b c d = false

def AnchorEven {n : Nat} (g : Coloring n) (v : Fin n) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, v < a → a < b → b < c →
    quartet g v a b c = false

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem quartet_boundary {n : Nat} (g : Coloring n) (v a b c d : Fin n) :
    quartet g a b c d =
      (((quartet g v a b c).xor (quartet g v a b d)).xor (quartet g v a c d)).xor
        (quartet g v b c d) := by
  let q (i j k l : Bool) := ((i.xor j).xor k).xor l
  have bits : ∀ x y z u v w a b c d : Bool,
      q a b c d = q (q x y u a) (q x z v b) (q y z w c) (q u v w d) := by decide
  exact bits (g v a b) (g v a c) (g v a d) (g v b c) (g v b d) (g v c d)
    (g a b c) (g a b d) (g a c d) (g b c d)

theorem all_even_iff_anchor {n : Nat} {g : Coloring n} {S : Finset (Fin n)}
    {v : Fin n} (inside : v ∈ S) (least : ∀ a ∈ S, v ≤ a) :
    AllEven g S ↔ AnchorEven g v S := by
  constructor
  · exact fun h => h v inside
  · intro h a ha b hb c hc d hd ab bc cd
    rcases (least a ha).eq_or_lt with rfl | va
    · exact h b hb c hc d hd ab bc cd
    · rw [quartet_boundary g v a b c d,
        h a ha b hb c hc va ab bc, h a ha b hb d hd va ab (bc.trans cd),
        h a ha c hc d hd va (ab.trans bc) cd, h b hb c hc d hd (va.trans ab) bc cd]
      rfl

theorem separated_iff_quartet_false (a b c d : Bool)
    (hp : (a=b ∧ b=c) ∨ (a=b ∧ c=d) ∨ (b=c ∧ c=d)) :
    (a=b ∧ c=d) ↔ ((a.xor b).xor c).xor d = false := by
  revert hp
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem convex_order_iff_all_even {n : Nat} {g : Coloring n} (hp : Packet g)
    (S : Finset (Fin n)) : ConvexOrder g S ↔ AllEven g S := by
  constructor
  · intro order a ha b hb c hc d hd ab bc cd
    exact (separated_iff_quartet_false _ _ _ _ (hp a b c d ab bc cd)).mp
      (order a ha b hb c hc d hd ab bc cd)
  · intro even a ha b hb c hc d hd ab bc cd
    exact (separated_iff_quartet_false _ _ _ _ (hp a b c d ab bc cd)).mpr
      (even a ha b hb c hc d hd ab bc cd)

theorem convex_order_iff_anchor {n : Nat} {g : Coloring n} (hp : Packet g)
    {S : Finset (Fin n)} {v : Fin n} (inside : v ∈ S) (least : ∀ a ∈ S, v ≤ a) :
    ConvexOrder g S ↔ AnchorEven g v S :=
  (convex_order_iff_all_even hp S).trans (all_even_iff_anchor inside least)

theorem arbitrary_anchor_tests {n : Nat} (v : Fin n) (desired : Coloring n) :
    ∃ g : Coloring n, (∀ b c, g v b c = false) ∧
      ∀ a b c, v < a → quartet g v a b c = desired a b c := by
  let g : Coloring n := fun a b c => if a = v then false else desired a b c
  refine ⟨g, fun b c => by simp [g], ?_⟩
  intro a b c va
  simp [quartet, g, ne_of_gt va]

theorem exists_convex_iff_anchored {n k : Nat} {g : Coloring n} (hp : Packet g) (pos : 0 < k) :
    (∃ S : Finset (Fin n), S.card = k ∧ ConvexOrder g S) ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∃ v ∈ S, (∀ a ∈ S, v ≤ a) ∧ AnchorEven g v S := by
  constructor
  · rintro ⟨S, size, order⟩
    have h : S.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨S, size, S.min' h, S.min'_mem h, fun x hx => S.min'_le x hx,
      (convex_order_iff_anchor hp (S.min'_mem h) (fun x hx => S.min'_le x hx)).mp order⟩
  · rintro ⟨S, size, v, inside, least, tested⟩
    exact ⟨S, size, (convex_order_iff_anchor hp inside least).mpr tested⟩

end E107Geometry

#print axioms E107Geometry.quartet_boundary
#print axioms E107Geometry.all_even_iff_anchor
#print axioms E107Geometry.separated_iff_quartet_false
#print axioms E107Geometry.convex_order_iff_all_even
#print axioms E107Geometry.convex_order_iff_anchor
#print axioms E107Geometry.arbitrary_anchor_tests
#print axioms E107Geometry.exists_convex_iff_anchored
