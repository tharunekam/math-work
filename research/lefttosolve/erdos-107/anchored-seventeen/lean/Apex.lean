import FourOutcomes

/-! A positive apex below an embedded coloring turns its positive five-point
alternative into a convex six-set. The other alternatives already give a
convex six-set inside the embedded coloring. -/

namespace E107Geometry

theorem convex_order_map {m n : Nat} (e : Fin m ↪o Fin n) {g : Coloring n}
    {U : Finset (Fin m)} (order : ConvexOrder (restrict e g) U) :
    ConvexOrder g (U.map e.toEmbedding) := by
  intro a ha b hb c hc d hd ab bc cd
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hc
  obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hd
  exact order i hi j hj k hk l hl (e.lt_iff_lt.mp ab) (e.lt_iff_lt.mp bc) (e.lt_iff_lt.mp cd)

theorem constant_map {m n : Nat} (e : Fin m ↪o Fin n) {g : Coloring n}
    {U : Finset (Fin m)} {t : Bool} (constant : ConstantOn (restrict e g) U t) :
    ConstantOn g (U.map e.toEmbedding) t := by
  intro a ha b hb c hc ab bc
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hc
  exact constant i hi j hj k hk (e.lt_iff_lt.mp ab) (e.lt_iff_lt.mp bc)

theorem constant_insert_apex {n : Nat} {g : Coloring n} {v : Fin n}
    {U : Finset (Fin n)} {t : Bool} (below : ∀ i ∈ U, v < i)
    (apex : ∀ b c, v < b → b < c → g v b c = t)
    (constant : ConstantOn g U t) : ConstantOn g (insert v U) t := by
  intro a ha b hb c hc ab bc
  by_cases av : a = v
  · subst a
    exact apex b c ab bc
  · have haU : a ∈ U := (Finset.mem_insert.mp ha).resolve_left av
    have vb : v < b := (below a haU).trans ab
    have vc : v < c := vb.trans bc
    have hbU : b ∈ U := (Finset.mem_insert.mp hb).resolve_left vb.ne'
    have hcU : c ∈ U := (Finset.mem_insert.mp hc).resolve_left vc.ne'
    exact constant a haU b hbU c hcU ab bc

theorem convex_six_of_apex_and_outcomes {m n : Nat} (e : Fin m ↪o Fin n)
    {g : Coloring n} (hp : Packet g) {v : Fin n} (below : ∀ i, v < e i)
    (apex : ∀ b c, v < b → b < c → g v b c = true)
    (outcome : Mono (restrict e g) true 5 ∨ Mono (restrict e g) false 6 ∨
      Joined (restrict e g) 4 4 ∨ Joined (restrict e g) 5 3) :
    ∃ S : Finset (Fin n), S.card = 6 ∧ ConvexOrder g S := by
  rcases (four_outcomes_iff_five_or_convex_six (packet_restrict e hp)).mp outcome with
    ⟨U, size, color⟩ | ⟨U, size, order⟩
  · have low : ∀ i ∈ U.map e.toEmbedding, v < i := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact below j
    have outside : v ∉ U.map e.toEmbedding := fun h => (lt_irrefl v) (low v h)
    refine ⟨insert v (U.map e.toEmbedding), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem outside, Finset.card_map, size]
    · exact convex_order_of_middle (s := fun _ => true)
        (constant_insert_apex low apex (constant_map e color))
  · exact ⟨U.map e.toEmbedding, by simpa only [Finset.card_map] using size, convex_order_map e order⟩

end E107Geometry

#print axioms E107Geometry.convex_order_map
#print axioms E107Geometry.constant_map
#print axioms E107Geometry.constant_insert_apex
#print axioms E107Geometry.convex_six_of_apex_and_outcomes
