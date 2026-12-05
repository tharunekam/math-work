import ChainPoints

/-! On the union of two opposite chains sharing their endpoints, every sorted
triple has the color assigned to its middle point. This determines all four
triple signs on each ordered four-point subset. -/

namespace E107Geometry

def ConvexOrder {n : Nat} (g : Coloring n) (U : Finset (Fin n)) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, a < b → b < c → c < d →
    g a b c = g a b d ∧ g a c d = g b c d

theorem packet_middle_switch {n : Nat} {g : Coloring n} (hp : Packet g)
    {a b c d : Fin n} (ab : a < b) (bc : b < c) (cd : c < d)
    (switch : g a b d ≠ g a c d) : g a b c = g a b d ∧ g a c d = g b c d := by
  rcases hp a b c d ab bc cd with ⟨_, h⟩ | h | ⟨h, _⟩
  · exact (switch h).elim
  · exact h
  · exact (switch h).elim

theorem middle_color_on_joined {n : Nat} {g : Coloring n} (hp : Packet g)
    {lo hi : Fin n} {A B : Finset (Fin n)}
    (alo : lo ∈ A) (blo : lo ∈ B) (ahi : hi ∈ A) (bhi : hi ∈ B)
    (bounds : ∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi)
    (left : Chain g A false) (right : Chain g B true) :
    ∀ a ∈ A ∪ B, ∀ b ∈ A ∪ B, ∀ c ∈ A ∪ B, a < b → b < c →
      g a b c = g lo b hi := by
  classical
  let side (x : Fin n) := g lo x hi
  let points (t : Bool) := if t then B else A
  have low (t : Bool) : lo ∈ points t := by cases t <;> assumption
  have high (t : Bool) : hi ∈ points t := by cases t <;> assumption
  have constant (t : Bool) : ConstantOn g (points t) t := by
    cases t
    · exact constant_of_chain hp left
    · exact constant_of_chain hp right
  have member (x : Fin n) (hx : x ∈ A ∪ B) (lx : lo < x) (xh : x < hi) :
      x ∈ points (side x) := by
    rcases Finset.mem_union.mp hx with xa | xb
    · have h : side x = false := constant false lo alo x xa hi ahi lx xh
      simpa only [h] using (show x ∈ points false from xa)
    · have h : side x = true := constant true lo blo x xb hi bhi lx xh
      simpa only [h] using (show x ∈ points true from xb)
  have ends (x y : Fin n) (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B) (lx : lo < x)
      (xy : x < y) (yh : y < hi) : g lo x y = side x ∧ g x y hi = side y := by
    by_cases eq : side x = side y
    · have xm := member x hx lx (lt_trans xy yh)
      have ym := member y hy (lt_trans lx xy) yh
      rw [← eq] at ym
      exact ⟨constant (side x) lo (low _) x xm y ym lx xy,
        (constant (side x) x xm y ym hi (high _) xy yh).trans eq⟩
    · have h := packet_middle_switch hp lx xy yh eq
      exact ⟨h.1, h.2.symm⟩
  intro a ha b hb c hc ab bc
  have al := (bounds a ha).1
  have ch := (bounds c hc).2
  have lb : lo < b := lt_of_le_of_lt al ab
  have bh : b < hi := lt_of_lt_of_le bc ch
  have ac := lt_trans ab bc
  by_cases first : a = lo
  · subst a
    by_cases last : c = hi
    · subst c; rfl
    · exact (ends b c hb hc lb bc (lt_of_le_of_ne ch last)).1
  have la : lo < a := lt_of_le_of_ne al (Ne.symm first)
  by_cases last : c = hi
  · subst c
    exact (ends a b ha hb la ab bh).2
  have upper : c < hi := lt_of_le_of_ne ch last
  by_cases sameAB : side a = side b
  · by_cases sameBC : side b = side c
    · have ma := member a ha la (lt_trans ab bh)
      have mb := member b hb lb bh
      have mc := member c hc (lt_trans lb bc) upper
      rw [sameAB] at ma
      rw [← sameBC] at mc
      exact constant (side b) a ma b mb c mc ab bc
    · have backB := (ends a b ha hb la ab bh).2
      have backC := (ends a c ha hc la ac upper).2
      have switch : g a b hi ≠ g a c hi := by
        rw [backB, backC]
        exact sameBC
      exact (packet_middle_switch hp ab bc upper switch).1.trans backB
  · have frontA := (ends a c ha hc la ac upper).1
    have frontB := (ends b c hb hc lb bc upper).1
    have switch : g lo a c ≠ g lo b c := by
      rw [frontA, frontB]
      exact sameAB
    exact (packet_middle_switch hp la ab bc switch).2.symm.trans frontB

theorem convex_order_of_middle {n : Nat} {g : Coloring n} {U : Finset (Fin n)}
    {s : Fin n → Bool}
    (middle : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a b c = s b) :
    ConvexOrder g U := by
  intro a ha b hb c hc d hd ab bc cd
  exact ⟨(middle a ha b hb c hc ab bc).trans (middle a ha b hb d hd ab (lt_trans bc cd)).symm,
    (middle a ha c hc d hd (lt_trans ab bc) cd).trans (middle b hb c hc d hd bc cd).symm⟩

theorem convex_order_of_joined {n k l : Nat} {g : Coloring n} (hp : Packet g)
    (h : Joined g k l) : ∃ U : Finset (Fin n), U.card + 2 = k + l ∧ ConvexOrder g U := by
  obtain ⟨lo, hi, A, B, lt, la, lb, ha, hb, bounds, left, right, ca, cb⟩ := h
  have both := opposite_chains_inter hp la lb ha hb bounds left right
  have count := Finset.card_union_add_card_inter A B
  rw [both, Finset.card_pair (ne_of_lt lt), ca, cb] at count
  exact ⟨A ∪ B, count, convex_order_of_middle
    (s := fun x => g lo x hi) (middle_color_on_joined hp la lb ha hb bounds left right)⟩

theorem six_points_in_convex_order {n : Nat} {g : Coloring n} (hp : Packet g)
    (h : Joined g 4 4 ∨ Joined g 5 3) : ∃ U : Finset (Fin n), U.card = 6 ∧ ConvexOrder g U := by
  rcases h with h | h
  · obtain ⟨U, card, order⟩ := convex_order_of_joined hp h
    exact ⟨U, by omega, order⟩
  · obtain ⟨U, card, order⟩ := convex_order_of_joined hp h
    exact ⟨U, by omega, order⟩

end E107Geometry

#print axioms E107Geometry.packet_middle_switch
#print axioms E107Geometry.middle_color_on_joined
#print axioms E107Geometry.convex_order_of_middle
#print axioms E107Geometry.convex_order_of_joined
#print axioms E107Geometry.six_points_in_convex_order
