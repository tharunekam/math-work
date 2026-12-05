import E107Geometry

/-! In a packet coloring, every triple on a monochromatic consecutive chain has
that color. Oppositely colored chains sharing their endpoints have disjoint
interiors. Consequently a joined (4,4) or (5,3) witness has six distinct points. -/

namespace E107Geometry

def ConstantOn {n : Nat} (g : Coloring n) (S : Finset (Fin n)) (t : Bool) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t

theorem packet_extend {n : Nat} {g : Coloring n} (hp : Packet g)
    {a b c d : Fin n} {t : Bool} (ab : a < b) (bc : b < c) (cd : c < d)
    (left : g a b c = t) (right : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩
  · exact ⟨u.symm.trans left, v.symm.trans (u.symm.trans left)⟩
  · exact ⟨u.symm.trans left, v.trans right⟩
  · exact ⟨u.trans (v.trans right), v.trans right⟩

theorem constant_of_chain {n : Nat} {g : Coloring n} (hp : Packet g)
    {S : Finset (Fin n)} {t : Bool} (h : Chain g S t) : ConstantOn g S t := by
  classical
  have bySpan (k : Nat) : ∀ a b c : Fin n, c.val - a.val = k →
      a ∈ S → b ∈ S → c ∈ S → a < b → b < c → g a b c = t := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a b c span ha hb hc ab bc
      have vab : a.val < b.val := ab
      have vbc : b.val < c.val := bc
      by_cases interior : ∃ x ∈ S, a < x ∧ x < c ∧ x ≠ b
      · obtain ⟨x, hx, ax, xc, distinct⟩ := interior
        have vax : a.val < x.val := ax
        have vxc : x.val < c.val := xc
        rcases lt_or_gt_of_ne distinct with xb | bx
        · have first := ih (b.val - a.val) (by omega) a x b rfl ha hx hb ax xb
          have last := ih (c.val - x.val) (by omega) x b c rfl hx hb hc xb bc
          exact (packet_extend hp ax xb bc first last).2
        · have first := ih (x.val - a.val) (by omega) a b x rfl ha hb hx ab bx
          have last := ih (c.val - b.val) (by omega) b x c rfl hb hx hc bx xc
          exact (packet_extend hp ab bx xc first last).1
      · apply h a ha b hb c hc ab bc
        intro x hx ax xc
        by_contra distinct
        exact interior ⟨x, hx, ax, xc, distinct⟩
  intro a ha b hb c hc ab bc
  exact bySpan _ a b c rfl ha hb hc ab bc

theorem chain_iff_constant {n : Nat} {g : Coloring n} (hp : Packet g)
    {S : Finset (Fin n)} {t : Bool} : Chain g S t ↔ ConstantOn g S t := by
  refine ⟨constant_of_chain hp, ?_⟩
  intro h a ha b hb c hc ab bc _
  exact h a ha b hb c hc ab bc

theorem opposite_chains_inter {n : Nat} {g : Coloring n} (hp : Packet g)
    {lo hi : Fin n} {A B : Finset (Fin n)}
    (la : lo ∈ A) (lb : lo ∈ B) (ha : hi ∈ A) (hb : hi ∈ B)
    (bounds : ∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi)
    (left : Chain g A false) (right : Chain g B true) : A ∩ B = {lo, hi} := by
  classical
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨xa, xb⟩
    by_cases l : x = lo
    · exact Or.inl l
    by_cases u : x = hi
    · exact Or.inr u
    obtain ⟨low, high⟩ := bounds x (Finset.mem_union_left _ xa)
    have lx : lo < x := lt_of_le_of_ne low (Ne.symm l)
    have xh : x < hi := lt_of_le_of_ne high u
    have f := constant_of_chain hp left lo la x xa hi ha lx xh
    have t := constant_of_chain hp right lo lb x xb hi hb lx xh
    have impossible : false = true := f.symm.trans t
    cases impossible
  · rintro (rfl | rfl)
    · exact ⟨la, lb⟩
    · exact ⟨ha, hb⟩

theorem joined_card_and_colors {n k l : Nat} {g : Coloring n} (hp : Packet g)
    (h : Joined g k l) :
    ∃ lo hi : Fin n, ∃ A B : Finset (Fin n),
      lo < hi ∧ A ∩ B = {lo, hi} ∧ (A ∪ B).card + 2 = k + l ∧
      A.card = k ∧ B.card = l ∧ ConstantOn g A false ∧ ConstantOn g B true := by
  obtain ⟨lo, hi, A, B, lt, la, lb, ha, hb, bounds, left, right, ca, cb⟩ := h
  have overlap := opposite_chains_inter hp la lb ha hb bounds left right
  have count := Finset.card_union_add_card_inter A B
  rw [overlap, Finset.card_pair (ne_of_lt lt), ca, cb] at count
  exact ⟨lo, hi, A, B, lt, overlap, count, ca, cb,
    constant_of_chain hp left, constant_of_chain hp right⟩

theorem six_points_of_joined {n : Nat} {g : Coloring n} (hp : Packet g)
    (h : Joined g 4 4 ∨ Joined g 5 3) :
    ∃ lo hi : Fin n, ∃ A B : Finset (Fin n),
      lo < hi ∧ A ∩ B = {lo, hi} ∧ (A ∪ B).card = 6 ∧
      (A.card = 4 ∧ B.card = 4 ∨ A.card = 5 ∧ B.card = 3) ∧
      ConstantOn g A false ∧ ConstantOn g B true := by
  rcases h with h | h
  · obtain ⟨lo, hi, A, B, lt, overlap, count, ca, cb, left, right⟩ := joined_card_and_colors hp h
    exact ⟨lo, hi, A, B, lt, overlap, by omega, Or.inl ⟨ca, cb⟩, left, right⟩
  · obtain ⟨lo, hi, A, B, lt, overlap, count, ca, cb, left, right⟩ := joined_card_and_colors hp h
    exact ⟨lo, hi, A, B, lt, overlap, by omega, Or.inr ⟨ca, cb⟩, left, right⟩

end E107Geometry

#print axioms E107Geometry.packet_extend
#print axioms E107Geometry.constant_of_chain
#print axioms E107Geometry.chain_iff_constant
#print axioms E107Geometry.opposite_chains_inter
#print axioms E107Geometry.joined_card_and_colors
#print axioms E107Geometry.six_points_of_joined
