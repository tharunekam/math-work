import JoinedOrientation

/-! The four alternatives in the registered finite Erdős 107 reductions are
equivalent to a true homogeneous five-set or a six-set in convex order. -/

namespace E107Geometry

theorem middle_of_convex_order {n : Nat} {g : Coloring n} {U : Finset (Fin n)}
    (order : ConvexOrder g U) {lo hi : Fin n} (low_mem : lo ∈ U) (high_mem : hi ∈ U)
    (bounds : ∀ x ∈ U, lo ≤ x ∧ x ≤ hi) :
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a b c = g lo b hi := by
  intro a ha b hb c hc ab bc
  have low_b : lo < b := lt_of_le_of_lt (bounds a ha).1 ab
  have front : g a b c = g lo b c := by
    by_cases eq : a = lo
    · rw [eq]
    · exact (order lo low_mem a ha b hb c hc
        (lt_of_le_of_ne (bounds a ha).1 (Ne.symm eq)) ab bc).2.symm
  by_cases eq : c = hi
  · simpa only [eq] using front
  · exact front.trans (order lo low_mem b hb c hc hi high_mem low_b bc
      (lt_of_le_of_ne (bounds c hc).2 eq)).1

theorem mono_of_card_le {n k : Nat} {g : Coloring n} {S : Finset (Fin n)} {t : Bool}
    (constant : ConstantOn g S t) (enough : k ≤ S.card) : Mono g t k := by
  obtain ⟨T, sub, size⟩ := Finset.exists_subset_card_eq enough
  refine ⟨T, size, ?_⟩
  intro a ha b hb c hc ab bc
  exact constant a (sub ha) b (sub hb) c (sub hc) ab bc

theorem four_outcomes_of_convex_six {n : Nat} {g : Coloring n} (hp : Packet g)
    {U : Finset (Fin n)} (size : U.card = 6) (order : ConvexOrder g U) :
    Mono g true 5 ∨ Mono g false 6 ∨ Joined g 4 4 ∨ Joined g 5 3 := by
  classical
  have nz : U.Nonempty := Finset.card_pos.mp (by omega)
  let lo := U.min' nz
  let hi := U.max' nz
  have low_mem : lo ∈ U := U.min'_mem nz
  have high_mem : hi ∈ U := U.max'_mem nz
  have bounds (x : Fin n) (hx : x ∈ U) : lo ≤ x ∧ x ≤ hi :=
    ⟨U.min'_le x hx, U.le_max' x hx⟩
  have lt : lo < hi := by
    by_contra fail
    have sub : U ⊆ {lo} := by
      intro x hx
      exact Finset.mem_singleton.mpr (le_antisymm
        ((bounds x hx).2.trans (le_of_not_gt fail)) (bounds x hx).1)
    have count := Finset.card_le_card sub
    simp only [Finset.card_singleton] at count
    omega
  let points (t : Bool) := insert lo (insert hi (U.filter (fun x => g lo x hi = t)))
  have subset (t : Bool) : points t ⊆ U :=
    Finset.insert_subset low_mem (Finset.insert_subset high_mem (Finset.filter_subset _ _))
  have low (t : Bool) : lo ∈ points t := by simp [points]
  have high (t : Bool) : hi ∈ points t := by simp [points]
  have middle := middle_of_convex_order order low_mem high_mem bounds
  have constant (t : Bool) : ConstantOn g (points t) t := by
    intro a ha b hb c hc ab bc
    have lb : lo < b := lt_of_le_of_lt (bounds a (subset t ha)).1 ab
    have bh : b < hi := lt_of_lt_of_le bc (bounds c (subset t hc)).2
    have col : b ∈ U ∧ g lo b hi = t := by
      simpa only [points, Finset.mem_insert, Finset.mem_filter,
        (ne_of_gt lb), (ne_of_lt bh), false_or] using hb
    exact (middle a (subset t ha) b (subset t hb) c (subset t hc) ab bc).trans col.2
  have chain (t : Bool) : Chain g (points t) t := (chain_iff_constant hp).2 (constant t)
  have union : points false ∪ points true = U := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset (subset false) (subset true)
    · intro x hx
      cases h : g lo x hi
      · apply Finset.mem_union_left
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, h⟩))
      · apply Finset.mem_union_right
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, h⟩))
  have both_bounds : ∀ x ∈ points false ∪ points true, lo ≤ x ∧ x ≤ hi := by
    rw [union]
    exact bounds
  have overlap := opposite_chains_inter hp (low false) (low true) (high false) (high true)
    both_bounds (chain false) (chain true)
  have count := Finset.card_union_add_card_inter (points false) (points true)
  rw [union, size, overlap, Finset.card_pair (ne_of_lt lt)] at count
  by_cases five : 5 ≤ (points true).card
  · exact Or.inl (mono_of_card_le (constant true) five)
  by_cases six : 6 ≤ (points false).card
  · exact Or.inr (Or.inl (mono_of_card_le (constant false) six))
  have produce (k l : Nat) (a : (points false).card = k) (b : (points true).card = l) :
      Joined g k l :=
    ⟨lo, hi, points false, points true, lt, low false, low true, high false, high true,
      both_bounds, chain false, chain true, a, b⟩
  by_cases four : (points false).card = 4
  · exact Or.inr (Or.inr (Or.inl (produce 4 4 four (by omega))))
  · exact Or.inr (Or.inr (Or.inr (produce 5 3 (by omega) (by omega))))

theorem four_outcomes_iff_five_or_convex_six {n : Nat} {g : Coloring n} (hp : Packet g) :
    (Mono g true 5 ∨ Mono g false 6 ∨ Joined g 4 4 ∨ Joined g 5 3) ↔
    (Mono g true 5 ∨ ∃ U : Finset (Fin n), U.card = 6 ∧ ConvexOrder g U) := by
  constructor
  · rintro (five | six | joined)
    · exact Or.inl five
    · obtain ⟨U, size, constant⟩ := six
      exact Or.inr ⟨U, size, convex_order_of_middle (s := fun _ => false) constant⟩
    · exact Or.inr (six_points_in_convex_order hp joined)
  · rintro (five | ⟨U, size, order⟩)
    · exact Or.inl five
    · exact four_outcomes_of_convex_six hp size order

end E107Geometry

#print axioms E107Geometry.middle_of_convex_order
#print axioms E107Geometry.mono_of_card_le
#print axioms E107Geometry.four_outcomes_of_convex_six
#print axioms E107Geometry.four_outcomes_iff_five_or_convex_six
