import PlanarBits
namespace W386Planar

/-- Interior-free packets have equal first two signs and equal last two signs. -/
def EndsAgree (g : Coloring) (q : Fin 6 → Point) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    g (q a) (q b) (q c) = g (q a) (q b) (q d) ∧
    g (q a) (q c) (q d) = g (q b) (q c) (q d)

private theorem middle {g : Coloring} {q : Fin 6 → Point} (h : EndsAgree g q)
    (a b c : Fin 6) (ab : a < b) (bc : b < c) :
    g (q a) (q b) (q c) = g (q 0) (q b) (q 5) := by
  calc
    _ = g (q 0) (q b) (q c) := by
      by_cases ha : a = 0
      · rw [ha]
      · exact (h 0 a b c (by omega) ab bc).2.symm
    _ = _ := by
      by_cases hc : c = 5
      · rw [hc]
      · exact (h 0 b c 5 (by omega) bc (by omega)).1

/-- Among four interior vertices there are three positive middles, four negative
middles, two of each color, or one positive and three negatives. In all cases
the six vertices contain one of the prescribed chains or pairs of chains. -/
theorem sixForcesOutcome {g : Coloring} (q : Fin 6 → Point)
    (inc : ∀ i j, i < j → q i < q j) (h : EndsAgree g q) : Outcome g := by
  have sign (a b c : Fin 6) (ab : a < b) (bc : b < c) := middle h a b c ab bc
  cases h1 : g (q 0) (q 1) (q 5)
  · cases h2 : g (q 0) (q 2) (q 5)
    · cases h3 : g (q 0) (q 3) (q 5)
      · cases h4 : g (q 0) (q 4) (q 5)
        · exact Or.inr (Or.inl ⟨q 0, q 1, q 2, q 3, q 4, q 5, inc 0 1 (by decide), inc 1 2 (by decide), inc 2 3 (by decide), inc 3 4 (by decide), inc 4 5 (by decide), (sign 0 1 2 (by decide) (by decide)).trans h1, (sign 1 2 3 (by decide) (by decide)).trans h2, (sign 2 3 4 (by decide) (by decide)).trans h3, (sign 3 4 5 (by decide) (by decide)).trans h4⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨q 0, q 5, q 4, q 1, q 2, q 3, inc 0 4 (by decide), inc 4 5 (by decide), inc 0 1 (by decide), inc 1 2 (by decide), inc 2 3 (by decide), inc 3 5 (by decide), (sign 0 4 5 (by decide) (by decide)).trans h4, (sign 0 1 2 (by decide) (by decide)).trans h1, (sign 1 2 3 (by decide) (by decide)).trans h2, (sign 2 3 5 (by decide) (by decide)).trans h3⟩))
      · cases h4 : g (q 0) (q 4) (q 5)
        · exact Or.inr (Or.inr (Or.inr ⟨q 0, q 5, q 3, q 1, q 2, q 4, inc 0 3 (by decide), inc 3 5 (by decide), inc 0 1 (by decide), inc 1 2 (by decide), inc 2 4 (by decide), inc 4 5 (by decide), (sign 0 3 5 (by decide) (by decide)).trans h3, (sign 0 1 2 (by decide) (by decide)).trans h1, (sign 1 2 4 (by decide) (by decide)).trans h2, (sign 2 4 5 (by decide) (by decide)).trans h4⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨q 0, q 5, q 3, q 4, q 1, q 2, inc 0 3 (by decide), inc 3 4 (by decide), inc 4 5 (by decide), inc 0 1 (by decide), inc 1 2 (by decide), inc 2 5 (by decide), (sign 0 3 4 (by decide) (by decide)).trans h3, (sign 3 4 5 (by decide) (by decide)).trans h4, (sign 0 1 2 (by decide) (by decide)).trans h1, (sign 1 2 5 (by decide) (by decide)).trans h2⟩))
    · cases h3 : g (q 0) (q 3) (q 5)
      · cases h4 : g (q 0) (q 4) (q 5)
        · exact Or.inr (Or.inr (Or.inr ⟨q 0, q 5, q 2, q 1, q 3, q 4, inc 0 2 (by decide), inc 2 5 (by decide), inc 0 1 (by decide), inc 1 3 (by decide), inc 3 4 (by decide), inc 4 5 (by decide), (sign 0 2 5 (by decide) (by decide)).trans h2, (sign 0 1 3 (by decide) (by decide)).trans h1, (sign 1 3 4 (by decide) (by decide)).trans h3, (sign 3 4 5 (by decide) (by decide)).trans h4⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨q 0, q 5, q 2, q 4, q 1, q 3, inc 0 2 (by decide), inc 2 4 (by decide), inc 4 5 (by decide), inc 0 1 (by decide), inc 1 3 (by decide), inc 3 5 (by decide), (sign 0 2 4 (by decide) (by decide)).trans h2, (sign 2 4 5 (by decide) (by decide)).trans h4, (sign 0 1 3 (by decide) (by decide)).trans h1, (sign 1 3 5 (by decide) (by decide)).trans h3⟩))
      · cases h4 : g (q 0) (q 4) (q 5)
        · exact Or.inr (Or.inr (Or.inl ⟨q 0, q 5, q 2, q 3, q 1, q 4, inc 0 2 (by decide), inc 2 3 (by decide), inc 3 5 (by decide), inc 0 1 (by decide), inc 1 4 (by decide), inc 4 5 (by decide), (sign 0 2 3 (by decide) (by decide)).trans h2, (sign 2 3 5 (by decide) (by decide)).trans h3, (sign 0 1 4 (by decide) (by decide)).trans h1, (sign 1 4 5 (by decide) (by decide)).trans h4⟩))
        · exact Or.inl ⟨q 0, q 2, q 3, q 4, q 5, inc 0 2 (by decide), inc 2 3 (by decide), inc 3 4 (by decide), inc 4 5 (by decide), (sign 0 2 3 (by decide) (by decide)).trans h2, (sign 2 3 4 (by decide) (by decide)).trans h3, (sign 3 4 5 (by decide) (by decide)).trans h4⟩
  · cases h2 : g (q 0) (q 2) (q 5)
    · cases h3 : g (q 0) (q 3) (q 5)
      · cases h4 : g (q 0) (q 4) (q 5)
        · exact Or.inr (Or.inr (Or.inr ⟨q 0, q 5, q 1, q 2, q 3, q 4, inc 0 1 (by decide), inc 1 5 (by decide), inc 0 2 (by decide), inc 2 3 (by decide), inc 3 4 (by decide), inc 4 5 (by decide), (sign 0 1 5 (by decide) (by decide)).trans h1, (sign 0 2 3 (by decide) (by decide)).trans h2, (sign 2 3 4 (by decide) (by decide)).trans h3, (sign 3 4 5 (by decide) (by decide)).trans h4⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨q 0, q 5, q 1, q 4, q 2, q 3, inc 0 1 (by decide), inc 1 4 (by decide), inc 4 5 (by decide), inc 0 2 (by decide), inc 2 3 (by decide), inc 3 5 (by decide), (sign 0 1 4 (by decide) (by decide)).trans h1, (sign 1 4 5 (by decide) (by decide)).trans h4, (sign 0 2 3 (by decide) (by decide)).trans h2, (sign 2 3 5 (by decide) (by decide)).trans h3⟩))
      · cases h4 : g (q 0) (q 4) (q 5)
        · exact Or.inr (Or.inr (Or.inl ⟨q 0, q 5, q 1, q 3, q 2, q 4, inc 0 1 (by decide), inc 1 3 (by decide), inc 3 5 (by decide), inc 0 2 (by decide), inc 2 4 (by decide), inc 4 5 (by decide), (sign 0 1 3 (by decide) (by decide)).trans h1, (sign 1 3 5 (by decide) (by decide)).trans h3, (sign 0 2 4 (by decide) (by decide)).trans h2, (sign 2 4 5 (by decide) (by decide)).trans h4⟩))
        · exact Or.inl ⟨q 0, q 1, q 3, q 4, q 5, inc 0 1 (by decide), inc 1 3 (by decide), inc 3 4 (by decide), inc 4 5 (by decide), (sign 0 1 3 (by decide) (by decide)).trans h1, (sign 1 3 4 (by decide) (by decide)).trans h3, (sign 3 4 5 (by decide) (by decide)).trans h4⟩
    · cases h3 : g (q 0) (q 3) (q 5)
      · cases h4 : g (q 0) (q 4) (q 5)
        · exact Or.inr (Or.inr (Or.inl ⟨q 0, q 5, q 1, q 2, q 3, q 4, inc 0 1 (by decide), inc 1 2 (by decide), inc 2 5 (by decide), inc 0 3 (by decide), inc 3 4 (by decide), inc 4 5 (by decide), (sign 0 1 2 (by decide) (by decide)).trans h1, (sign 1 2 5 (by decide) (by decide)).trans h2, (sign 0 3 4 (by decide) (by decide)).trans h3, (sign 3 4 5 (by decide) (by decide)).trans h4⟩))
        · exact Or.inl ⟨q 0, q 1, q 2, q 4, q 5, inc 0 1 (by decide), inc 1 2 (by decide), inc 2 4 (by decide), inc 4 5 (by decide), (sign 0 1 2 (by decide) (by decide)).trans h1, (sign 1 2 4 (by decide) (by decide)).trans h2, (sign 2 4 5 (by decide) (by decide)).trans h4⟩
      · cases h4 : g (q 0) (q 4) (q 5)
        · exact Or.inl ⟨q 0, q 1, q 2, q 3, q 5, inc 0 1 (by decide), inc 1 2 (by decide), inc 2 3 (by decide), inc 3 5 (by decide), (sign 0 1 2 (by decide) (by decide)).trans h1, (sign 1 2 3 (by decide) (by decide)).trans h2, (sign 2 3 5 (by decide) (by decide)).trans h3⟩
        · exact Or.inl ⟨q 0, q 1, q 2, q 3, q 5, inc 0 1 (by decide), inc 1 2 (by decide), inc 2 3 (by decide), inc 3 5 (by decide), (sign 0 1 2 (by decide) (by decide)).trans h1, (sign 1 2 3 (by decide) (by decide)).trans h2, (sign 2 3 5 (by decide) (by decide)).trans h3⟩

end W386Planar
