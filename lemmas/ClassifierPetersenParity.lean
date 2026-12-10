import Mathlib

/-!
# A local obstruction to nontrivial Petersen double covers

The first theorem isolates the graph-theoretic square obstruction at a
pair of adjacent edges. The second is the parity argument: it assumes only
the explicit consequences of the square test needed for four pentagons.
The passage from an incidence geometry to these coordinates is separate.
-/

namespace Cage70.PetersenParity

/-- A paired lifted point has no way to leave its two-element fiber if
the two alternative base edges of its color are both excluded. In that
case it must be paired with its twin. -/
theorem twin_of_blocked {α : Type*} (mate : α → α) (x x' y y' z z' : α)
    (choices : mate x = x' ∨ mate x = y ∨ mate x = y' ∨ mate x = z ∨ mate x = z')
    (noY : mate x ≠ y ∧ mate x ≠ y') (noZ : mate x ≠ z ∧ mate x ≠ z') :
    mate x = x' := by
  rcases choices with h | h | h | h | h
  · exact h
  · exact (noY.1 h).elim
  · exact (noY.2 h).elim
  · exact (noZ.1 h).elim
  · exact (noZ.2 h).elim

/-- A three-edge path obstructs the proposed mate edge. Here the relation
is point collinearity and `square` is the uniqueness of common neighbors. -/
theorem block_by_path {α : Type*} (L : α → α → Prop)
    (square : ∀ x y a b, x ≠ y → L x a → L y a → L x b → L y b → a = b)
    {x a y b : α} (hxy : x ≠ y) (hab : a ≠ b)
    (hxa : L x a) (hya : L y a) (hyb : L y b) : ¬ L x b :=
  fun hxb => hab (square x y a b hxy hxa hya hxb hyb)

/-- The two edges in question meet at one base vertex. A and B indicate
whether each of the two lifted points can take a mate from either of
the two other same-color fibers. If all four choices fail then the
twin matches and the two transversal edges would be a square. -/
theorem adjacent_alternative {α : Type*} (L : α → α → Prop)
    (square : ∀ x y a b, x ≠ y → L x a → L y a → L x b → L y b → a = b)
    {x x' y y' : α} (hne : x ≠ y') (hne' : y ≠ x')
    (front : L x y) (back : L y' x') (A B C D : Prop)
    (twinX : ¬ A → ¬ B → L x x') (twinY : ¬ C → ¬ D → L y' y) :
    A ∨ B ∨ C ∨ D := by
  by_contra bad
  push Not at bad
  exact hne' (square x y' y x' hne front (twinY bad.2.2.1 bad.2.2.2)
    (twinX bad.1 bad.2.1) back)

abbrev Bit := ZMod 2

/-- Name a chosen outer pentagon's edges Aᵢ, its spokes Bᵢ, and its
inner edges Cᵢ (inner i to inner i+2). The three overlap pentagons are
X = A₀ B₁ C₁ C₃ B₀, Y = B₀ C₃ B₃ A₃ A₄, Z = B₃ A₂ A₁ B₁ C₁.
Each odd pentagon blocks any pairing of a spoke with the opposite
pentagon edge. M e f means that such a pairing exists for edges e,f.
All hypotheses are local and explicitly displayed. -/
theorem outer_even {E : Type*} (A B C : Fin 5 → E) (v : E → Bit)
    (M : E → E → Prop)
    (adjX : M (B 0) (A 2) ∨ M (B 0) (C 4) ∨ M (A 4) (B 2) ∨ M (A 4) (C 1))
    (adjY : M (A 3) (B 1) ∨ M (A 3) (C 0) ∨ M (A 4) (B 2) ∨ M (A 4) (C 1))
    (adjZ : M (A 1) (B 4) ∨ M (A 1) (C 3) ∨ M (A 2) (B 0) ∨ M (A 2) (C 4))
    (outer : v (A 0) + v (A 1) + v (A 2) + v (A 3) + v (A 4) ≠ 0 →
      ¬ M (B 0) (A 2) ∧ ¬ M (A 4) (B 2) ∧ ¬ M (A 3) (B 1) ∧
      ¬ M (A 1) (B 4) ∧ ¬ M (A 2) (B 0))
    (oddX : v (A 0) + v (B 1) + v (C 1) + v (C 3) + v (B 0) ≠ 0 →
      ¬ M (B 0) (C 4) ∧ ¬ M (A 4) (C 1))
    (oddY : v (B 0) + v (C 3) + v (B 3) + v (A 3) + v (A 4) ≠ 0 →
      ¬ M (A 3) (C 0) ∧ ¬ M (A 4) (C 1))
    (oddZ : v (B 3) + v (A 2) + v (A 1) + v (B 1) + v (C 1) ≠ 0 →
      ¬ M (A 1) (C 3) ∧ ¬ M (A 2) (C 4)) :
    v (A 0) + v (A 1) + v (A 2) + v (A 3) + v (A 4) = 0 := by
  by_contra odd
  obtain ⟨o1, o2, o3, o4, o5⟩ := outer odd
  have hx : v (A 0) + v (B 1) + v (C 1) + v (C 3) + v (B 0) = 0 := by
    by_contra bad
    obtain ⟨x1, x2⟩ := oddX bad
    exact adjX.elim o1 (fun h => h.elim x1 (fun g => g.elim o2 x2))
  have hy : v (B 0) + v (C 3) + v (B 3) + v (A 3) + v (A 4) = 0 := by
    by_contra bad
    obtain ⟨y1, y2⟩ := oddY bad
    exact adjY.elim o3 (fun h => h.elim y1 (fun g => g.elim o2 y2))
  have hz : v (B 3) + v (A 2) + v (A 1) + v (B 1) + v (C 1) = 0 := by
    by_contra bad
    obtain ⟨z1, z2⟩ := oddZ bad
    exact adjZ.elim o4 (fun h => h.elim z1 (fun g => g.elim o5 z2))
  have h2 : (2 : Bit) = 0 := by decide
  apply odd
  linear_combination hx + hy + hz - (v (B 0) + v (B 1) + v (B 3) + v (C 1) + v (C 3)) * h2

end Cage70.PetersenParity

#print axioms Cage70.PetersenParity.block_by_path
#print axioms Cage70.PetersenParity.adjacent_alternative
#print axioms Cage70.PetersenParity.outer_even
