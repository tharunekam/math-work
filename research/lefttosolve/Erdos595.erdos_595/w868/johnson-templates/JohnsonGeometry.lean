import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace W868.JohnsonGeometry

universe u
variable {α : Type u}

/-- Among points of A outside B there is at most one. -/
def OneOutside (A B : Set α) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ A → x ∉ B → y ∈ A → y ∉ B → x = y

def Swap (A B : Set α) : Prop :=
  (∃ a, a ∈ A ∧ a ∉ B) ∧ (∃ b, b ∈ B ∧ b ∉ A) ∧ OneOutside A B ∧ OneOutside B A

/-- The point outside the union forces a triangle of one-point replacements
to live in a single star, without any finite-cardinality hypothesis. -/
theorem escape_forces_star {A B C : Set α} (ab : Swap A B) (ac : Swap A C)
    (bc : Swap B C) {z : α} (zc : z ∈ C) (za : z ∉ A) (zb : z ∉ B) :
    ∃ a b, A = insert a (A ∩ B) ∧ B = insert b (A ∩ B) ∧
      C = insert z (A ∩ B) ∧ a ∉ A ∩ B ∧ b ∉ A ∩ B ∧ z ∉ A ∩ B := by
  classical
  obtain ⟨⟨a, aa, an⟩, ⟨b, bb, bn⟩, uab, uba⟩ := ab
  have anc : a ∉ C := fun ca => za ((bc.2.2.2 ca an zc zb) ▸ aa)
  have overlap {x : α} (xa : x ∈ A) (xb : x ∈ B) : x ∈ C := by
    by_contra no
    exact an ((ac.2.2.1 xa no aa anc) ▸ xb)
  refine ⟨a, b, ?_, ?_, ?_, fun h => an h.2, fun h => bn h.1, fun h => za h.1⟩
  · ext x
    change x ∈ A ↔ x = a ∨ (x ∈ A ∧ x ∈ B)
    constructor
    · intro hx
      by_cases hy : x ∈ B
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inl (uab hx hy aa an)
    · rintro (rfl | h)
      · exact aa
      · exact h.1
  · ext x
    change x ∈ B ↔ x = b ∨ (x ∈ A ∧ x ∈ B)
    constructor
    · intro hx
      by_cases hy : x ∈ A
      · exact Or.inr ⟨hy, hx⟩
      · exact Or.inl (uba hx hy bb bn)
    · rintro (rfl | h)
      · exact bb
      · exact h.2
  · ext x
    change x ∈ C ↔ x = z ∨ (x ∈ A ∧ x ∈ B)
    constructor
    · intro hx
      by_cases same : x = z
      · exact Or.inl same
      · right
        constructor
        · by_contra n
          exact same (ac.2.2.2 hx n zc za)
        · by_contra n
          exact same (bc.2.2.2 hx n zc zb)
    · rintro (rfl | h)
      · exact zc
      · exact overlap h.1 h.2

/-- A graph of one-point swaps with bipartite stars has no triangle crossing
two tops. With k-element vertices this puts every triangle in one (k+1)-set. -/
theorem common_neighbor_in_top (E : Set α → Set α → Prop)
    (move : ∀ ⦃A B⦄, E A B → Swap A B)
    (star : ∀ S : Set α, ∃ tag : α → Bool, ∀ x y, x ∉ S → y ∉ S →
      E (insert x S) (insert y S) → tag x ≠ tag y)
    {A B C : Set α} (ab : E A B) (ac : E A C) (bc : E B C) : C ⊆ A ∪ B := by
  classical
  intro z zc
  by_contra no
  have za : z ∉ A := fun h => no (Or.inl h)
  have zb : z ∉ B := fun h => no (Or.inr h)
  obtain ⟨a, b, ha, hb, hc, na, nb, nz⟩ :=
    escape_forces_star (move ab) (move ac) (move bc) zc za zb
  obtain ⟨tag, separated⟩ := star (A ∩ B)
  have ab' := separated a b na nb (by rw [← ha, ← hb]; exact ab)
  have ac' := separated a z na nz (by rw [← ha, ← hc]; exact ac)
  have bc' := separated b z nb nz (by rw [← hb, ← hc]; exact bc)
  exact (show ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False by decide)
    (tag a) (tag b) (tag z) ab' ac' bc'

/-- Zero-based rank in a finite ordered support. -/
def before [LinearOrder α] (S : Finset α) (x : α) : ℕ :=
  (S.filter (· < x)).card

theorem before_insert [LinearOrder α] (S : Finset α) (x y : α) (fresh : x ∉ S) :
    before (insert x S) y = if x < y then before S y + 1 else before S y := by
  classical
  by_cases h : x < y <;> simp [before, Finset.filter_insert, h, fresh]

/-- The two even omitted ranks give opposite parity in the common star.
The order x<y is the unique orientation of any distinct pair of insertions. -/
theorem even_holes_split_star [LinearOrder α] (S : Finset α) {x y : α}
    (hx : x ∉ S) (hy : y ∉ S) (lt : x < y)
    (ex : Even (before (insert x (insert y S)) x))
    (ey : Even (before (insert x (insert y S)) y)) :
    before S x % 2 ≠ before S y % 2 := by
  classical
  have f : x ∉ insert y S := by simp [lt.ne, hx]
  have xx : before (insert x (insert y S)) x = before S x := by
    rw [before_insert _ _ _ f, before_insert _ _ _ hy]
    simp [not_lt_of_ge lt.le]
  have yy : before (insert x (insert y S)) y = before S y + 1 := by
    rw [before_insert _ _ _ f, before_insert _ _ _ hy]
    simp [lt]
  rw [xx] at ex
  rw [yy] at ey
  obtain ⟨a, ha⟩ := ex
  obtain ⟨b, hb⟩ := ey
  omega

end W868.JohnsonGeometry

#print axioms W868.JohnsonGeometry.escape_forces_star
#print axioms W868.JohnsonGeometry.common_neighbor_in_top
#print axioms W868.JohnsonGeometry.before_insert
#print axioms W868.JohnsonGeometry.even_holes_split_star
