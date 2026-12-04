module

public import OddSupports

@[expose] public section
namespace JSP801
open Finset

/-- A coordinate is required precisely when it belongs to every signed support. -/
theorem required_iff_all_supports {D : Finset ℤ} {x b : ℤ} :
    (¬ TernaryRep (D.erase b) x) ↔
    ∀ P Q : Finset ℤ, P ⊆ D → Q ⊆ D → Disjoint P Q → x = P.sum id - Q.sum id →
      b ∈ P ∪ Q := by
  classical
  constructor
  · intro h P Q hP hQ hdis e
    by_contra missing
    have noP : b ∉ P := fun h ↦ missing (Finset.mem_union_left Q h)
    have noQ : b ∉ Q := fun h ↦ missing (Finset.mem_union_right P h)
    exact h ⟨P,Q,Finset.subset_erase.mpr ⟨hP,noP⟩,Finset.subset_erase.mpr ⟨hQ,noQ⟩,hdis,e⟩
  · rintro all ⟨P,Q,hP,hQ,hdis,e⟩
    have p := Finset.subset_erase.mp hP
    have q := Finset.subset_erase.mp hQ
    exact (Finset.mem_union.mp (all P Q p.1 q.1 hdis e)).elim p.2 q.2

/-- For a five-generator odd basis it suffices to check the triple supports.
Full-support representations already contain every basis element. -/
theorem MaximumSumBasis.lt_of_all_triples {A D : Finset ℤ} (basis : MaximumSumBasis A D)
    (cardD : D.card = 5) (positive : ∀ a ∈ A, 0 < a) (odd : ∀ a ∈ A, a % 2 = 1)
    {x b : ℤ} (hxA : x ∈ A) (hxD : x ∉ D) (hb : b ∈ D)
    (common : ∀ P Q : Finset ℤ, P ⊆ D → Q ⊆ D → Disjoint P Q →
      x = P.sum id - Q.sum id → P.card + Q.card = 3 → b ∈ P ∪ Q) : x < b := by
  apply basis.lt_of_required hxA hxD hb
  apply required_iff_all_supports.mpr
  intro P Q hP hQ hd e
  rcases support_three_or_five basis.subset hxA hxD cardD positive odd hP hQ hd e with h3 | h5
  · exact common P Q hP hQ hd e h3
  · have sub := Finset.union_subset hP hQ
    have eq : P ∪ Q = D := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_union_of_disjoint hd,cardD,h5])
    exact eq ▸ hb

/-- Among signed representations on one ordered triple, exactly the triangle
remainder and its sign change can have magnitude smaller than the least entry. -/
theorem triangle_remainder {a b c x sa sb sc : ℤ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hx : 0 < x) (bound : x < a) (e : x = sa*a + sb*b + sc*c)
    (asign : sa = 1 ∨ sa = -1) (bsign : sb = 1 ∨ sb = -1) (csign : sc = 1 ∨ sc = -1) :
    x = a+b-c ∨ x = c-a-b := by
  rcases asign with rfl | rfl <;> rcases bsign with rfl | rfl <;> rcases csign with rfl | rfl <;>
    omega

#print axioms required_iff_all_supports
#print axioms MaximumSumBasis.lt_of_all_triples
#print axioms triangle_remainder
end JSP801
