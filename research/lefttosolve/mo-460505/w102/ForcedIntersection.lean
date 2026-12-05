import HullPlane

namespace OMA.S_mo_460505.ForcedIntersection

open PlaneIntersection

variable {S : Type} [Finite S] {L : Set (Set S)} {P Q A B : Set S} {m : ℕ}

/-- Fragments whose joint hull is oversized belong to distinct planes. Two points
shared by the fragments then determine the unique line containing their overlap. -/
theorem shared_line_of_large_hull (hL : IsLinearSpace L) (hb : IsBalanced L)
    (hP : IsPlane L P) (hQ : IsPlane L Q) (hAP : A ⊆ P) (hBQ : B ⊆ Q)
    (size : P.ncard = m) (large : m < (hull L (A ∪ B)).ncard)
    {x y : S} (hxy : x ≠ y) (hx : x ∈ A ∩ B) (hy : y ∈ A ∩ B) :
    ∃! ℓ : Set S, ℓ ∈ L ∧ A ∩ B ⊆ ℓ := by
  have distinct : P ≠ Q := by
    intro he
    have hBP : B ⊆ P := by simpa only [he] using hBQ
    have bounded_hull : hull L (A ∪ B) ⊆ P :=
      hull_subset_closed (Set.union_subset hAP hBP) (plane_isClosed hP)
    have bound := Set.ncard_le_ncard bounded_hull
    rw [size] at bound
    exact (Nat.not_lt_of_ge bound) large
  have overlap : A ∩ B ⊆ P ∩ Q := fun _ h => ⟨hAP h.1, hBQ h.2⟩
  obtain ⟨ℓ, ⟨hℓ, he⟩, _⟩ := intersection_is_unique_line hL hb hP hQ distinct hxy
    (overlap hx) (overlap hy)
  have on_line : A ∩ B ⊆ ℓ := overlap.trans he.subset
  refine ⟨ℓ, ⟨hℓ, on_line⟩, ?_⟩
  rintro d ⟨hd, hsub⟩
  exact (hL.2 x y hxy).unique ⟨hd, hsub hx, hsub hy⟩ ⟨hℓ, on_line hx, on_line hy⟩

/-- The points already present in the two fragments can certify oversizedness. -/
theorem shared_line (hL : IsLinearSpace L) (hb : IsBalanced L)
    (hP : IsPlane L P) (hQ : IsPlane L Q) (hAP : A ⊆ P) (hBQ : B ⊆ Q)
    (size : P.ncard = m) (large : m < (A ∪ B).ncard)
    {x y : S} (hxy : x ≠ y) (hx : x ∈ A ∩ B) (hy : y ∈ A ∩ B) :
    ∃! ℓ : Set S, ℓ ∈ L ∧ A ∩ B ⊆ ℓ :=
  shared_line_of_large_hull hL hb hP hQ hAP hBQ size
    (large.trans_le (Set.ncard_le_ncard (subset_hull (L := L) (A ∪ B)))) hxy hx hy

/-- Once the joint hull exceeds one plane, a third shared point must lie on
the line through the chosen common pair. -/
theorem shared_triple_collinear_of_large_hull (hL : IsLinearSpace L) (hb : IsBalanced L)
    (hP : IsPlane L P) (hQ : IsPlane L Q) (hAP : A ⊆ P) (hBQ : B ⊆ Q)
    (size : P.ncard = m) (large : m < (hull L (A ∪ B)).ncard)
    {x y z : S} (hxy : x ≠ y) (hx : x ∈ A ∩ B) (hy : y ∈ A ∩ B) (hz : z ∈ A ∩ B) :
    Collinear L {x, y, z} := by
  obtain ⟨ℓ, ⟨hℓ, hsub⟩, _⟩ := shared_line_of_large_hull hL hb hP hQ hAP hBQ size large hxy hx hy
  exact ⟨ℓ, hℓ, Set.insert_subset (hsub hx)
    (Set.insert_subset (hsub hy) (Set.singleton_subset_iff.mpr (hsub hz)))⟩

/-- Collinearity under the cardinality test on the original fragments. -/
theorem shared_triple_collinear (hL : IsLinearSpace L) (hb : IsBalanced L)
    (hP : IsPlane L P) (hQ : IsPlane L Q) (hAP : A ⊆ P) (hBQ : B ⊆ Q)
    (size : P.ncard = m) (large : m < (A ∪ B).ncard)
    {x y z : S} (hxy : x ≠ y) (hx : x ∈ A ∩ B) (hy : y ∈ A ∩ B) (hz : z ∈ A ∩ B) :
    Collinear L {x, y, z} :=
  shared_triple_collinear_of_large_hull hL hb hP hQ hAP hBQ size
    (large.trans_le (Set.ncard_le_ncard (subset_hull (L := L) (A ∪ B)))) hxy hx hy hz

#print axioms shared_line_of_large_hull
#print axioms shared_triple_collinear_of_large_hull
#print axioms shared_line
#print axioms shared_triple_collinear

end OMA.S_mo_460505.ForcedIntersection
