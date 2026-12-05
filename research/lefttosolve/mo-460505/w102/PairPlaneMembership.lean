import HullPlane

namespace OMA.S_mo_460505.PlaneIntersection

variable {S : Type} [Finite S] {L : Set (Set S)} {P Q ℓ : Set S}

/-- Two planes containing a line agree exactly when one contains an off-line point of the other. -/
theorem eq_iff_mem_of_common_line (hL : IsLinearSpace L) (hb : IsBalanced L)
    (hP : IsPlane L P) (hQ : IsPlane L Q) (hℓ : ℓ ∈ L)
    (hℓP : ℓ ⊆ P) (hℓQ : ℓ ⊆ Q) {z : S} (hzQ : z ∈ Q) (hzℓ : z ∉ ℓ) :
    P = Q ↔ z ∈ P := by
  constructor
  · intro he
    rw [he]
    exact hzQ
  · intro hzP
    exact (unique_plane_through_line_and_point hL hb hℓ hzℓ).unique
      ⟨hP, hℓP, hzP⟩ ⟨hQ, hℓQ, hzQ⟩

/-- For planes on a common line, the off-line point of either plane tests membership in the other. -/
theorem cross_membership_iff_of_common_line (hL : IsLinearSpace L) (hb : IsBalanced L)
    (hP : IsPlane L P) (hQ : IsPlane L Q) (hℓ : ℓ ∈ L)
    (hℓP : ℓ ⊆ P) (hℓQ : ℓ ⊆ Q) {u v : S}
    (huP : u ∈ P) (huℓ : u ∉ ℓ) (hvQ : v ∈ Q) (hvℓ : v ∉ ℓ) :
    v ∈ P ↔ u ∈ Q := by
  constructor
  · intro hvP
    have he := (eq_iff_mem_of_common_line hL hb hP hQ hℓ hℓP hℓQ hvQ hvℓ).mpr hvP
    rw [← he]
    exact huP
  · intro huQ
    have he := (eq_iff_mem_of_common_line hL hb hQ hP hℓ hℓQ hℓP huP huℓ).mpr huQ
    rw [← he]
    exact hvQ

/-- The cross-membership test only needs two shared points and one noncollinear witness in each plane. -/
theorem cross_membership_iff_of_shared_pair (hL : IsLinearSpace L) (hb : IsBalanced L)
    (hP : IsPlane L P) (hQ : IsPlane L Q) {x y u v : S} (hxy : x ≠ y)
    (hx : x ∈ P ∩ Q) (hy : y ∈ P ∩ Q) (huP : u ∈ P) (hvQ : v ∈ Q)
    (hnu : ¬ Collinear L {x, y, u}) (hnv : ¬ Collinear L {x, y, v}) :
    v ∈ P ↔ u ∈ Q := by
  obtain ⟨m, ⟨hm, hxm, hym⟩, _⟩ := hL.2 x y hxy
  have hmP := plane_isClosed hP m hm x hx.1 y hy.1 hxy hxm hym
  have hmQ := plane_isClosed hQ m hm x hx.2 y hy.2 hxy hxm hym
  have off {z : S} (hn : ¬ Collinear L {x, y, z}) : z ∉ m := by
    intro hzm
    exact hn ⟨m, hm, Set.insert_subset hxm
      (Set.insert_subset hym (Set.singleton_subset_iff.mpr hzm))⟩
  exact cross_membership_iff_of_common_line hL hb hP hQ hm hmP hmQ huP (off hnu) hvQ (off hnv)

end OMA.S_mo_460505.PlaneIntersection
