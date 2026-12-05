import OMAStatements.S_mo_460505

namespace OMA.S_mo_460505

namespace PlaneIntersection

variable {S : Type} {L : Set (Set S)} {P Q : Set S}

theorem hull_subset_closed {A C : Set S} (hAC : A ⊆ C) (hC : IsClosed L C) :
    hull L A ⊆ C :=
  Set.sInter_subset_of_mem ⟨hAC, hC⟩

theorem hull_isClosed (A : Set S) : IsClosed L (hull L A) := by
  intro ℓ hℓ x hx y hy hxy hxℓ hyℓ w hw
  apply Set.mem_sInter.mpr
  intro C hC
  exact hC.2 ℓ hℓ x (Set.mem_sInter.mp hx C hC) y (Set.mem_sInter.mp hy C hC)
    hxy hxℓ hyℓ hw

theorem plane_isClosed (hP : IsPlane L P) : IsClosed L P := by
  obtain ⟨a, b, c, _, _, _, _, rfl⟩ := hP
  exact hull_isClosed _

/-- In a finite balanced space, three noncollinear common points determine both planes. -/
theorem planes_eq_of_shared_triple [Finite S] (hb : IsBalanced L)
    (hP : IsPlane L P) (hQ : IsPlane L Q) {x y z : S}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hn : ¬ Collinear L {x, y, z})
    (hTP : ({x, y, z} : Set S) ⊆ P) (hTQ : ({x, y, z} : Set S) ⊆ Q) : P = Q := by
  let R := hull L {x, y, z}
  have hR : IsPlane L R := ⟨x, y, z, hxy, hxz, hyz, hn, rfl⟩
  have hRP : R = P := Set.eq_of_subset_of_ncard_le
    (hull_subset_closed hTP (plane_isClosed hP)) (hb.2 P R hP hR).le
  have hRQ : R = Q := Set.eq_of_subset_of_ncard_le
    (hull_subset_closed hTQ (plane_isClosed hQ)) (hb.2 Q R hQ hR).le
  exact hRP.symm.trans hRQ

/-- Two common points of distinct planes determine their entire intersection. -/
theorem intersection_is_unique_line [Finite S] (hL : IsLinearSpace L) (hb : IsBalanced L)
    (hP : IsPlane L P) (hQ : IsPlane L Q) (hne : P ≠ Q) {x y : S}
    (hxy : x ≠ y) (hx : x ∈ P ∩ Q) (hy : y ∈ P ∩ Q) :
    ∃! ℓ : Set S, ℓ ∈ L ∧ P ∩ Q = ℓ := by
  obtain ⟨ℓ, ⟨hℓ, hxℓ, hyℓ⟩, hu⟩ := hL.2 x y hxy
  have hℓP := plane_isClosed hP ℓ hℓ x hx.1 y hy.1 hxy hxℓ hyℓ
  have hℓQ := plane_isClosed hQ ℓ hℓ x hx.2 y hy.2 hxy hxℓ hyℓ
  have hi : P ∩ Q = ℓ := by
    apply Set.Subset.antisymm _ (Set.subset_inter hℓP hℓQ)
    intro z hz
    by_contra hzℓ
    have hxz : x ≠ z := fun h => hzℓ (h ▸ hxℓ)
    have hyz : y ≠ z := fun h => hzℓ (h ▸ hyℓ)
    have hn : ¬ Collinear L {x, y, z} := by
      rintro ⟨m, hm, ht⟩
      have hmℓ : m = ℓ := hu m ⟨hm, ht (by simp), ht (by simp)⟩
      exact hzℓ (hmℓ ▸ ht (show z ∈ ({x, y, z} : Set S) by simp))
    apply hne (planes_eq_of_shared_triple hb hP hQ hxy hxz hyz hn ?_ ?_)
    · simpa only [Set.insert_subset_iff, Set.singleton_subset_iff] using (show x ∈ P ∧ y ∈ P ∧ z ∈ P from ⟨hx.1, hy.1, hz.1⟩)
    · simpa only [Set.insert_subset_iff, Set.singleton_subset_iff] using (show x ∈ Q ∧ y ∈ Q ∧ z ∈ Q from ⟨hx.2, hy.2, hz.2⟩)
  exact ⟨ℓ, ⟨hℓ, hi⟩, fun _ hm => hm.2.symm.trans hi⟩


theorem subset_hull (A : Set S) : A ⊆ hull L A := by
  intro a ha
  exact Set.mem_sInter.mpr fun _C hC => hC.1 ha

/-- The planes through a line cover each point outside that line exactly once. -/
theorem unique_plane_through_line_and_point [Finite S] (hL : IsLinearSpace L)
    (hb : IsBalanced L) {ℓ : Set S} (hℓ : ℓ ∈ L) {z : S} (hz : z ∉ ℓ) :
    ∃! P : Set S, IsPlane L P ∧ ℓ ⊆ P ∧ z ∈ P := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hL.1 ℓ hℓ
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  have hyz : y ≠ z := fun h => hz (h ▸ hy)
  have hn : ¬ Collinear L {x, y, z} := by
    rintro ⟨m, hm, hT⟩
    have hml := (hL.2 x y hxy).unique
      (show m ∈ L ∧ x ∈ m ∧ y ∈ m from ⟨hm, hT (by simp), hT (by simp)⟩)
      (show ℓ ∈ L ∧ x ∈ ℓ ∧ y ∈ ℓ from ⟨hℓ, hx, hy⟩)
    exact hz (hml ▸ hT (show z ∈ ({x, y, z} : Set S) by simp))
  let R := hull L {x, y, z}
  have hR : IsPlane L R := ⟨x, y, z, hxy, hxz, hyz, hn, rfl⟩
  have hTR : ({x, y, z} : Set S) ⊆ R := subset_hull _
  have hℓR : ℓ ⊆ R := plane_isClosed hR ℓ hℓ x (hTR (by simp)) y (hTR (by simp)) hxy hx hy
  refine ⟨R, ⟨hR, hℓR, hTR (by simp)⟩, ?_⟩
  rintro Q ⟨hQ, hℓQ, hzQ⟩
  apply planes_eq_of_shared_triple hb hQ hR hxy hxz hyz hn _ hTR
  exact Set.insert_subset (hℓQ hx) (Set.insert_subset (hℓQ hy) (Set.singleton_subset_iff.mpr hzQ))

end PlaneIntersection
end OMA.S_mo_460505
