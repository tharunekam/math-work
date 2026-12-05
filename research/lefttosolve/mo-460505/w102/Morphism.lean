import HullPlane

namespace OMA.S_mo_460505.Morphism

open PlaneIntersection

variable {S T : Type} {L : Set (Set S)} {M : Set (Set T)}
variable {P C : Set S}

/-- A map of linear spaces pulls back closed sets to closed sets. -/
def ClosedPreimages (L : Set (Set S)) (M : Set (Set T)) (f : S → T) : Prop :=
  ∀ D : Set T, IsClosed M D → IsClosed L (f ⁻¹' D)

theorem singleton_isClosed (M : Set (Set T)) (t : T) : IsClosed M {t} := by
  intro ℓ hℓ x hx y hy hxy
  exact (hxy ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim

theorem inter_isClosed {A B : Set S} (hA : IsClosed L A) (hB : IsClosed L B) :
    IsClosed L (A ∩ B) := by
  intro ℓ hℓ x hx y hy hxy hxℓ hyℓ w hw
  exact ⟨hA ℓ hℓ x hx.1 y hy.1 hxy hxℓ hyℓ hw,
    hB ℓ hℓ x hx.2 y hy.2 hxy hxℓ hyℓ hw⟩

private theorem singleton_collinear (hL : IsLinearSpace L) (hP : IsPlane L P) (x : S) :
    Collinear L {x} := by
  obtain ⟨a, b, c, hab, _⟩ := hP
  have hx : ∃ w : S, x ≠ w := by
    by_cases h : x = a
    · exact ⟨b, by simpa only [h] using hab⟩
    · exact ⟨a, h⟩
  obtain ⟨w, hxw⟩ := hx
  obtain ⟨ℓ, ⟨hℓ, hxℓ, _⟩, _⟩ := hL.2 x w hxw
  exact ⟨ℓ, hℓ, Set.singleton_subset_iff.mpr hxℓ⟩

/-- Every proper closed subset of a plane is contained in a line, including
the empty and singleton subsets. -/
theorem proper_closed_collinear [Finite S] (hL : IsLinearSpace L) (hb : IsBalanced L)
    (hP : IsPlane L P) (hC : IsClosed L C) (hCP : C ⊂ P) : Collinear L C := by
  rcases C.subsingleton_or_nontrivial with hs | ⟨x, hx, y, hy, hxy⟩
  · rcases hs.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
    · obtain ⟨a, b, c, hab, _⟩ := hP
      obtain ⟨ℓ, hℓ, _⟩ := hL.2 a b hab
      exact ⟨ℓ, hℓ.1, Set.empty_subset ℓ⟩
    · exact singleton_collinear hL hP x
  · obtain ⟨ℓ, ⟨hℓ, hxℓ, hyℓ⟩, hu⟩ := hL.2 x y hxy
    by_cases hCl : C ⊆ ℓ
    · exact ⟨ℓ, hℓ, hCl⟩
    obtain ⟨z, hz, hzℓ⟩ := Set.not_subset.mp hCl
    have hxz : x ≠ z := fun e => hzℓ (e ▸ hxℓ)
    have hyz : y ≠ z := fun e => hzℓ (e ▸ hyℓ)
    have hn : ¬ Collinear L {x, y, z} := by
      rintro ⟨m, hm, ht⟩
      have hmℓ := hu m ⟨hm, ht (by simp), ht (by simp)⟩
      exact hzℓ (hmℓ ▸ ht (show z ∈ ({x, y, z} : Set S) by simp))
    let R := hull L {x, y, z}
    have hR : IsPlane L R := ⟨x, y, z, hxy, hxz, hyz, hn, rfl⟩
    have hRC : R ⊆ C := hull_subset_closed
      (Set.insert_subset hx (Set.insert_subset hy (Set.singleton_subset_iff.mpr hz))) hC
    have hRP : R = P := Set.eq_of_subset_of_ncard_le (hRC.trans hCP.1) (hb.2 P R hP hR).le
    exact (hCP.2 (hRP ▸ hRC)).elim

theorem proper_closed_ncard_le [Finite S] (hL : IsLinearSpace L) (hb : IsBalanced L)
    (hP : IsPlane L P) (hC : IsClosed L C) (hCP : C ⊂ P)
    {k : ℕ} (hk : ∀ ℓ ∈ L, ℓ.ncard ≤ k) : C.ncard ≤ k := by
  obtain ⟨ℓ, hℓ, hCℓ⟩ := proper_closed_collinear hL hb hP hC hCP
  exact (Set.ncard_le_ncard hCℓ).trans (hk ℓ hℓ)

/-- On a plane where f is nonconstant, each fibre is proper and has at most
as many points as a largest source line. -/
theorem fibre_ncard_le [Finite S] (hL : IsLinearSpace L) (hb : IsBalanced L)
    (hP : IsPlane L P) {f : S → T} (hf : ClosedPreimages L M f)
    (hn : ∃ a ∈ P, ∃ b ∈ P, f a ≠ f b) {k : ℕ} (hk : ∀ ℓ ∈ L, ℓ.ncard ≤ k) (y : T) :
    (P ∩ f ⁻¹' {y}).ncard ≤ k := by
  apply proper_closed_ncard_le hL hb hP
    (inter_isClosed (plane_isClosed hP) (hf {y} (singleton_isClosed M y))) _ hk
  refine ⟨Set.inter_subset_left, ?_⟩
  intro hh
  obtain ⟨a, ha, b, hbp, hne⟩ := hn
  have hay : f a = y := Set.mem_singleton_iff.mp (hh ha).2
  have hby : f b = y := Set.mem_singleton_iff.mp (hh hbp).2
  exact hne (hay.trans hby.symm)

/-- If the image lies in D, the points of P are partitioned into at most
|D| fibres of size at most k. -/
theorem plane_ncard_le_image_bound [Finite S] [Finite T] (hL : IsLinearSpace L)
    (hb : IsBalanced L) (hP : IsPlane L P) {f : S → T} (hf : ClosedPreimages L M f)
    (hn : ∃ a ∈ P, ∃ b ∈ P, f a ≠ f b) {k : ℕ} (hk : ∀ ℓ ∈ L, ℓ.ncard ≤ k)
    {D : Set T} (hD : Set.MapsTo f P D) : P.ncard ≤ D.ncard * k := by
  classical
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite T
  by_contra h
  have hgt : D.toFinset.card * k < P.toFinset.card := by
    simpa only [← Set.ncard_eq_toFinset_card'] using (Nat.lt_of_not_ge h)
  have hm : ∀ a ∈ P.toFinset, f a ∈ D.toFinset := by
    intro a ha
    exact Set.mem_toFinset.mpr (hD (Set.mem_toFinset.mp ha))
  obtain ⟨y, _, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm hgt
  have he : P.toFinset.filter (fun a => f a = y) = (P ∩ f ⁻¹' {y}).toFinset := by
    ext a
    simp
  rw [he, ← Set.ncard_eq_toFinset_card'] at hy
  exact (Nat.not_lt_of_ge (fibre_ncard_le hL hb hP hf hn hk y)) hy

/-- For a common line-size bound k, a nonconstant plane-to-line map
that pulls closed sets back to closed sets forces |P| ≤ k². -/
theorem plane_to_line_bound [Finite S] [Finite T] (hL : IsLinearSpace L)
    (hb : IsBalanced L) (hP : IsPlane L P) {f : S → T} (hf : ClosedPreimages L M f)
    (hn : ∃ a ∈ P, ∃ b ∈ P, f a ≠ f b) {k : ℕ} (hk : ∀ ℓ ∈ L, ℓ.ncard ≤ k)
    (himage : ∃ ℓ ∈ M, ℓ.ncard ≤ k ∧ Set.MapsTo f P ℓ) : P.ncard ≤ k ^ 2 := by
  obtain ⟨ℓ, _, hℓk, him⟩ := himage
  calc
    P.ncard ≤ ℓ.ncard * k := plane_ncard_le_image_bound hL hb hP hf hn hk him
    _ ≤ k * k := Nat.mul_le_mul_right k hℓk
    _ = k ^ 2 := (pow_two k).symm


theorem line_isClosed (hM : IsLinearSpace M) {m : Set T} (hm : m ∈ M) : IsClosed M m := by
  intro ℓ hℓ x hxm y hym hxy hxℓ hyℓ
  have he : ℓ = m := (hM.2 x y hxy).unique ⟨hℓ, hxℓ, hyℓ⟩ ⟨hm, hxm, hym⟩
  exact he.subset

/-- On a plane with more than k² points, a map preserving closed preimages
between spaces of line size at most k is either injective or constant. -/
theorem injective_or_constant_on_large_plane [Finite S] [Finite T]
    (hL : IsLinearSpace L) (hb : IsBalanced L) (hP : IsPlane L P)
    (hM : IsLinearSpace M) {f : S → T} (hf : ClosedPreimages L M f)
    {k : ℕ} (hs : ∀ ℓ ∈ L, ℓ.ncard ≤ k) (ht : ∀ m ∈ M, m.ncard ≤ k)
    (hlarge : k ^ 2 < P.ncard) :
    Set.InjOn f P ∨ ∀ a ∈ P, ∀ b ∈ P, f a = f b := by
  classical
  by_cases hn : ∃ a ∈ P, ∃ b ∈ P, f a ≠ f b
  · left
    intro x hx y hy hfx
    by_contra hxy
    obtain ⟨a, ha, b, hbP, hab⟩ := hn
    have hex : ∃ z ∈ P, f x ≠ f z := by
      by_cases hxa : f x = f a
      · exact ⟨b, hbP, fun hxb => hab (hxa.symm.trans hxb)⟩
      · exact ⟨a, ha, hxa⟩
    obtain ⟨z, hz, hxz⟩ := hex
    obtain ⟨m, ⟨hm, hxm, hzm⟩, _⟩ := hM.2 (f x) (f z) hxz
    let C := P ∩ f ⁻¹' m
    have hC : IsClosed L C := inter_isClosed (plane_isClosed hP) (hf m (line_isClosed hM hm))
    have hCP : C ⊆ P := Set.inter_subset_left
    have hxC : x ∈ C := ⟨hx, hxm⟩
    have hym : f y ∈ m := by
      rw [← hfx]
      exact hxm
    have hyC : y ∈ C := ⟨hy, hym⟩
    have hzC : z ∈ C := ⟨hz, hzm⟩
    have hEq : C = P := by
      by_contra hnEq
      have hproper : C ⊂ P := Set.ssubset_iff_subset_ne.mpr ⟨hCP, hnEq⟩
      obtain ⟨ℓ, hℓ, hCℓ⟩ := proper_closed_collinear hL hb hP hC hproper
      have hfibre := hf {f x} (singleton_isClosed M (f x))
      have hxF : x ∈ f ⁻¹' {f x} := Set.mem_singleton (f x)
      have hyF : y ∈ f ⁻¹' {f x} := Set.mem_singleton_iff.mpr hfx.symm
      have hℓF := hfibre ℓ hℓ x hxF y hyF hxy (hCℓ hxC) (hCℓ hyC)
      exact hxz (Set.mem_singleton_iff.mp (hℓF (hCℓ hzC))).symm
    have him : Set.MapsTo f P m := by
      intro w hw
      have hwC : w ∈ C := hEq.symm ▸ hw
      exact hwC.2
    have hbound := plane_to_line_bound hL hb hP hf ⟨a, ha, b, hbP, hab⟩ hs ⟨m, hm, ht m hm, him⟩
    exact (Nat.not_le_of_gt hlarge) hbound
  · right
    intro a ha b hbP
    by_contra hab
    exact hn ⟨a, ha, b, hbP, hab⟩

end OMA.S_mo_460505.Morphism
