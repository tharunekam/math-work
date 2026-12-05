import CongruenceDiameter

namespace Erdos132.SeparatedDigits

open Erdos132.CollinearRare Erdos132.CongruenceDiameter Finset
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- If pair distances determine an ordered first-difference level and all
deeper lengths are smaller, then each occupied level contributes a rare
length. The separating alphabet can include arbitrary planar figures. -/
theorem card_le_alphabet_pow_rare {τ κ ι : Type*} [LinearOrder τ]
    [Fintype κ] [Nonempty κ] (A : Finset Plane) (level : ℝ → τ)
    (parentClass : τ → Plane → ι) (digit : τ → Plane → κ)
    (separate : ∀ x ∈ A, ∀ y ∈ A, x≠y →
      digit (level (dist x y)) x ≠ digit (level (dist x y)) y)
    (nested : ∀ x ∈ A, ∀ y ∈ A, x≠y → ∀ t,
      parentClass t x=parentClass t y ↔ t≤level (dist x y))
    (scale : ∀ d ∈ A.offDiag.image (fun e => dist e.1 e.2),
      ∀ e ∈ A.offDiag.image (fun q => dist q.1 q.2), level d<level e → e≤d) :
    A.card ≤ (Fintype.card κ)^(rareDistances A).card := by
  classical
  let D := A.offDiag.image fun e => dist e.1 e.2
  let J := D.image level
  let full (x : Plane) : (t : J) → κ := fun t => digit t.1 x
  have inj : Set.InjOn full (A : Set Plane) := by
    intro x hx y hy eq
    by_contra ne
    have hd : dist x y ∈ D := mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
    let t : J := ⟨level (dist x y),mem_image_of_mem level hd⟩
    exact separate x hx y hy ne (congrFun eq t)
  have cube : A.card ≤ (Fintype.card κ)^J.card := by
    have h : A.card ≤ (univ : Finset ((t : J) → κ)).card :=
      card_le_card_of_injOn full (fun _ _ => mem_univ _) inj
    simpa using h
  have sub : J ⊆ (rareDistances A).image level := by
    intro t ht
    let S := D.filter (fun d => level d=t)
    obtain ⟨d₀,hd₀,he₀⟩ := mem_image.mp ht
    have hs : S.Nonempty := ⟨d₀,mem_filter.mpr ⟨hd₀,he₀⟩⟩
    let d := S.max' hs
    have hm := mem_filter.mp (max'_mem S hs)
    have hd : d ∈ D := hm.1
    have eq : level d=t := hm.2
    have pos : 0<d := by
      obtain ⟨⟨x,y⟩,off,he⟩ := mem_image.mp hd
      change dist x y=d at he
      rw [←he]
      exact dist_pos.mpr (mem_offDiag.mp off).2.2
    have upper (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A)
        (same : parentClass t x=parentClass t y) : dist x y≤d := by
      by_cases ne : x=y
      · simpa only [ne,dist_self] using pos.le
      have realized : dist x y ∈ D := mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
      rcases ((nested x hx y hy ne t).mp same).eq_or_lt with sameLevel | deeper
      · exact le_max' S _ (mem_filter.mpr ⟨realized,sameLevel.symm⟩)
      · exact scale d hd _ realized (by rwa [eq])
    have inside (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A)
        (he : dist x y=d) : parentClass t x=parentClass t y := by
      have ne : x≠y := dist_pos.mp (by rwa [he])
      apply (nested x hx y hy ne t).mpr
      rw [he,eq]
    have bound := class_diameter_bound A (parentClass t) d pos upper inside
    exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,realized_pos hd,bound⟩,eq⟩
  exact cube.trans (Nat.pow_le_pow_right Fintype.card_pos ((card_le_card sub).trans card_image_le))

end Erdos132.SeparatedDigits

#print axioms Erdos132.SeparatedDigits.card_le_alphabet_pow_rare
