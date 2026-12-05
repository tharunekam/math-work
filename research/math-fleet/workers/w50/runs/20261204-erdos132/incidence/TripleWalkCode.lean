import TripleWalkDiameter

namespace Erdos132.TripleWalkCode

open Erdos132.CollinearRare Erdos132.TripleWalkDiameter Finset
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- If each class of lengths has a coordinate in a C-color separating code,
and every three-step walk for its greatest length stays in the class, then
n≤C^R. The walk palette and the colors used to separate sites may differ. -/
theorem card_le_colors_pow_rare {τ κ γ : Type*} [Fintype κ] [Nonempty κ]
    (A : Finset Plane) (label : ℝ → τ) (code : τ → Plane → κ)
    (palette : τ → Plane → γ) (H : ℝ → γ → γ → Prop)
    (symm : ∀ d, ∀ {a b}, H d a b → H d b a)
    (separate : ∀ x ∈ A, ∀ y ∈ A, x≠y → code (label (dist x y)) x≠code (label (dist x y)) y)
    (fits : ∀ d, ∀ x ∈ A, ∀ y ∈ A, dist x y=d →
      H d (palette (label d) x) (palette (label d) y))
    (stays : ∀ d, ∀ y ∈ A, ∀ z ∈ A, y≠z → ∀ a b,
      H d (palette (label d) y) a → H d a b → H d b (palette (label d) z) →
      label (dist y z)=label d) :
    A.card ≤ (Fintype.card κ)^(rareDistances A).card := by
  classical
  let D := A.offDiag.image fun e => dist e.1 e.2
  let J := D.image label
  let full (x : Plane) : (t : J) → κ := fun t => code t.1 x
  have inj : Set.InjOn full (A : Set Plane) := by
    intro x hx y hy eq
    by_contra ne
    have hd : dist x y ∈ D := mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
    let t : J := ⟨label (dist x y),mem_image_of_mem label hd⟩
    exact separate x hx y hy ne (congrFun eq t)
  have cube : A.card ≤ (Fintype.card κ)^J.card := by
    have h : A.card ≤ (univ : Finset ((t : J) → κ)).card :=
      card_le_card_of_injOn full (fun _ _ => mem_univ _) inj
    simpa using h
  have sub : J ⊆ (rareDistances A).image label := by
    intro t ht
    let S := D.filter (fun d => label d=t)
    obtain ⟨d₀,hd₀,he₀⟩ := mem_image.mp ht
    have hs : S.Nonempty := ⟨d₀,mem_filter.mpr ⟨hd₀,he₀⟩⟩
    let d := S.max' hs
    have hm := mem_filter.mp (max'_mem S hs)
    have hd : d ∈ D := hm.1
    have eq : label d=t := hm.2
    have pos : 0<d := by
      obtain ⟨⟨x,y⟩,off,he⟩ := mem_image.mp hd
      change dist x y=d at he
      rw [←he]
      exact dist_pos.mpr (mem_offDiag.mp off).2.2
    have upper (y : Plane) (hy : y ∈ A) (z : Plane) (hz : z ∈ A) (a b : γ)
        (one : H d (palette (label d) y) a) (two : H d a b)
        (three : H d b (palette (label d) z)) : dist y z≤d := by
      by_cases ne : y=z
      · simpa only [ne,dist_self] using pos.le
      apply le_max' S
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(y,z),mem_offDiag.mpr ⟨hy,hz,ne⟩,rfl⟩,
        (stays d y hy z hz ne a b one two three).trans eq⟩
    have bound := walk3_bound A (palette (label d)) (H d) (symm d) d pos (fits d) upper
    exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,realized_pos hd,bound⟩,eq⟩
  exact cube.trans (Nat.pow_le_pow_right Fintype.card_pos ((card_le_card sub).trans card_image_le))

end Erdos132.TripleWalkCode

#print axioms Erdos132.TripleWalkCode.card_le_colors_pow_rare
