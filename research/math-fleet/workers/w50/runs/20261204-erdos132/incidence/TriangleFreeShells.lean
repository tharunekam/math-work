import TriangleFreeDiameter
import CollinearRare

namespace Erdos132.TriangleFreeShells

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- Each block may have many colors. Triangle-freeness of the graphs of
extremal color pairs suffices for the canonical multiplicity estimate. -/
theorem block_bound {ι κ : Type*} (A : Finset Plane) (group : Plane → ι) (color : Plane → κ)
    (H : κ → κ → Prop) (triangle : ∀ {a b c}, H a b → H b c → H a c → False)
    (d : ℝ) (pos : 0 < d)
    (upper : ∀ x ∈ A, ∀ y ∈ A, group x=group y → color x≠color y → dist x y≤d)
    (internal : ∀ x ∈ A, ∀ y ∈ A, dist x y=d → group x=group y ∧ color x≠color y)
    (fits : ∀ x ∈ A, ∀ y ∈ A, dist x y=d → H (color x) (color y)) :
    pairMultiplicity A d ≤ A.card := by
  classical
  let C (i : ι) := A.filter (fun x => group x=i)
  let I := A.image group
  let E := A.offDiag.filter (fun p => dist p.1 p.2=d)
  have bound (i : ι) : (E.filter (fun e => group e.1=i)).card ≤ 2*(C i).card := by
    apply le_trans _ (TriangleFreeDiameter.triangle_free_edges (C i) color H triangle d pos ?_ ?_)
    · apply card_le_card
      rintro ⟨x,y⟩ hm
      obtain ⟨hE,hi⟩ := mem_filter.mp hm
      obtain ⟨hA,hd⟩ := mem_filter.mp hE
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hA
      obtain ⟨eq,ne⟩ := internal x hx y hy hd
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_filter.mpr ⟨hx,hi⟩,
        mem_filter.mpr ⟨hy,eq.symm.trans hi⟩,hne⟩,ne,hd⟩
    · intro x hx y hy ne
      obtain ⟨hxa,hxi⟩ := mem_filter.mp hx
      obtain ⟨hya,hyi⟩ := mem_filter.mp hy
      exact upper x hxa y hya (hxi.trans hyi.symm) ne
    · intro x hx y hy _ hd
      exact fits x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hd
  have classes : A.card = ∑ i ∈ I, (C i).card := card_eq_sum_card_image group A
  have total : E.card ≤ 2*A.card := calc
    E.card = ∑ i ∈ I, (E.filter (fun e => group e.1=i)).card :=
      card_eq_sum_card_fiberwise (fun e he =>
        mem_image_of_mem group (mem_offDiag.mp (mem_filter.mp he).1).1)
    _ ≤ ∑ i ∈ I, 2*(C i).card := sum_le_sum (fun i _ => bound i)
    _ = 2*∑ i ∈ I, (C i).card := by rw [mul_sum]
    _ = 2*A.card := by rw [← classes]
  exact Nat.div_le_of_le_mul total

/-- Each occupied depth has a rare maximal length when sites of a block
have a finite alphabet of child colors and the maximal color graph is
triangle-free. The alphabet sizes give the bound on the number of sites. -/
theorem card_le_alphabet_pow_rare {τ ι κ : Type*} [Fintype κ] [Nonempty κ] (A : Finset Plane)
    (label : ℝ → τ) (group : τ → Plane → ι) (bit : τ → Plane → κ)
    (H : ℝ → κ → κ → Prop)
    (triangle : ∀ d, ∀ {a b c}, H d a b → H d b c → H d a c → False)
    (fits : ∀ d, 0 < d → ∀ x ∈ A, ∀ y ∈ A, dist x y=d → H d (bit (label d) x) (bit (label d) y))
    (model : ∀ x ∈ A, ∀ y ∈ A, x≠y → ∀ t,
      label (dist x y)=t ↔ group t x=group t y ∧ bit t x≠bit t y) :
    A.card ≤ (Fintype.card κ)^(rareDistances A).card := by
  classical
  let D := A.offDiag.image fun p => dist p.1 p.2
  let J := D.image label
  let code (x : Plane) : (t : J) → κ := fun t => bit t.1 x
  have inj : Set.InjOn code (A : Set Plane) := by
    intro x hx y hy eq
    by_contra ne
    have hd : dist x y ∈ D := mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
    let t : J := ⟨label (dist x y),mem_image_of_mem label hd⟩
    exact ((model x hx y hy ne t.1).mp rfl).2 (congrFun eq t)
  have cube : A.card ≤ (Fintype.card κ)^J.card := by
    have h : A.card ≤ (univ : Finset ((t : J) → κ)).card :=
      card_le_card_of_injOn code (fun _ _ => mem_univ _) inj
    simpa using h
  have lift (t : τ) (ht : t ∈ J) : ∃ d ∈ rareDistances A, label d=t := by
    let S := D.filter fun d => label d=t
    obtain ⟨d₀,hd₀,he₀⟩ := mem_image.mp ht
    have hs : S.Nonempty := ⟨d₀,mem_filter.mpr ⟨hd₀,he₀⟩⟩
    let d := S.max' hs
    have hm := mem_filter.mp (max'_mem S hs)
    have hd : d ∈ D := hm.1
    have eq : label d=t := hm.2
    have realized := Erdos132.CollinearRare.realized_pos hd
    have pos : 0 < d := by
      obtain ⟨⟨x,y⟩,hp,heq⟩ := mem_image.mp hd
      change dist x y=d at heq
      rw [←heq]
      exact dist_pos.mpr (mem_offDiag.mp hp).2.2
    have upper (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A)
        (grp : group t x=group t y) (diff : bit t x≠bit t y) : dist x y ≤ d := by
      have ne : x≠y := fun e => diff (congrArg (bit t) e)
      apply le_max' S
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩,
        (model x hx y hy ne t).mpr ⟨grp,diff⟩⟩
    have internal (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A)
        (heq : dist x y=d) : group t x=group t y ∧ bit t x≠bit t y := by
      have ne : x≠y := dist_pos.mp (by rwa [heq])
      exact (model x hx y hy ne t).mp ((congrArg label heq).trans eq)
    exact ⟨d,mem_filter.mpr ⟨hd,realized,block_bound A (group t) (bit t) (H d) (triangle d) d pos upper internal (by
      intro x hx y hy hd
      simpa only [eq] using fits d pos x hx y hy hd)⟩,eq⟩
  have sub : J ⊆ (rareDistances A).image label := by
    intro t ht
    obtain ⟨d,hd,eq⟩ := lift t ht
    exact mem_image.mpr ⟨d,hd,eq⟩
  have count := (card_le_card sub).trans card_image_le
  exact cube.trans (Nat.pow_le_pow_right Fintype.card_pos count)

end Erdos132.TriangleFreeShells

#print axioms Erdos132.TriangleFreeShells.block_bound
#print axioms Erdos132.TriangleFreeShells.card_le_alphabet_pow_rare
