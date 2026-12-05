import CollinearRare
import PlanarGram

namespace Erdos132.StripRarity

open Erdos132.CollinearRare Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- A finite point order with strictly increasing forward pin distances
has at most n−1 copies of any length. -/
theorem multiplicity_of_order (A : Finset Plane) (f : Plane → ℝ)
    (inj : Set.InjOn f ↑A)
    (strict : ∀ p ∈ A, ∀ x ∈ A, ∀ y ∈ A, f p < f x → f x < f y → dist p x < dist p y)
    (d : ℝ) : pairMultiplicity A d ≤ A.card-1 := by
  classical
  rcases A.eq_empty_or_nonempty with empty | active
  · simp [empty,pairMultiplicity]
  obtain ⟨t,ht,top⟩ := A.exists_max_image f active
  let G := A.offDiag.filter (fun e => dist e.1 e.2=d ∧ f e.1<f e.2)
  let E := A.offDiag.filter (fun e => dist e.1 e.2=d)
  have cover : E ⊆ G ∪ G.image Prod.swap := by
    rintro ⟨p,q⟩ hpq
    obtain ⟨off,eq⟩ := mem_filter.mp hpq
    obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp off
    rcases lt_or_gt_of_ne (fun h => ne (inj hp hq h)) with lt | gt
    · exact mem_union_left _ (mem_filter.mpr ⟨off,eq,lt⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(q,p),mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨hq,hp,ne.symm⟩,(dist_comm q p).trans eq,gt⟩,rfl⟩)
  have forward : G.card ≤ (A.erase t).card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨p,q⟩ hpq
      obtain ⟨off,_,lt⟩ := mem_filter.mp hpq
      obtain ⟨hp,hq,_⟩ := mem_offDiag.mp off
      exact mem_erase.mpr ⟨fun eq => (not_lt_of_ge (top q hq)) (eq ▸ lt),hp⟩
    · rintro ⟨p,x⟩ hpx ⟨q,y⟩ hqy eq
      change p = q at eq
      subst q
      obtain ⟨op,dx,px⟩ := mem_filter.mp hpx
      obtain ⟨oq,dy,py⟩ := mem_filter.mp hqy
      obtain ⟨hp,hx,_⟩ := mem_offDiag.mp op
      obtain ⟨_,hy,_⟩ := mem_offDiag.mp oq
      have xy : x=y := by
        by_contra ne
        rcases lt_or_gt_of_ne (fun h => ne (inj hx hy h)) with lt | gt
        · exact (strict p hp x hx y hy px lt).ne (dx.trans dy.symm)
        · exact (strict p hp y hy x hx py gt).ne (dy.trans dx.symm)
      exact congrArg (fun z : Plane => (p,z)) xy
  have total := (card_le_card cover).trans (card_union_le G (G.image Prod.swap))
  have images : (G.image Prod.swap).card ≤ G.card := card_image_le
  rw [card_erase_of_mem ht] at forward
  change E.card/2 ≤ A.card-1
  omega

theorem pred_card_of_order (A : Finset Plane) (f : Plane → ℝ)
    (inj : Set.InjOn f ↑A)
    (strict : ∀ p ∈ A, ∀ x ∈ A, ∀ y ∈ A, f p < f x → f x < f y → dist p x < dist p y) :
    A.card-1 ≤ (rareDistances A).card := by
  classical
  rcases A.eq_empty_or_nonempty with empty | active
  · simp [empty]
  obtain ⟨p,hp,bot⟩ := A.exists_min_image f active
  have less (x : Plane) (hx : x ∈ A.erase p) : f p < f x := by
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    exact lt_of_le_of_ne (bot x hx) (fun eq => ne (inj hp hx eq).symm)
  rw [←card_erase_of_mem hp]
  apply card_le_card_of_injOn (fun x => dist p x)
  · intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    have mem : dist p x ∈ A.offDiag.image (fun e => dist e.1 e.2) :=
      mem_image.mpr ⟨(p,x),mem_offDiag.mpr ⟨hp,hx,ne.symm⟩,rfl⟩
    exact mem_filter.mpr ⟨mem,realized_pos mem,
      (multiplicity_of_order A f inj strict _).trans (Nat.sub_le _ _)⟩
  · intro x hx y hy eq
    by_contra ne
    have xA := (mem_erase.mp hx).2
    have yA := (mem_erase.mp hy).2
    rcases lt_or_gt_of_ne (fun h => ne (inj xA yA h)) with lt | gt
    · exact (strict p hp x xA y yA (less x hx) lt).ne eq
    · exact (strict p hp y yA x xA (less y hy) gt).ne eq.symm

/-- In a strip of width w, if 4w²<3δ² and distinct sites are at least
δ apart, all forward distances increase strictly in horizontal order. -/
theorem strip_order (A : Finset Plane) (δ w : ℝ) (pos : 0 < δ)
    (thin : 4*w^2 < 3*δ^2)
    (separated : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ^2 ≤ Erdos132.PlanarGram.sqDist x y)
    (width : ∀ x ∈ A, ∀ y ∈ A, (x 1-y 1)^2 ≤ w^2) :
    Set.InjOn (fun x : Plane => x 0) ↑A ∧
    ∀ p ∈ A, ∀ x ∈ A, ∀ y ∈ A, p 0 < x 0 → x 0 < y 0 → dist p x < dist p y := by
  have gap (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A)
      (ne : x ≠ y) (order : x 0 ≤ y 0) : δ/2 ≤ y 0-x 0 := by
    by_contra! low
    have square := sq_le_sq' (show -(δ/2) ≤ y 0-x 0 by linarith) low.le
    have sd := separated y hy x hx ne.symm
    rw [Erdos132.PlanarGram.sqDist_coords] at sd
    nlinarith [width y hy x hx]
  constructor
  · intro x hx y hy eq
    by_contra ne
    change x 0 = y 0 at eq
    have h := gap x hx y hy ne eq.le
    linarith
  intro p hp x hx y hy px xy
  have g := gap p hp x hx (fun h => px.ne (congrArg (fun z : Plane => z 0) h)) px.le
  have h := gap x hx y hy (fun h => xy.ne (congrArg (fun z : Plane => z 0) h)) xy.le
  have prod : (δ/2)*(3*(δ/2)) ≤ (y 0-x 0)*((y 0-x 0)+2*(x 0-p 0)) :=
    mul_le_mul h (by linarith) (by positivity) (by linarith)
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  change Erdos132.PlanarGram.sqDist p x < Erdos132.PlanarGram.sqDist p y
  rw [Erdos132.PlanarGram.sqDist_coords,Erdos132.PlanarGram.sqDist_coords]
  nlinarith [width p hp x hx,sq_nonneg (p 1-y 1)]

theorem strip_rare (A : Finset Plane) (δ w : ℝ) (pos : 0 < δ)
    (thin : 4*w^2 < 3*δ^2)
    (separated : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ^2 ≤ Erdos132.PlanarGram.sqDist x y)
    (width : ∀ x ∈ A, ∀ y ∈ A, (x 1-y 1)^2 ≤ w^2) :
    (∀ d, pairMultiplicity A d ≤ A.card-1) ∧ A.card-1 ≤ (rareDistances A).card := by
  obtain ⟨inj,strict⟩ := strip_order A δ w pos thin separated width
  exact ⟨multiplicity_of_order A _ inj strict,pred_card_of_order A _ inj strict⟩

end Erdos132.StripRarity

#print axioms Erdos132.StripRarity.multiplicity_of_order
#print axioms Erdos132.StripRarity.strip_rare
