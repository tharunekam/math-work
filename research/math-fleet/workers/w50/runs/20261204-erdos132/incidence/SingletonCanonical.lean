import SingletonFrozenLine
import PlanarGram
import OMAStatements.S_erdos_132

namespace Erdos132.SingletonCanonical
open Finset
open scoped Classical
open Erdos132.PlanarGram (Plane sqDist sqDist_coords)
open Erdos132.CircleCubes (XY dSq)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

def xy (p : Plane) : XY := (p 0,p 1)

theorem xy_square (p q : Plane) : dSq (xy p) (xy q)=sqDist p q := by
  rw [sqDist_coords]
  rfl

theorem xy_injective : Function.Injective xy := by
  intro p q eq
  by_contra ne
  have pos := PlanarGram.sqDist_pos ne
  rw [←xy_square,eq] at pos
  simp [dSq] at pos

/-- An exceptional realized length with two globally frozen anchors occurs on
one or two unordered pairs, in the canonical upstream multiplicity convention. -/
theorem multiplicity_at_most_two (F : Subfield ℝ) (A : Finset Plane)
    {a b : Plane} {r : ℝ} (hb : b∈A) (ab : a≠b) (outside : r^2∉F)
    (frozen : ∀ x∈A, sqDist a x∈F ∧ sqDist b x∈F)
    (palette : ∀ x∈A, ∀ y∈A, sqDist x y=r^2 ∨ sqDist x y∈F) :
    pairMultiplicity A r≤2 := by
  classical
  let B := A.image xy
  have anchors : ∀ x∈B, dSq (xy a) x∈F ∧ dSq (xy b) x∈F := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simpa only [xy_square] using frozen y hy
  have pal : ∀ x∈B, ∀ y∈B, dSq x y=r^2 ∨ dSq x y∈F := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    simpa only [xy_square] using palette u hu v hv
  have cap := SingletonDistanceField.two_frozen_anchors F B
    (mem_image.mpr ⟨b,hb,rfl⟩) (xy_injective.ne ab) outside anchors pal
  have transfer : (A.offDiag.filter (fun e => dist e.1 e.2=r)).card ≤
      (B.offDiag.filter (fun e => dSq e.1 e.2=r^2)).card := by
    apply card_le_card_of_injOn (fun e : Plane×Plane => (xy e.1,xy e.2))
    · rintro ⟨p,q⟩ h
      obtain ⟨both,e⟩ := mem_filter.mp h
      obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp both
      apply mem_filter.mpr
      refine ⟨mem_offDiag.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩,mem_image.mpr ⟨q,hq,rfl⟩,
        xy_injective.ne ne⟩,?_⟩
      change dSq (xy p) (xy q)=r^2
      rw [xy_square,PlanarGram.sqDist,e]
    · intro x _ y _ eq
      exact Prod.ext (xy_injective (congrArg Prod.fst eq)) (xy_injective (congrArg Prod.snd eq))
  unfold pairMultiplicity
  omega

theorem rare_of_two_frozen_anchors (F : Subfield ℝ) (A : Finset Plane)
    {a b p q : Plane} (hb : b∈A) (ab : a≠b) (hp : p∈A) (hq : q∈A)
    (pq : p≠q) (outside : (dist p q)^2∉F)
    (frozen : ∀ x∈A, sqDist a x∈F ∧ sqDist b x∈F)
    (palette : ∀ x∈A, ∀ y∈A, sqDist x y=(dist p q)^2 ∨ sqDist x y∈F) :
    dist p q∈rareDistances A := by
  classical
  have hi := multiplicity_at_most_two F A hb ab outside frozen palette
  have pair : (p,q)∈A.offDiag := mem_offDiag.mpr ⟨hp,hq,pq⟩
  have size : 1<A.card := one_lt_card.mpr ⟨p,hp,q,hq,pq⟩
  have lower : 1<(A.offDiag.filter (fun e => dist e.1 e.2=dist p q)).card := by
    apply one_lt_card.mpr
    exact ⟨(p,q),mem_filter.mpr ⟨pair,rfl⟩,(q,p),
      mem_filter.mpr ⟨mem_offDiag.mpr ⟨hq,hp,pq.symm⟩,dist_comm q p⟩,
      fun e => pq (congrArg Prod.fst e)⟩
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨(p,q),pair,rfl⟩,?_,by omega⟩
  unfold pairMultiplicity
  omega

end Erdos132.SingletonCanonical

#print axioms Erdos132.SingletonCanonical.xy_square
#print axioms Erdos132.SingletonCanonical.multiplicity_at_most_two
#print axioms Erdos132.SingletonCanonical.rare_of_two_frozen_anchors
