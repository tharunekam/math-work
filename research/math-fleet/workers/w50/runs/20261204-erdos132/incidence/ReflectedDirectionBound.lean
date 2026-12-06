import LongestFoldedSlope
import LatticeDirectionFold
import LatticeDirectionCardinality

namespace Erdos132.ReflectedDirectionBound

open Finset
open Erdos132.CollinearRare (Plane)
open Erdos132.LatticeDirections
open Erdos132.LongestFoldedSlope (Rigid vector)
open Erdos132.FoldedVector (V forward)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

def OneDirection (A : Finset Plane) (site : Plane → V) : Prop :=
  ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z → slope (site x-site y)=slope (site x-site z)

private theorem unique_neighbor (A : Finset Plane) (site : Plane → V)
    (inj : Set.InjOn site (A:Set Plane)) (h : Rigid A site) (one : OneDirection A site)
    {x y z : Plane} (hx : x∈A) (hy : y∈A) (hz : z∈A) (xy : x≠y) (xz : x≠z)
    (equal : dist x y=dist x z) (side : forward (site x-site y)=forward (site x-site z)) : y=z := by
  obtain ⟨a,b⟩ := h (x,y) (mem_offDiag.mpr ⟨hx,hy,xy⟩) (x,z)
    (mem_offDiag.mpr ⟨hx,hz,xz⟩) equal
  have op := FoldedVector.along_slope _ _ (one x hx y hy z hz xy xz) a b
  have same := FoldedVector.eq_of_forward (sub_ne_zero.mpr (fun e => xz (inj hx hz e))) op side
  exact inj hy hz (by simpa using same)

theorem one_direction_rare (A : Finset Plane) (site : Plane → V)
    (inj : Set.InjOn site (A:Set Plane)) (h : Rigid A site) (one : OneDirection A site)
    {e : Plane × Plane} (he : e∈A.offDiag) : dist e.1 e.2∈rareDistances A := by
  classical
  let d := dist e.1 e.2
  let E := A.offDiag.filter (fun p => dist p.1 p.2=d)
  let code (p : Plane × Plane) := (p.1,forward (vector site p))
  have bound : E.card≤(A ×ˢ (univ:Finset Bool)).card := by
    apply card_le_card_of_injOn code
    · intro p hp
      exact mem_product.mpr ⟨(mem_offDiag.mp (mem_filter.mp hp).1).1,mem_univ _⟩
    · rintro ⟨x,y⟩ hxy ⟨u,z⟩ huz eq
      have xu : x=u := congrArg Prod.fst eq
      subst u
      obtain ⟨offY,lenY⟩ := mem_filter.mp hxy
      obtain ⟨offZ,lenZ⟩ := mem_filter.mp huz
      obtain ⟨xA,yA,xy⟩ := mem_offDiag.mp offY
      obtain ⟨_,zA,xz⟩ := mem_offDiag.mp offZ
      exact Prod.ext rfl (unique_neighbor A site inj h one xA yA zA xy xz
        (lenY.trans lenZ.symm) (congrArg Prod.snd eq))
  have realize : d∈A.offDiag.image (fun p => dist p.1 p.2) := mem_image.mpr ⟨e,he,rfl⟩
  have small : pairMultiplicity A d≤A.card := by
    have lim : E.card≤A.card*2 := by simpa using bound
    change E.card / 2 ≤ A.card
    exact Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm 2 A.card] using lim)
  exact mem_filter.mpr ⟨realize,Erdos132.CollinearRare.realized_pos realize,small⟩

theorem one_direction_count (A : Finset Plane) (site : Plane → V) (inj : Set.InjOn site (A:Set Plane))
    (h : Rigid A site) (one : OneDirection A site) : A.card≤2*(rareDistances A).card+1 := by
  classical
  obtain empty | inside := A.eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨x,hx⟩ := inside
  let code (y : Plane) := (dist x y,forward (site x-site y))
  have bound : (A.erase x).card≤(rareDistances A ×ˢ (univ:Finset Bool)).card := by
    apply card_le_card_of_injOn code
    · intro y hy
      obtain ⟨yx,yA⟩ := mem_erase.mp hy
      exact mem_product.mpr ⟨one_direction_rare A site inj h one
        (e:=(x,y)) (mem_offDiag.mpr ⟨hx,yA,yx.symm⟩),mem_univ _⟩
    · intro y hy z hz eq
      obtain ⟨yx,yA⟩ := mem_erase.mp hy
      obtain ⟨zx,zA⟩ := mem_erase.mp hz
      exact unique_neighbor A site inj h one hx yA zA yx.symm zx.symm
        (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  simp only [card_erase_of_mem hx,card_product,card_univ,Fintype.card_bool] at bound
  omega

/-- Under rigidity of the two squared components there is a uniform
square-root lower bound for all configurations, including single lines. -/
theorem alternative (A : Finset Plane) (site : Plane → V) (inj : Set.InjOn site (A:Set Plane))
    (h : Rigid A site) : A.card≤2*(rareDistances A).card+1 ∨
      A.card≤(2*(rareDistances A).card-1)^2 := by
  classical
  by_cases one : OneDirection A site
  · exact Or.inl (one_direction_count A site inj h one)
  · unfold OneDirection at one
    push_neg at one
    obtain ⟨p,hp,q,hq,r,hr,pq,pr,diff⟩ := one
    have count := card_le_directions A site inj hp hq hr pq pr diff
    have size := (dirs_le_twice_folded A site).trans
      (Nat.mul_le_mul_left 2 (LongestFoldedSlope.folded_le_rare A site inj h))
    exact Or.inr (count.trans (Nat.pow_le_pow_left (Nat.sub_le_sub_right size 1) 2))

end Erdos132.ReflectedDirectionBound

#print axioms Erdos132.ReflectedDirectionBound.one_direction_rare
#print axioms Erdos132.ReflectedDirectionBound.one_direction_count
#print axioms Erdos132.ReflectedDirectionBound.alternative
