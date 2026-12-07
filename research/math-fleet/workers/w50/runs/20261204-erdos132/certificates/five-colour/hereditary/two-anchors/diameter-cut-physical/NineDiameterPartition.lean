import DiameterMatchingCrossings
import DiameterDegree

namespace Erdos132.NineDiameterPartition
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.DiameterMatchingCrossings (side separate)
open Erdos132.PinnedIncidences (deg neighbors)

def Independent (B : Finset Plane) (D : ℝ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x≠y → dist x y≠D

def NoFive (A : Finset Plane) (D : ℝ) : Prop :=
  ∀ B ⊆ A, Independent B D → B.card≤4

structure Partition (A : Finset Plane) (D : ℝ) (a b : Plane) where
  big : Finset Plane
  small : Finset Plane
  disjoint : Disjoint big small
  cover : big ∪ small = (A.erase a).erase b
  big_four : big.card=4
  small_three : small.card=3
  big_independent : Independent big D
  small_independent : Independent small D

/-- The two closed/open side choices also allocate collinear sites. A site on
the diameter's supporting line cannot be an endpoint of a disjoint diameter. -/
theorem split {A : Finset Plane} {D : ℝ} {a b : Plane}
    (size : A.card=9) (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y≤D)
    (ha : a∈A) (hb : b∈A) (unequal : a≠b) (ab : dist a b=D)
    (dense : NoFive A D) : Nonempty (Partition A D a b) := by
  classical
  let T := (A.erase a).erase b
  let X := T.filter (fun x => 0≤side a b x)
  let Y := T.filter (fun x => ¬0≤side a b x)
  have properties {x : Plane} (hx : x∈T) : x≠b ∧ x≠a ∧ x∈A := by
    obtain ⟨xb,h⟩ := mem_erase.mp hx
    exact ⟨xb,mem_erase.mp h⟩
  have cardT : T.card=7 := by
    dsimp [T]
    rw [card_erase_of_mem (mem_erase.mpr ⟨unequal.symm,hb⟩),card_erase_of_mem ha,size]
  have union : X∪Y=T := by ext x; simp [X,Y]; tauto
  have dis : Disjoint X Y := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have total := card_union_of_disjoint dis
  rw [union,cardT] at total
  have sides {x y : Plane} (hx : x∈T) (hy : y∈T) (xy : dist x y=D) :
      side a b x * side a b y < 0 := by
    obtain ⟨xb,xa,inX⟩ := properties hx
    obtain ⟨yb,ya,inY⟩ := properties hy
    exact separate ha hb inX inY ab xy xa xb ya yb upper
  have freeX : Independent X D := by
    intro x hx y hy _ xy
    obtain ⟨ix,sx⟩ := mem_filter.mp hx
    obtain ⟨iy,sy⟩ := mem_filter.mp hy
    exact (not_lt_of_ge (mul_nonneg sx sy)) (sides ix iy xy)
  have freeY : Independent Y D := by
    intro x hx y hy _ xy
    obtain ⟨ix,sx⟩ := mem_filter.mp hx
    obtain ⟨iy,sy⟩ := mem_filter.mp hy
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge sx) (le_of_not_ge sy))) (sides ix iy xy)
  have xbound := dense X (fun x hx => (properties (mem_filter.mp hx).1).2.2) freeX
  have ybound := dense Y (fun y hy => (properties (mem_filter.mp hy).1).2.2) freeY
  by_cases four : X.card=4
  · exact ⟨⟨X,Y,dis,union,four,by omega,freeX,freeY⟩⟩
  · exact ⟨⟨Y,X,dis.symm,(union_comm Y X).trans union,by omega,by omega,freeY,freeX⟩⟩

theorem Partition.big_inside {A : Finset Plane} {D : ℝ} {a b : Plane}
    (S : Partition A D a b) {x : Plane} (hx : x∈S.big) : x≠b ∧ x≠a ∧ x∈A := by
  have h : x∈(A.erase a).erase b := S.cover ▸ mem_union_left _ hx
  obtain ⟨xb,rest⟩ := mem_erase.mp h
  exact ⟨xb,mem_erase.mp rest⟩

theorem Partition.small_inside {A : Finset Plane} {D : ℝ} {a b : Plane}
    (S : Partition A D a b) {x : Plane} (hx : x∈S.small) : x≠b ∧ x≠a ∧ x∈A := by
  have h : x∈(A.erase a).erase b := S.cover ▸ mem_union_right _ hx
  obtain ⟨xb,rest⟩ := mem_erase.mp h
  exact ⟨xb,mem_erase.mp rest⟩

/-- Every external site has a diameter neighbour in the four-site part. -/
theorem Partition.touches_big {A : Finset Plane} {D : ℝ} {a b x : Plane}
    (S : Partition A D a b) (dense : NoFive A D) (hx : x∈A) (out : x∉S.big) :
    ∃ y ∈ S.big, dist x y=D := by
  classical
  by_contra! miss
  have free : Independent (insert x S.big) D := by
    intro u hu v hv uv
    rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
    · exact (uv rfl).elim
    · exact miss v hv
    · rw [dist_comm]; exact miss u hu
    · exact S.big_independent u hu v hv uv
  have bound := dense (insert x S.big)
    (insert_subset hx (fun z hz => (S.big_inside hz).2.2)) free
  rw [card_insert_of_notMem out,S.big_four] at bound
  omega

theorem degree_at_most_two {A : Finset Plane} {D : ℝ}
    (size : A.card=9) (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y≤D)
    (dense : NoFive A D) : ∀ x∈A, deg A x D≤2 := by
  classical
  have noleaf (x : Plane) (hx : x∈A) : deg A x D≠1 := by
    intro one
    have pos : 0<(neighbors A x D).card := by change 0<deg A x D; omega
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨old,edge⟩ := mem_filter.mp hy
    obtain ⟨yx,inY⟩ := mem_erase.mp old
    obtain ⟨S⟩ := split size upper hx inY yx.symm edge dense
    have out : x∉S.big := fun z => (S.big_inside z).2.1 rfl
    obtain ⟨z,hz,xz⟩ := S.touches_big dense hx out
    obtain ⟨zy,zx,inZ⟩ := S.big_inside hz
    have other : z∈neighbors A x D := mem_filter.mpr ⟨mem_erase.mpr ⟨zx,inZ⟩,xz⟩
    have two : 1<(neighbors A x D).card := one_lt_card.mpr ⟨y,hy,z,other,zy.symm⟩
    change 1<deg A x D at two
    omega
  have empty : A.filter (fun x => deg A x D=1)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact noleaf x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have bound := Erdos132.DiameterDegree.high_le_leaves A D upper
  rw [empty,card_empty] at bound
  intro x hx
  by_contra! high
  have pos := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,high⟩⟩
  omega

end Erdos132.NineDiameterPartition
#print axioms Erdos132.NineDiameterPartition.split
#print axioms Erdos132.NineDiameterPartition.Partition.touches_big
#print axioms Erdos132.NineDiameterPartition.degree_at_most_two
