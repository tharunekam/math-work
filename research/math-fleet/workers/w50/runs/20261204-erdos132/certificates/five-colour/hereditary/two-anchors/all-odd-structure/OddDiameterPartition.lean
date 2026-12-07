import DiameterMatchingCrossings
import DiameterDegree

namespace Erdos132.OddDiameterPartition
variable {m : Nat}
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.DiameterMatchingCrossings (side separate)
open Erdos132.PinnedIncidences (deg neighbors)

def Independent (B : Finset Plane) (D : ℝ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x≠y → dist x y≠D

def Dense (m : Nat) (A : Finset Plane) (D : ℝ) : Prop :=
  ∀ B ⊆ A, Independent B D → B.card≤m

structure Partition (m : Nat) (A : Finset Plane) (D : ℝ) (a b : Plane) where
  big : Finset Plane
  small : Finset Plane
  disjoint : Disjoint big small
  cover : big ∪ small = (A.erase a).erase b
  big_size : big.card=m
  small_size : small.card=m-1
  big_independent : Independent big D
  small_independent : Independent small D

/-- The two closed/open side choices also allocate collinear sites. A site on
the diameter's supporting line cannot be an endpoint of a disjoint diameter. -/
theorem split {A : Finset Plane} {D : ℝ} {a b : Plane}
    (hm : 1≤m) (size : A.card=2*m+1) (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y≤D)
    (ha : a∈A) (hb : b∈A) (unequal : a≠b) (ab : dist a b=D)
    (dense : Dense m A D) : Nonempty (Partition m A D a b) := by
  classical
  let T := (A.erase a).erase b
  let X := T.filter (fun x => 0≤side a b x)
  let Y := T.filter (fun x => ¬0≤side a b x)
  have properties {x : Plane} (hx : x∈T) : x≠b ∧ x≠a ∧ x∈A := by
    obtain ⟨xb,h⟩ := mem_erase.mp hx
    exact ⟨xb,mem_erase.mp h⟩
  have cardT : T.card=2*m-1 := by
    dsimp [T]
    rw [card_erase_of_mem (mem_erase.mpr ⟨unequal.symm,hb⟩),card_erase_of_mem ha,size] <;> omega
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
  by_cases four : X.card=m
  · exact ⟨⟨X,Y,dis,union,four,by omega,freeX,freeY⟩⟩
  · exact ⟨⟨Y,X,dis.symm,(union_comm Y X).trans union,by omega,by omega,freeY,freeX⟩⟩

theorem Partition.big_inside {A : Finset Plane} {D : ℝ} {a b : Plane}
    (S : Partition m A D a b) {x : Plane} (hx : x∈S.big) : x≠b ∧ x≠a ∧ x∈A := by
  have h : x∈(A.erase a).erase b := S.cover ▸ mem_union_left _ hx
  obtain ⟨xb,rest⟩ := mem_erase.mp h
  exact ⟨xb,mem_erase.mp rest⟩

theorem Partition.small_inside {A : Finset Plane} {D : ℝ} {a b : Plane}
    (S : Partition m A D a b) {x : Plane} (hx : x∈S.small) : x≠b ∧ x≠a ∧ x∈A := by
  have h : x∈(A.erase a).erase b := S.cover ▸ mem_union_right _ hx
  obtain ⟨xb,rest⟩ := mem_erase.mp h
  exact ⟨xb,mem_erase.mp rest⟩

/-- Every external site has a diameter neighbour in the larger independent part. -/
theorem Partition.touches_big {A : Finset Plane} {D : ℝ} {a b x : Plane}
    (S : Partition m A D a b) (dense : Dense m A D) (hx : x∈A) (out : x∉S.big) :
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
  rw [card_insert_of_notMem out,S.big_size] at bound
  omega

theorem degree_at_most_two {A : Finset Plane} {D : ℝ}
    (hm : 1≤m) (size : A.card=2*m+1) (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y≤D)
    (dense : Dense m A D) : ∀ x∈A, deg A x D≤2 := by
  classical
  have noleaf (x : Plane) (hx : x∈A) : deg A x D≠1 := by
    intro one
    have pos : 0<(neighbors A x D).card := by change 0<deg A x D; omega
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨old,edge⟩ := mem_filter.mp hy
    obtain ⟨yx,inY⟩ := mem_erase.mp old
    obtain ⟨S⟩ := split hm size upper hx inY yx.symm edge dense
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


private theorem add_free {A S : Finset Plane} {D : ℝ} {x : Plane} (inside : S⊆A) (hx : x∈A)
    (base : Independent S D) (outside : x∉S) (full : S.card=m) (dense : Dense m A D) :
    ∃ y∈S, dist x y=D := by
  classical
  by_contra! miss
  have free : Independent (insert x S) D := by
    intro u hu v hv uv
    rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
    · exact (uv rfl).elim
    · exact miss v hv
    · rw [dist_comm]; exact miss u hu
    · exact base u hu v hv uv
  have bound := dense (insert x S) (insert_subset hx inside) free
  rw [card_insert_of_notMem outside,full] at bound
  omega

theorem positive (hm : 1≤m) {A : Finset Plane} {D : ℝ} (size : A.card=2*m+1)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : Dense m A D) :
    ∀ x∈A, ∃ y∈A, x≠y ∧ dist x y=D := by
  classical
  have edge : ∃ a∈A, ∃ b∈A, a≠b ∧ dist a b=D := by
    by_contra! miss
    have h := dense A (Subset.refl A) (fun x hx y hy ne => miss x hx y hy ne)
    omega
  obtain ⟨a,ha,b,hb,ab,edge⟩ := edge
  obtain ⟨S⟩ := split hm size upper ha hb ab edge dense
  obtain ⟨v,hv,bv⟩ := S.touches_big dense hb (fun h => (S.big_inside h).1 rfl)
  have cap := degree_at_most_two hm size upper dense b hb
  have avoids (y : Plane) (hy : y∈S.small) : dist b y≠D := by
    intro by'
    have nei {t : Plane} (ht : t∈A) (tb : t≠b) (d : dist b t=D) : t∈neighbors A b D :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨tb,ht⟩,d⟩
    have vy : v≠y := fun e => disjoint_left.mp S.disjoint hv (e.symm ▸ hy)
    have many : 2<(neighbors A b D).card := two_lt_card.mpr
      ⟨a,nei ha ab ((dist_comm _ _).trans edge),v,nei (S.big_inside hv).2.2 (S.big_inside hv).1 bv,
      y,nei (S.small_inside hy).2.2 (S.small_inside hy).1 by',
      (S.big_inside hv).2.1.symm,(S.small_inside hy).2.1.symm,vy⟩
    exact (not_lt_of_ge cap) many
  let T := insert b S.small
  have freeT : Independent T D := by
    intro u hu w hw uw
    rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hw with rfl | hw
    · exact (uw rfl).elim
    · exact avoids w hw
    · rw [dist_comm]; exact avoids u hu
    · exact S.small_independent u hu w hw uw
  have subT : T⊆A := insert_subset hb (fun w hw => (S.small_inside hw).2.2)
  have nb : b∉S.small := fun h => (S.small_inside h).1 rfl
  have full : T.card=m := by
    change (insert b S.small).card=m
    rw [card_insert_of_notMem nb,S.small_size]
    omega
  intro x hx
  by_cases inBig : x∈S.big
  · have out : x∉T := by
      intro mem
      rcases mem_insert.mp mem with xb | h
      · exact (S.big_inside inBig).1 xb
      · exact disjoint_left.mp S.disjoint inBig h
    obtain ⟨y,hy,d⟩ := add_free subT hx freeT out full dense
    exact ⟨y,subT hy,fun eq => out (eq.symm ▸ hy),d⟩
  · obtain ⟨y,hy,d⟩ := S.touches_big dense hx inBig
    exact ⟨y,(S.big_inside hy).2.2,fun eq => inBig (eq.symm ▸ hy),d⟩

theorem all_two (hm : 1≤m) {A : Finset Plane} {D : ℝ} (size : A.card=2*m+1)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : Dense m A D) :
    ∀ x∈A, deg A x D=2 := by
  intro x hx
  obtain ⟨a,ha,xa,edge⟩ := positive hm size upper dense x hx
  obtain ⟨S⟩ := split hm size upper hx ha xa edge dense
  obtain ⟨b,hb,xb⟩ := S.touches_big dense hx (fun h => (S.big_inside h).2.1 rfl)
  have na : a∈neighbors A x D := mem_filter.mpr ⟨mem_erase.mpr ⟨xa.symm,ha⟩,edge⟩
  have nb : b∈neighbors A x D := mem_filter.mpr ⟨mem_erase.mpr ⟨(S.big_inside hb).2.1,(S.big_inside hb).2.2⟩,xb⟩
  have two : 1<(neighbors A x D).card := one_lt_card.mpr ⟨a,na,b,nb,(S.big_inside hb).1.symm⟩
  change 1<deg A x D at two
  have cap := degree_at_most_two hm size upper dense x hx
  omega

end Erdos132.OddDiameterPartition
#print axioms Erdos132.OddDiameterPartition.split
#print axioms Erdos132.OddDiameterPartition.Partition.touches_big
#print axioms Erdos132.OddDiameterPartition.degree_at_most_two
#print axioms Erdos132.OddDiameterPartition.all_two
