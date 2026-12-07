import OddDiameterPartition

namespace Erdos132.OddDiameterExceptions
open Finset OddDiameterPartition
open Erdos132.CircleIncidence (Plane)
open Erdos132.PinnedIncidences
open Erdos132.DiameterMatchingCrossings (side separate)
open scoped Classical

theorem saturated {m : Nat} (hm : 1≤m) {B : Finset Plane} {D : ℝ} (size : B.card=2*m+1)
    (upper : ∀ x∈B, ∀ y∈B, dist x y≤D) (dense : Dense m B D) :
    (edges B D).card=2*B.card := by
  calc
    _ = ∑ x∈B, deg B x D := (column B D).symm
    _ = ∑ _x∈B, (2:ℕ) := sum_congr rfl (all_two hm size upper dense)
    _ = 2*B.card := by simp [Nat.mul_comm]

private theorem edge_mono {B A : Finset Plane} {D : ℝ} (sub : B⊆A) : edges B D⊆edges A D := by
  rintro ⟨x,y⟩ h
  obtain ⟨old,eq⟩ := mem_filter.mp h
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp old
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,eq⟩

private theorem upper_edges {B : Finset Plane} {D : ℝ}
    (upper : ∀ x∈B, ∀ y∈B, dist x y≤D) : (edges B D).card≤2*B.card := by
  rw [←column]
  exact (Erdos132.DiameterDegree.supported_degree_sum B D upper).trans
    (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _)))

theorem one_into {m : Nat} (hm : 1≤m) {A B : Finset Plane} {D : ℝ} (sub : B⊆A)
    (size : B.card=2*m+1) (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : Dense m B D)
    {x : Plane} (hx : x∈A) (out : x∉B) {u v : Plane} (hu : u∈B) (hv : v∈B)
    (xu : dist x u=D) (xv : dist x v=D) : u=v := by
  classical
  by_contra ne
  have ux : u≠x := fun e => out (e ▸ hu)
  have vx : v≠x := fun e => out (e ▸ hv)
  let S := insert x B
  let F : Finset (Plane×Plane) := {(x,u),(u,x),(x,v),(v,x)}
  have four : F.card=4 := by simp [F,ux,ux.symm,vx,vx.symm,ne,ne.symm]
  have dis : Disjoint (edges B D) F := by
    apply disjoint_left.mpr
    intro q old small
    obtain ⟨a,b,_⟩ := mem_offDiag.mp (mem_filter.mp old).1
    simp only [F,mem_insert,mem_singleton] at small
    rcases small with rfl|rfl|rfl|rfl <;> first | exact out a | exact out b
  have ad {a b : Plane} (ha : a∈S) (hb : b∈S) (ne : a≠b) (e : dist a b=D) : (a,b)∈edges S D :=
    mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,ne⟩,e⟩
  have ha : x∈S := mem_insert_self _ _
  have hU : u∈S := mem_insert_of_mem hu
  have hV : v∈S := mem_insert_of_mem hv
  have extra : F⊆edges S D := by
    intro q h
    simp only [F,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ad ha hU ux.symm xu
    · exact ad hU ha ux ((dist_comm _ _).trans xu)
    · exact ad ha hV vx.symm xv
    · exact ad hV ha vx ((dist_comm _ _).trans xv)
  have inside : S⊆A := insert_subset hx sub
  have cap := upper_edges (B:=S) (fun a ha b hb => upper a (inside ha) b (inside hb))
  have low := card_le_card (union_subset (edge_mono (subset_insert x B)) extra)
  have sat := saturated hm size (fun a ha b hb => upper a (sub ha) b (sub hb)) dense
  have cardS : S.card=B.card+1 := card_insert_of_notMem out
  rw [card_union_of_disjoint dis,sat,four] at low
  rw [cardS] at cap
  omega

theorem multiplicity_mono {A B : Finset Plane} {d : ℝ} (sub : B⊆A) :
    OMA.S_erdos_132.pairMultiplicity B d ≤ OMA.S_erdos_132.pairMultiplicity A d := by
  have h := card_le_card (edge_mono (D:=d) sub)
  rw [twice_multiplicity,twice_multiplicity] at h
  omega

theorem diameter_cap {A : Finset Plane} {D : ℝ} (upper : ∀x∈A,∀y∈A,dist x y≤D) :
    OMA.S_erdos_132.pairMultiplicity A D≤A.card := by
  have h := upper_edges upper
  rw [twice_multiplicity] at h
  omega

/-- A line through a diameter disjoint from the odd dense set would give
two independent parts of size at most m covering 2m+1 sites. -/
theorem no_external_edge {m : Nat} {A B : Finset Plane} {D : ℝ} (sub : B⊆A)
    (size : B.card=2*m+1) (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : Dense m B D)
    {x y : Plane} (hx : x∈A) (hy : y∈A) (outsideX : x∉B) (outsideY : y∉B) :
    dist x y≠D := by
  classical
  intro distXY
  let pos := B.filter (fun z => 0≤side x y z)
  let neg := B.filter (fun z => ¬0≤side x y z)
  have split {u v : Plane} (hu : u∈B) (hv : v∈B) (e : dist u v=D) :
      side x y u*side x y v<0 :=
    separate hx hy (sub hu) (sub hv) distXY e (fun e => outsideX (e ▸ hu))
      (fun e => outsideY (e ▸ hu)) (fun e => outsideX (e ▸ hv)) (fun e => outsideY (e ▸ hv)) upper
  have p : pos.card≤m := dense pos (filter_subset _ _) (by
    intro a ha b hb _ e
    obtain ⟨ia,sa⟩ := mem_filter.mp ha
    obtain ⟨ib,sb⟩ := mem_filter.mp hb
    exact (not_lt_of_ge (mul_nonneg sa sb)) (split ia ib e))
  have n : neg.card≤m := dense neg (filter_subset _ _) (by
    intro a ha b hb _ e
    obtain ⟨ia,sa⟩ := mem_filter.mp ha
    obtain ⟨ib,sb⟩ := mem_filter.mp hb
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge sa) (le_of_not_ge sb))) (split ia ib e))
  have dis : Disjoint pos neg := disjoint_left.mpr (fun _ h j => (mem_filter.mp j).2 (mem_filter.mp h).2)
  have both : pos∪neg=B := by ext z; simp [pos,neg]; tauto
  have h := card_union_of_disjoint dis
  rw [both,size] at h
  omega

theorem outside_degree {m : Nat} (hm : 1≤m) {A B : Finset Plane} {D : ℝ} (sub : B⊆A)
    (size : B.card=2*m+1) (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : Dense m B D)
    {x : Plane} (hx : x∈A) (out : x∉B) : deg A x D≤1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨ou,xu⟩ := mem_filter.mp hu
  obtain ⟨ov,xv⟩ := mem_filter.mp hv
  have goes_in {z : Plane} (hz : z∈A) (e : dist x z=D) : z∈B := by
    by_contra h
    exact no_external_edge sub size upper dense hx hz out h e
  exact one_into hm sub size upper dense hx out (goes_in (mem_erase.mp ou).2 xu) (goes_in (mem_erase.mp ov).2 xv) xu xv

private theorem deg_mono {B A : Finset Plane} (sub : B⊆A) (x : Plane) (D : ℝ) :
    deg B x D≤deg A x D := by
  apply card_le_card
  intro y h
  obtain ⟨mem,e⟩ := mem_filter.mp h
  obtain ⟨ne,hy⟩ := mem_erase.mp mem
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,sub hy⟩,e⟩

/-- At most one deletion from an even configuration can lack a diameter-free
subset of exactly half the original size. -/
theorem exceptional_deletions {m : Nat} (hm : 1≤m) {A : Finset Plane} {D : ℝ}
    (size : A.card=2*m+2) (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) :
    (A.filter (fun x => Dense m (A.erase x) D)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨inX,dx⟩ := mem_filter.mp hx
  obtain ⟨inY,dy⟩ := mem_filter.mp hy
  by_contra xy
  have cs {z : Plane} (hz : z∈A) : (A.erase z).card=2*m+1 := by rw [card_erase_of_mem hz,size]; omega
  have one := outside_degree hm (erase_subset x A) (cs inX) upper dx inX (by simp)
  have two := all_two hm (cs inY) (fun u hu v hv => upper u (erase_subset _ _ hu) v (erase_subset _ _ hv)) dy
    x (mem_erase.mpr ⟨xy,inX⟩)
  have mono := deg_mono (erase_subset y A) x D
  omega

/-- Any obstructing odd subset is the uniquely determined set of all sites
with at least two neighbours at the global diameter. -/
theorem recover_core {m : Nat} (hm : 1≤m) {A B : Finset Plane} {D : ℝ} (sub : B⊆A)
    (size : B.card=2*m+1) (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : Dense m B D) :
    A.filter (fun x => 2≤deg A x D)=B := by
  ext x
  constructor
  · intro h
    obtain ⟨hx,high⟩ := mem_filter.mp h
    by_contra out
    have cap := outside_degree hm sub size upper dense hx out
    omega
  · intro hx
    refine mem_filter.mpr ⟨sub hx,?_⟩
    have two := all_two hm size (fun u hu v hv => upper u (sub hu) v (sub hv)) dense x hx
    have mono := deg_mono sub x D
    omega

theorem unique_core {m k : Nat} (hm : 1≤m) (hk : 1≤k) {A B C : Finset Plane} {D : ℝ}
    (old : B⊆A) (new : C⊆A) (first : B.card=2*m+1) (second : C.card=2*k+1)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (db : Dense m B D) (dc : Dense k C D) : B=C :=
  (recover_core hm old first upper db).symm.trans (recover_core hk new second upper dc)

/-- Every odd subset except possibly the canonical degree-two-or-more
support has a strict majority avoiding the original diameter. -/
theorem independent_majority_of_ne_core {m : Nat} (hm : 1≤m) {A B : Finset Plane} {D : ℝ}
    (old : B⊆A) (size : B.card=2*m+1) (upper : ∀ x∈A, ∀ y∈A, dist x y≤D)
    (different : B≠A.filter (fun x => 2≤deg A x D)) :
    ∃ H⊆B, H.card=m+1 ∧ Independent H D := by
  have no : ¬Dense m B D := fun h => different (recover_core hm old size upper h).symm
  unfold Dense at no
  push_neg at no
  obtain ⟨S,sub,free,big⟩ := no
  obtain ⟨H,inside,n⟩ := Finset.exists_subset_card_eq (by omega : m+1≤S.card)
  exact ⟨H,inside.trans sub,n,fun x hx y hy => free x (inside hx) y (inside hy)⟩

end Erdos132.OddDiameterExceptions
#print axioms Erdos132.OddDiameterExceptions.saturated
#print axioms Erdos132.OddDiameterExceptions.one_into
#print axioms Erdos132.OddDiameterExceptions.no_external_edge
#print axioms Erdos132.OddDiameterExceptions.outside_degree
#print axioms Erdos132.OddDiameterExceptions.exceptional_deletions
#print axioms Erdos132.OddDiameterExceptions.recover_core
#print axioms Erdos132.OddDiameterExceptions.unique_core
#print axioms Erdos132.OddDiameterExceptions.independent_majority_of_ne_core
