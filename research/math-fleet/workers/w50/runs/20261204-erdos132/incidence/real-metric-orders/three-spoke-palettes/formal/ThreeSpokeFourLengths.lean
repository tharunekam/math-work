import ThreeSpokeExactlyNine
import ThreeSpokeDiameterCell
import Mathlib.Data.Finset.Sort

namespace Erdos132.ThreeSpokeBatch
open Finset Erdos132.PlanarGram
open scoped Classical

noncomputable def crossLengths (S : Finset Plane) (g : Plane→Fin 4) : Finset ℝ :=
  (S.offDiag.filter (fun e=>g e.1≠g e.2)).image (fun e=>dist e.1 e.2)

private theorem ordered_three (P : Finset ℝ) (small : P.card≤3) :
    ∃l m u : ℝ,l<m ∧ m<u ∧ ∀z∈P,z∈([l,m,u]:List ℝ) := by
  classical
  let B : Finset ℝ := {0,1,2}
  have three : B.card=3 := by norm_num [B]
  have cap : 3≤(P∪B).card := calc
    3 = B.card := three.symm
    _ ≤ (P∪B).card := card_le_card subset_union_right
  obtain ⟨T,pt,_,count⟩ := exists_subsuperset_card_eq (subset_union_left : P⊆P∪B) small cap
  let e := T.orderEmbOfFin count
  refine ⟨e 0,e 1,e 2,e.strictMono (by decide),e.strictMono (by decide),?_⟩
  intro z hz
  have range : z∈Set.range e := by
    rw [show Set.range e=(↑T:Set ℝ) from T.range_orderEmbOfFin count]
    exact pt hz
  obtain ⟨k,rfl⟩ := range
  fin_cases k <;> simp

set_option maxHeartbeats 0 in
private theorem four_occupied : ∀f : Fin 4→Fin 4,
    10≤(∑i,(f i).val) → ∀i,0<(f i).val := by decide

/-- A ten-site cell with at most three sites per child needs at least FOUR
distinct realized cross-child Euclidean lengths. Neither the labels nor
the occupancy of the four children need to be specified. -/
theorem four_cross_lengths (S : Finset Plane) (g : Plane→Fin 4) {c : ℝ} (pc : 0<c)
    (many : 10≤S.card) (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3)
    (short : ∀(v : Fin 3→Plane), Function.Injective v→(∀i,v i∈S)→
      (∀i,g (v i)=g (v 0))→∃i j,i≠j ∧ c^2*sqDist (v i) (v j)=1) :
    4≤(crossLengths S g).card := by
  classical
  let F (k : Fin 4) := S.filter (fun x=>g x=k)
  let n (k : Fin 4) : Fin 4 := ⟨(F k).card,Nat.lt_succ_of_le (small k)⟩
  have total : S.card=∑i,(n i).val :=
    card_eq_sum_card_fiberwise (fun x _=>mem_univ (g x))
  have occ (k : Fin 4) : ∃x∈S,g x=k := by
    have h : 0<(F k).card := four_occupied n (many.trans_eq total) k
    obtain ⟨x,mem⟩ := card_pos.mp h
    exact ⟨x,(mem_filter.mp mem).1,(mem_filter.mp mem).2⟩
  by_contra! tooFew
  let P := (crossLengths S g).image (fun r=>c^2*r^2)
  have atMost : P.card≤3 := card_image_le.trans (by omega)
  obtain ⟨l,m,u,lm,mu,cover⟩ := ordered_three P atMost
  have outside (x : Plane) (hx : x∈S) (y : Plane) (hy : y∈S) (ne : g x≠g y) :
      c^2*sqDist x y∈([l,m,u]:List ℝ) := by
    apply cover
    apply mem_image.mpr
    refine ⟨dist x y,mem_image.mpr ⟨(x,y),?_,rfl⟩,rfl⟩
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,fun w=>ne (congrArg g w)⟩,ne⟩
  have nine := exact_nine S g pc lm mu (by omega) small occ inside outside short
  omega

theorem four_cross_of_disjoint_diameter (A S : Finset Plane) (sub : S⊆A) (g : Plane→Fin 4)
    {c : ℝ} (pc : 0<c) (bound : ∀x∈A,∀y∈A,c^2*sqDist x y≤3)
    {a b : Plane} (ha : a∈A) (hb : b∈A) (ab : a≠b) (diam : c^2*sqDist a b=3)
    (outa : a∉S) (outb : b∉S) (many : 10≤S.card) (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3) :
    4≤(crossLengths S g).card :=
  four_cross_lengths S g pc many small inside
    (short_from_diameter A S sub g pc bound ha hb ab diam outa outb inside)


set_option maxHeartbeats 0 in
private theorem two_full : ∀f : Fin 4→Fin 4,
    10≤(∑i,(f i).val) → ∃a b : Fin 4,a≠b ∧ (f a).val=3 ∧ (f b).val=3 := by decide

/-- The ten-site lower bound is entirely local. A diameter need not be
attained, and its endpoints need not lie outside the cell. -/
theorem four_cross_of_local_bound (S : Finset Plane) (g : Plane→Fin 4) {c : ℝ} (pc : 0<c)
    (many : 10≤S.card) (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (bound : ∀x∈S,∀y∈S,c^2*sqDist x y≤3)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3) :
    4≤(crossLengths S g).card := by
  classical
  let F (k : Fin 4) := S.filter (fun x=>g x=k)
  let n (k : Fin 4) : Fin 4 := ⟨(F k).card,Nat.lt_succ_of_le (small k)⟩
  have total : S.card=∑i,(n i).val :=
    card_eq_sum_card_fiberwise (fun x _=>mem_univ (g x))
  have cap := many.trans_eq total
  have occ (k : Fin 4) : ∃x∈S,g x=k := by
    have h : 0<(F k).card := four_occupied n cap k
    obtain ⟨x,hx⟩ := card_pos.mp h
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  obtain ⟨a,b,ab,fullA,fullB⟩ := two_full n cap
  obtain ⟨v,X,t,vi,xi,sur,vm,xm⟩ := ThreeSpokeSampling.from_four_at S g (by omega) a fullA occ
  obtain ⟨w,Y,u,wi,yi,sur',wm,ym⟩ := ThreeSpokeSampling.from_four_at S g (by omega) b fullB occ
  let Short (v : Fin 3→Plane) := ∃i j,i≠j ∧ c^2*sqDist (v i) (v j)=1
  have atLeast : Short v ∨ Short w := by
    by_contra neither
    have allThree (k : Fin 4) (z : Fin 3→Plane) (zi : Function.Injective z)
        (atK : ∀i,z i∈S ∧ g (z i)=k) (no : ¬Short z) (i j : Fin 3) (ne : i≠j) :
        c^2*sqDist (z i) (z j)=3 := by
      apply (inside _ (atK i).1 _ (atK j).1 (fun eq=>ne (zi eq)) ((atK i).2.trans (atK j).2.symm)).resolve_left
      exact fun eq=>no ⟨i,j,ne,eq⟩
    have pos : 0<c^2 := sq_pos_of_pos pc
    have eq3 {x y : Plane} (h : c^2*sqDist x y=3) : sqDist x y=3/c^2 :=
      (eq_div_iff pos.ne').mpr ((mul_comm _ _).trans h)
    have av := allThree a v vi vm (fun h=>neither (Or.inl h))
    have bw := allThree b w wi wm (fun h=>neither (Or.inr h))
    have disj (i j : Fin 3) : w i≠v j := fun eq=>
      ab (((vm j).2.symm.trans (congrArg g eq.symm)).trans (wm i).2)
    exact Erdos132.DiameterSeparation.no_diameter_triangle_outside_edge S (3/c^2)
      (fun x hx y hy=>(le_div_iff₀ pos).mpr (by rw [mul_comm]; exact bound x hx y hy))
      (w 0) (w 1) v (wm 0).1 (wm 1).1 (fun i=>(vm i).1) (wi.ne (by decide))
      (eq3 (bw 0 1 (by decide))) (disj 0) (disj 1) (fun i j ne=>eq3 (av i j ne))
  by_contra! tooFew
  let P := (crossLengths S g).image (fun r=>c^2*r^2)
  have atMost : P.card≤3 := card_image_le.trans (by omega)
  obtain ⟨l,m,h,lm,mh,cover⟩ := ordered_three P atMost
  have ext (x : Plane) (hx : x∈S) (y : Plane) (hy : y∈S) (ne : g x≠g y) :
      c^2*sqDist x y∈([l,m,h]:List ℝ) := by
    apply cover
    exact mem_image.mpr ⟨dist x y,mem_image.mpr ⟨(x,y),mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨hx,hy,fun eq=>ne (congrArg g eq)⟩,ne⟩,rfl⟩,rfl⟩
  have useTriangle (d : Fin 4) (z : Fin 3→Plane) (Z : Fin 6→Plane) (colour : Fin 6→Fin 3)
      (zi : Function.Injective z) (Zi : Function.Injective Z) (all : Function.Surjective colour)
      (zm : ∀i,z i∈S ∧ g (z i)=d) (ZM : ∀i,Z i∈S ∧ g (Z i)=d.succAbove (colour i))
      (short : Short z) : False := by
    obtain ⟨shape,o,p,q,X',col,inj,surj,sh,sp,within,cross⟩ :=
      ThreeSpokeCells.sample_at S g pc [l,m,h] d z Z colour zi Zi all zm ZM inside ext short
    let B := m-l
    let t := (h-l)/B
    have bp : 0<B := sub_pos.mpr lm
    have middle : l+B=m := by dsimp [B]; ring
    have high : l+B*t=h := by dsimp [t]; field_simp [bp.ne'] <;> ring
    have tp : 1<t := (lt_div_iff₀ bp).mpr (by dsimp [B]; linarith)
    have palette := two_gap_classification shape o p q X' inj col surj bp tp sh
      (by simpa only [middle,high] using sp) within (by simpa only [middle,high] using cross)
    rw [middle,high] at palette
    have card : S.card≤9 := by
      rcases palette with ⟨low,mid,top⟩|⟨low,mid,top⟩
      · apply ThreeSpokeSixSlots.cell_cap_at S g pc false small inside _ d z zi zm short
        intro x hx y hy ne
        simpa [ThreeSpokeSixSlots.levels,ThreeSpokeSixSlots.unitLevel,low,mid,top] using ext x hx y hy ne
      · apply ThreeSpokeSixSlots.cell_cap_at S g pc true small inside _ d z zi zm short
        intro x hx y hy ne
        simpa [ThreeSpokeSixSlots.levels,ThreeSpokeSixSlots.unitLevel,low,mid,top] using ext x hx y hy ne
    omega
  exact atLeast.elim (useTriangle a v X t vi xi sur vm xm) (useTriangle b w Y u wi yi sur' wm ym)

#print axioms four_cross_of_local_bound

#print axioms four_cross_lengths
#print axioms four_cross_of_disjoint_diameter
end Erdos132.ThreeSpokeBatch
