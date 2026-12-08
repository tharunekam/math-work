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

#print axioms four_cross_lengths
#print axioms four_cross_of_disjoint_diameter
end Erdos132.ThreeSpokeBatch
