import ThreeSpokeBinary
import ThreeSpokeSampling
import ThreeSpokeCells
import Mathlib.Data.Finset.Sort

namespace Erdos132.BinarySpokes
open Finset Erdos132.PlanarGram Erdos132.ThreeSpokeAlgebra
open scoped Classical

set_option maxHeartbeats 0 in
private theorem full_child : ∀f : Fin 4→Fin 4,9≤(∑i,(f i).val)→∃i,(f i).val=3 := by decide

private theorem valid_triangle (a b c : Plane) (ab : sqDist a b=1 ∨ sqDist a b=3)
    (ac : sqDist a c=1 ∨ sqDist a c=3) (bc : sqDist b c=1 ∨ sqDist b c=3) :
    delta (sqDist a b) (sqDist a c) (dot2 a b c)≠0 ∧ dot2 a b c≠0 ∧
    2*sqDist a b-dot2 a b c≠0 ∧ 2*sqDist a c-dot2 a b c≠0 := by
  have ca : sqDist c a=sqDist a c := by simp only [sqDist,dist_comm c a]
  have cb : sqDist c b=sqDist b c := by simp only [sqDist,dist_comm c b]
  rw [dot2_distance,ca,cb]
  rcases ab with h|h <;> rcases ac with k|k <;> rcases bc with j|j <;> rw [h,k,j] <;> norm_num [delta]

private theorem two_levels (P : Finset ℝ) (small : P.card≤2) :
    ∃l B : ℝ,B≠0 ∧ ∀x∈P,∃b : Bool,x=l+B*digit b := by
  classical
  let H : Finset ℝ := {0,1}
  have hc : H.card=2 := by norm_num [H]
  have cap : 2≤(P∪H).card := hc.symm.trans_le (card_le_card subset_union_right)
  obtain ⟨T,pt,_,tcard⟩ := exists_subsuperset_card_eq (subset_union_left : P⊆P∪H) small cap
  let e := T.orderEmbOfFin tcard
  have nz : 0<e 1-e 0 := sub_pos.mpr (e.strictMono (by decide))
  refine ⟨e 0,e 1-e 0,nz.ne',?_⟩
  intro x hx
  have range : x∈Set.range e := by
    rw [show Set.range e=(↑T:Set ℝ) from T.range_orderEmbOfFin tcard]
    exact pt hx
  obtain ⟨i,rfl⟩ := range
  fin_cases i
  · exact ⟨false,by simp [digit]⟩
  · exact ⟨true,by simp [digit]⟩

/-- A full child and five outsiders already need three cross lengths. -/
theorem three_cross_with_child (S : Finset Plane) (g : Plane→Fin 4) {c : ℝ} (pc : 0<c)
    (many : 8≤S.card) (d : Fin 4) (full : (S.filter (fun x=>g x=d)).card=3)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3) :
    3≤((S.offDiag.filter (fun e=>g e.1≠g e.2)).image (fun e=>dist e.1 e.2)).card := by
  classical
  let F (k : Fin 4) := S.filter (fun x=>g x=k)
  have hd : (F d).card=3 := full
  let iso := (F d).equivFinOfCardEq hd
  let v := fun k : Fin 3=>(iso.symm k).val
  have vi : Function.Injective v := fun _ _ eq=>iso.symm.injective (Subtype.ext eq)
  have vm (i : Fin 3) : v i∈S ∧ g (v i)=d := mem_filter.mp (iso.symm i).property
  let T := S \ F d
  have count : T.card+(F d).card=S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have outside (x : Plane) (hx : x∈T) : x∈S ∧ g x≠d := by
    obtain ⟨xs,xf⟩ := mem_sdiff.mp hx
    exact ⟨xs,fun eq=>xf (mem_filter.mpr ⟨xs,eq⟩)⟩
  let V := fun k=>c • v k
  have side (i j : Fin 3) (ne : i≠j) : sqDist (V i) (V j)=1 ∨ sqDist (V i) (V j)=3 := by
    simpa only [V,ThreeSpokeCells.scaled] using inside _ (vm i).1 _ (vm j).1 (fun eq=>ne (vi eq)) ((vm i).2.trans (vm j).2.symm)
  obtain ⟨det,aa,bb,cc⟩ := valid_triangle (V 0) (V 1) (V 2)
    (side _ _ (by decide)) (side _ _ (by decide)) (side _ _ (by decide))
  by_contra! low
  let lengths := (S.offDiag.filter (fun e=>g e.1≠g e.2)).image (fun e=>dist e.1 e.2)
  let P := lengths.image (fun z=>c^2*z^2)
  have smallP : P.card≤2 := by
    have sm : P.card≤lengths.card := card_image_le
    change lengths.card<3 at low
    omega
  obtain ⟨l,B,nz,covered⟩ := two_levels P smallP
  have spoke {x : Plane} (hx : x∈T) (i : Fin 3) : ∃k : Bool,sqDist (c • x) (V i)=l+B*digit k := by
    rw [show V i=c • v i from rfl,ThreeSpokeCells.scaled]
    apply covered
    have ne : g x≠g (v i) := fun eq=>(outside x hx).2 (eq.trans (vm i).2)
    exact mem_image.mpr ⟨dist x (v i),mem_image.mpr ⟨(x,v i),mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨(outside x hx).1,(vm i).1,fun eq=>ne (congrArg g eq)⟩,ne⟩,rfl⟩,rfl⟩
  let U := T.image (fun x=>c • x)
  have bound : U.card≤4 := by
    apply card_le_four U (V 0) (V 1) (V 2) l B nz det aa bb cc
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨u,hu⟩ := spoke hx 0
    obtain ⟨v,hv⟩ := spoke hx 1
    obtain ⟨w,hw⟩ := spoke hx 2
    exact ⟨(u,v,w),hu,hv,hw⟩
  have inj : Function.Injective (fun x : Plane=>c • x) := by
    intro x y eq
    have w := congrArg (fun z : Plane=>c⁻¹ • z) eq
    simpa [smul_smul,pc.ne'] using w
  have eq : U.card=T.card := card_image_of_injective _ inj
  omega

/-- At nine sites a four-cell partition with internal squared distance
ratio 1:3 must have at least three realized cross lengths. Empty cells are
allowed. This proof uses two-bit observer codes only. -/
theorem three_cross (S : Finset Plane) (g : Plane→Fin 4) {c : ℝ} (pc : 0<c)
    (many : 9≤S.card) (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3) :
    3≤((S.offDiag.filter (fun e=>g e.1≠g e.2)).image (fun e=>dist e.1 e.2)).card := by
  classical
  let F (k : Fin 4) := S.filter (fun x=>g x=k)
  let n (k : Fin 4) : Fin 4 := ⟨(F k).card,Nat.lt_succ_of_le (small k)⟩
  have total : S.card=∑i,(n i).val := card_eq_sum_card_fiberwise (fun x _=>mem_univ (g x))
  obtain ⟨d,hd⟩ := full_child n (many.trans_eq total)
  change (F d).card=3 at hd
  exact three_cross_with_child S g pc (by omega) d hd inside

#print axioms three_cross_with_child
#print axioms three_cross
end Erdos132.BinarySpokes
