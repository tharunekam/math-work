import PlanarGram
import Mathlib

namespace PinnedPencils.AntipodalUpperRanks
open Erdos132.PlanarGram Finset
open scoped Classical

noncomputable def opposite (o x : Plane) : Plane := (o+o)-x

theorem involution (o x : Plane) : opposite o (opposite o x)=x := by
  unfold opposite
  abel

private theorem square_pair (o v x : Plane) :
    (dist x v)^2+(dist (opposite o x) v)^2=2*(dist x o)^2+2*(dist v o)^2 := by
  change sqDist x v+sqDist (opposite o x) v=2*sqDist x o+2*sqDist v o
  simp only [sqDist_coords,opposite,PiLp.sub_apply,PiLp.add_apply]
  ring

/-- For any v distinct from the centre, one member of every antipodal
pair on the r-circle is strictly farther than r from v. -/
theorem one_long {o v x : Plane} {r : ℝ} (diff : v≠o) (shell : dist x o=r) :
    r<dist x v ∨ r<dist (opposite o x) v := by
  have rr : 0≤r := by rw [←shell]; exact dist_nonneg
  by_contra! both
  obtain ⟨h₁,h₂⟩ := both
  have a := (sq_le_sq₀ dist_nonneg rr).mpr h₁
  have b := (sq_le_sq₀ dist_nonneg rr).mpr h₂
  have h := square_pair o v x
  rw [shell] at h
  nlinarith only [a,b,h,sq_pos_of_pos (dist_pos.mpr diff)]

/-- A large symmetric shell guarantees many distinct pinned distances
above its radius from every other point. The observation point and the
centre may each lie either inside or outside A. -/
theorem larger_distances (A C : Finset Plane) (subset : C⊆A)
    {o v : Plane} (diff : v≠o) (r : ℝ)
    (shell : ∀x∈C, dist x o=r) (closed : ∀x∈C,opposite o x∈C) :
    C.card≤4*((A.image (fun x=>dist x v)).filter (r<·)).card := by
  classical
  let B := C.filter (fun x=>r<dist x v)
  let D := (A.image (fun x=>dist x v)).filter (r<·)
  have cover : C⊆ B∪B.image (opposite o) := by
    intro x hx
    rcases one_long diff (shell x hx) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨opposite o x,mem_filter.mpr ⟨closed x hx,h⟩,involution o x⟩)
  have paired : C.card≤2*B.card := by
    calc
      C.card≤(B∪B.image (opposite o)).card := card_le_card cover
      _≤B.card+(B.image (opposite o)).card := card_union_le _ _
      _≤B.card+B.card := Nat.add_le_add_left card_image_le _
      _=2*B.card := by omega
  have into (x : Plane) (hx : x∈B) : dist x v∈D := by
    obtain ⟨xc,long⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ (subset xc),long⟩
  have fibre (d : ℝ) (_ : d∈D) : (B.filter (fun x=>dist x v=d)).card≤2 := by
    by_contra! big
    obtain ⟨a,b,z,ha,hb,hz,ab,az,bz⟩ := two_lt_card_iff.mp big
    have data {x : Plane} (h : x∈B.filter (fun y=>dist y v=d)) :
        dist x o=r ∧ dist x v=d :=
      ⟨shell x (mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    obtain ⟨ao,av⟩ := data ha
    obtain ⟨bo,bv⟩ := data hb
    obtain ⟨zo,zv⟩ := data hz
    exact (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (V:=Plane) finrank_euclideanSpace_fin (Ne.symm diff) ab ao bo zo av bv zv).elim
      (Ne.symm az) (Ne.symm bz)
  have values : B.card≤2*D.card := card_le_mul_card_image_of_maps_to into 2 fibre
  change C.card≤4*D.card
  omega

/-- If the shell has more than 4(K−1) sites, every radius with fewer than
K larger pinned distances is strictly above the shell radius. -/
theorem selected_gt (A C : Finset Plane) (subset : C⊆A)
    {o v : Plane} (diff : v≠o) (r : ℝ)
    (shell : ∀x∈C,dist x o=r) (closed : ∀x∈C,opposite o x∈C)
    (K : ℕ) (large : 4*(K-1)<C.card) {s : ℝ}
    (rank : ((A.image (fun x=>dist x v)).filter (s<·)).card<K) : r<s := by
  classical
  by_contra! small
  have inc : (A.image (fun x=>dist x v)).filter (r<·) ⊆
      (A.image (fun x=>dist x v)).filter (s<·) := by
    intro d hd
    obtain ⟨hd,gt⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd,small.trans_lt gt⟩
  have cap := (card_le_card inc).trans_lt rank
  have total := larger_distances A C subset diff r shell closed
  omega

end PinnedPencils.AntipodalUpperRanks
#print axioms PinnedPencils.AntipodalUpperRanks.one_long
#print axioms PinnedPencils.AntipodalUpperRanks.larger_distances
#print axioms PinnedPencils.AntipodalUpperRanks.selected_gt
