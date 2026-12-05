import AntipodalRadii
import PlanarGram

namespace Erdos132.AntipodalGeometry

open Finset Erdos132.PlanarGram
open scoped Classical

noncomputable def radiusSq (x : Plane) : ℝ := sqDist x 0

noncomputable def radii (A : Finset Plane) : Finset ℝ :=
  (A.image radiusSq).filter (fun r => 0 < r)

def ClosedUnderNeg (A : Finset Plane) : Prop := ∀ x ∈ A, -x ∈ A

/-- Every realized positive distance is realized across the center. -/
def AllAntipodal (A : Finset Plane) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ z ∈ A, dist x y = dist z (-z)

theorem radius_neg (x : Plane) : radiusSq (-x) = radiusSq x := by
  simp [radiusSq,sqDist]

theorem opposite_square (x : Plane) : sqDist x (-x) = 4*radiusSq x := by
  simp only [radiusSq,sqDist_coords,PiLp.zero_apply,PiLp.neg_apply]
  ring

theorem sum_squares (x y : Plane) :
    sqDist x y + sqDist x (-y) = 2*(radiusSq x+radiusSq y) := by
  simp only [radiusSq,sqDist_coords,PiLp.zero_apply,PiLp.neg_apply]
  ring

private theorem radius_mem {A : Finset Plane} {x : Plane}
    (mem : x ∈ A) (positive : 0 < radiusSq x) : radiusSq x ∈ radii A :=
  mem_filter.mpr ⟨mem_image_of_mem _ mem,positive⟩

private theorem realize {A : Finset Plane} (all : AllAntipodal A)
    {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) (different : x ≠ y) :
    ∃ r ∈ radii A, sqDist x y = 4*r := by
  obtain ⟨z,hz,len⟩ := all x hx y hy different
  have eq : sqDist x y = 4*radiusSq z := by
    rw [← opposite_square z]
    exact congrArg (fun t : ℝ => t^2) len
  exact ⟨radiusSq z,radius_mem hz (by linarith only [eq,sqDist_pos different]),eq⟩

/-- Every two sites distinct up to sign give two positive squared radii,
whose scaled sum is fixed by the parallelogram identity. -/
private theorem two_images {A : Finset Plane} (symm : ClosedUnderNeg A) (all : AllAntipodal A)
    {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) (diff : x ≠ y) (opp : x ≠ -y) :
    ∃ u ∈ radii A, ∃ v ∈ radii A, 2*(u+v) = radiusSq x+radiusSq y := by
  obtain ⟨u,hu,du⟩ := realize all hx hy diff
  obtain ⟨v,hv,dv⟩ := realize all hx (symm y hy) opp
  exact ⟨u,hu,v,hv,by linarith only [du,dv,sum_squares x y]⟩

theorem spectrum_descends (A : Finset Plane) (symm : ClosedUnderNeg A) (all : AllAntipodal A) :
    Erdos132.AntipodalRadii.Descends (radii A) := by
  intro r hr s hs lt
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hr).1
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_filter.mp hs).1
  have diff : x ≠ y := fun h => (ne_of_lt lt) (congrArg radiusSq h)
  have opp : x ≠ -y := fun h => (ne_of_lt lt) ((congrArg radiusSq h).trans (radius_neg y))
  obtain ⟨u,hu,v,hv,eq⟩ := two_images symm all hx hy diff opp
  have pu := (mem_filter.mp hu).2
  have pv := (mem_filter.mp hv).2
  exact ⟨u,hu,v,hv,by linarith only [eq,lt,pv],by linarith only [eq,lt,pu],eq⟩

/-- Each occupied radius supports just one antipodal pair. At the smaller
radius there is no possible shorter positive radius; at the larger one the
two candidate squared distances would have the wrong sum. -/
private theorem same_or_opposite {A : Finset Plane} (symm : ClosedUnderNeg A)
    (all : AllAntipodal A) {a : ℝ} (_pa : 0 < a)
    (levels : ∀ r ∈ radii A, r = a ∨ r = 3*a)
    {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) (posx : 0 < radiusSq x)
    (same : radiusSq x = radiusSq y) : x = y ∨ x = -y := by
  by_contra! other
  obtain ⟨u,hu,v,hv,eq⟩ := two_images symm all hx hy other.1 other.2
  have pu := (mem_filter.mp hu).2
  have pv := (mem_filter.mp hv).2
  have us : u < radiusSq x := by linarith only [same,eq,pv]
  have vs : v < radiusSq x := by linarith only [same,eq,pu]
  rcases levels _ (radius_mem hx posx) with h|h <;>
    rcases levels u hu with i|i <;> rcases levels v hv with j|j <;>
    linarith only [eq,same,us,vs,h,i,j,_pa]

/-- A nontrivial set with only antipodal lengths cannot contain its center. -/
private theorem center_absent {A : Finset Plane} (all : AllAntipodal A)
    (nonempty : (radii A).Nonempty) : (0 : Plane) ∉ A := by
  intro origin
  obtain ⟨a,ha,least⟩ := (radii A).exists_min_image id nonempty
  have pos := (mem_filter.mp ha).2
  obtain ⟨x,hx,hax⟩ := mem_image.mp (mem_filter.mp ha).1
  have diff : x ≠ 0 := by
    intro eq
    rw [eq] at hax
    have zero : radiusSq (0 : Plane) = 0 := by simp [radiusSq,sqDist]
    linarith only [zero,hax,pos]
  obtain ⟨t,ht,eq⟩ := realize all hx origin diff
  change radiusSq x = 4*t at eq
  have low : a ≤ t := least t ht
  linarith only [hax,pos,eq,low]

/-- A finite centrally symmetric configuration in which every length is an
antipodal length has at most four sites. -/
theorem card_le_four (A : Finset Plane) (symm : ClosedUnderNeg A) (all : AllAntipodal A) :
    A.card ≤ 4 := by
  classical
  rcases (radii A).eq_empty_or_nonempty with empty | nonempty
  · have sub : A ⊆ {(0 : Plane)} := by
      intro x hx
      apply mem_singleton.mpr
      by_contra ne
      have yes := radius_mem hx (sqDist_pos ne)
      rw [empty] at yes
      exact notMem_empty _ yes
    exact (card_le_card sub).trans (by simp)
  obtain ⟨a,ha,pos,levels⟩ := Erdos132.AntipodalRadii.two_levels _ (fun _ h => (mem_filter.mp h).2)
    (spectrum_descends A symm all) nonempty
  let fiber (r : ℝ) := A.filter (fun x => radiusSq x = r)
  have root := center_absent all nonempty
  have xpos (x : Plane) (hx : x ∈ A) : 0 < radiusSq x :=
    sqDist_pos (fun h => root (h ▸ hx))
  have cap (r : ℝ) : (fiber r).card ≤ 2 := by
    rcases (fiber r).eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simp [h]
    have sub : fiber r ⊆ {x,-x} := by
      intro y hy
      have a1 := mem_filter.mp hy
      have a2 := mem_filter.mp hx
      have eq := same_or_opposite symm all pos levels a1.1 a2.1 (xpos y a1.1) (a1.2.trans a2.2.symm)
      simpa only [mem_insert,mem_singleton] using eq
    exact (card_le_card sub).trans (by simpa using card_insert_le x ({-x} : Finset Plane))
  have cover : A ⊆ fiber a ∪ fiber (3*a) := by
    intro x hx
    rcases levels _ (radius_mem hx (xpos x hx)) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  have size := (card_le_card cover).trans (card_union_le _ _)
  have f := cap a
  have g := cap (3*a)
  omega

end Erdos132.AntipodalGeometry

#print axioms Erdos132.AntipodalGeometry.spectrum_descends
#print axioms Erdos132.AntipodalGeometry.card_le_four
