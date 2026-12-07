import TwelveTriangularMetric
import TwelveTriangularTable
import Mathlib.Tactic.NormNum

namespace Erdos132.TwelveTriangular
open Erdos132.PlanarGram (Plane sqDist)
open Metric (weight chart_distance origin_weight)
noncomputable section

def Located (o b c : Plane) (L : ℝ) (p : Plane) (i : Site) : Prop :=
  weight o b p=L*((coords i).1 : ℝ) ∧ weight o c p=L*((coords i).2 : ℝ)

private theorem cast_q (z : UV) : (q z : ℝ)=(z.1 : ℝ)^2-(z.1 : ℝ)*(z.2 : ℝ)+(z.2 : ℝ)^2 := by
  simp [q]

theorem locate (o b c p : Plane) {L : ℝ} (pos : 0<L)
    (ob : sqDist o b=L) (oc : sqDist o c=L) (bc : sqDist b c=L)
    (i j k : Code) (ha : sqDist o p=L*(palette i : ℝ))
    (hb : sqDist b p=L*(palette j : ℝ)) (hc : sqDist c p=L*(palette k : ℝ)) :
    ∃ m : Site, Located o b c L p m := by
  have u : weight o b p=L*((fromCodes i j k).1 : ℝ) := by
    simp only [weight,ob,ha,hb,fromCodes,Int.cast_sub,Int.cast_add,Int.cast_one]
    ring
  have v : weight o c p=L*((fromCodes i j k).2 : ℝ) := by
    simp only [weight,oc,ha,hc,fromCodes,Int.cast_sub,Int.cast_add,Int.cast_one]
    ring
  have h := chart_distance o b c p o pos ob oc bc
  simp only [origin_weight,sub_zero,Metric.flip p o,ha,u,v] at h
  have factored : L^2*((q (fromCodes i j k) : ℝ)-3*(palette i : ℝ))=0 := by
    rw [cast_q]
    linear_combination -h
  have realEq := sub_eq_zero.mp ((mul_eq_zero.mp factored).resolve_left (pow_ne_zero _ pos.ne'))
  have integral : q (fromCodes i j k)=3*palette i := by exact_mod_cast realEq
  obtain ⟨m,hm⟩ := coordinate_lookup i j k integral
  exact ⟨m,by simpa only [Located,hm] using And.intro u v⟩

theorem located_distance {o b c p r : Plane} {L : ℝ} {i j : Site} (pos : 0<L)
    (ob : sqDist o b=L) (oc : sqDist o c=L) (bc : sqDist b c=L)
    (hi : Located o b c L p i) (hj : Located o b c L r j) :
    3*sqDist p r=L*(level i j : ℝ) := by
  have h := chart_distance o b c p r pos ob oc bc
  rw [hi.1,hi.2,hj.1,hj.2] at h
  have z : L*(3*sqDist p r-L*(level i j : ℝ))=0 := by
    simp only [level,cast_q,Int.cast_sub]
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left pos.ne')

theorem located_unique {o b c p : Plane} {L : ℝ} {i j : Site} (pos : 0<L)
    (hi : Located o b c L p i) (hj : Located o b c L p j) : i=j := by
  apply distinct_coords
  apply Prod.ext
  · have e := mul_left_cancel₀ pos.ne' (hi.1.symm.trans hj.1)
    exact_mod_cast e
  · have e := mul_left_cancel₀ pos.ne' (hi.2.symm.trans hj.2)
    exact_mod_cast e

def HasPalette (A : Finset Plane) (L : ℝ) : Prop :=
  ∀ p∈A,∀ r∈A,∃ i : Code,sqDist p r=L*(palette i : ℝ)

/-- The finite chart enumerates every actual site and preserves all squared
distances, with the three frame points assigned their fixed indices. -/
theorem encoding (A : Finset Plane) {o b c : Plane} (ho : o∈A) (hb : b∈A) (hc : c∈A)
    {L : ℝ} (pos : 0<L) (ob : sqDist o b=L) (oc : sqDist o c=L) (bc : sqDist b c=L)
    (paletteA : HasPalette A L) :
    ∃ f : ↥A ↪ Site,
      f ⟨o,ho⟩=0 ∧ f ⟨b,hb⟩=1 ∧ f ⟨c,hc⟩=2 ∧
      ∀ p r : ↥A,3*sqDist (p : Plane) (r : Plane)=L*(level (f p) (f r) : ℝ) := by
  classical
  have existsAt (p : ↥A) : ∃ i, Located o b c L p.val i := by
    obtain ⟨i,hi⟩ := paletteA o ho p.val p.property
    obtain ⟨j,hj⟩ := paletteA b hb p.val p.property
    obtain ⟨k,hk⟩ := paletteA c hc p.val p.property
    exact locate o b c p.val pos ob oc bc i j k hi hj hk
  let ind := fun p : ↥A => Classical.choose (existsAt p)
  have known (p : ↥A) : Located o b c L p.val (ind p) := Classical.choose_spec (existsAt p)
  have exactDist (p r : ↥A) : 3*sqDist p.val r.val=L*(level (ind p) (ind r) : ℝ) :=
    located_distance pos ob oc bc (known p) (known r)
  have injection : Function.Injective ind := by
    intro p r same
    have eq := exactDist p r
    rw [same] at eq
    apply Subtype.ext
    apply dist_eq_zero.mp
    simpa [level,q,sqDist] using eq
  refine ⟨⟨ind,injection⟩,?_,?_,?_,exactDist⟩
  · apply located_unique pos (known ⟨o,ho⟩)
    norm_num [Located,origin_weight,coords]
  · apply located_unique pos (known ⟨b,hb⟩)
    have cb := (Metric.flip c b).trans bc
    constructor <;> norm_num [weight,Metric.self,ob,oc,bc,cb,coords] <;> ring
  · apply located_unique pos (known ⟨c,hc⟩)
    constructor <;> norm_num [weight,Metric.self,ob,oc,bc,coords] <;> ring

end
end Erdos132.TwelveTriangular
#print axioms Erdos132.TwelveTriangular.locate
#print axioms Erdos132.TwelveTriangular.located_distance
#print axioms Erdos132.TwelveTriangular.located_unique
#print axioms Erdos132.TwelveTriangular.encoding
