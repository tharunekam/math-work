import CirclePhysicalChords
import RegularRingCoordinates

namespace Erdos132.CircleDifferences
open Finset Metric
open Erdos132.CircleIncidence (Plane)
open Erdos132.RegularRingCoordinates (chart)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

/-- The physical planar point with this angle after translation and nonzero
complex scaling, using the existing W50 isometric chart. -/
noncomputable def place (o a : ℂ) (nonzero : a ≠ 0) : Angle ↪ Plane where
  toFun x := chart (o+a*point x)
  inj' := by
    intro x y h
    have eq : point x = point y := mul_left_cancel₀ nonzero (add_left_cancel (chart.injective h))
    exact Additive.toMul.injective (Circle.coe_injective eq)

theorem place_distance (o a : ℂ) (nonzero : a ≠ 0) (x y : Angle) :
    dist (place o a nonzero x) (place o a nonzero y) = ‖a‖*dist (point x) (point y) := by
  change dist (chart (o+a*point x)) (chart (o+a*point y)) = _
  rw [chart.dist_map,dist_eq_norm,dist_eq_norm]
  have factor : o+a*point x-(o+a*point y) = a*(point x-point y) := by ring
  rw [factor,norm_mul]

/-- Every point on the prescribed physical circle has a parameter, including
when the chosen complex scale has a nonzero phase. -/
theorem place_surjective_on_circle (o a : ℂ) (nonzero : a ≠ 0) {y : Plane}
    (onCircle : dist y (chart o) = ‖a‖) : ∃u : Angle, place o a nonzero u = y := by
  let v := (chart.symm y-o)/a
  have source : ‖chart.symm y-o‖ = ‖a‖ := calc
    _ = dist (chart.symm y) o := (dist_eq_norm _ _).symm
    _ = dist y (chart o) := by rw [← chart.dist_map (chart.symm y) o]; simp
    _ = _ := onCircle
  have unit : ‖v‖ = 1 := by
    change ‖(chart.symm y-o)/a‖=1
    rw [norm_div,source,div_self (norm_ne_zero_iff.mpr nonzero)]
  let z : Circle := ⟨v,mem_sphere_zero_iff_norm.mpr unit⟩
  refine ⟨Additive.ofMul z,?_⟩
  change chart (o+a*((chart.symm y-o)/a)) = y
  have recover : o+a*((chart.symm y-o)/a) = chart.symm y := by field_simp [nonzero] <;> ring
  rw [recover]
  simp

theorem realize_subset (A : Finset Plane) (o a : ℂ) (nonzero : a ≠ 0)
    (onCircle : ∀y ∈ A, dist y (chart o) = ‖a‖) :
    ∃B : Finset Angle, B.map (place o a nonzero) = A := by
  classical
  let choose (y : ↥A) := Classical.choose (place_surjective_on_circle o a nonzero (onCircle y.val y.property))
  have recover (y : ↥A) : place o a nonzero (choose y) = y.val :=
    Classical.choose_spec (place_surjective_on_circle o a nonzero (onCircle y.val y.property))
  refine ⟨A.attach.image choose,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    rw [recover]
    exact z.property
  · intro hy
    let z : ↥A := ⟨y,hy⟩
    exact mem_map.mpr ⟨choose z,mem_image.mpr ⟨z,mem_attach _ _,rfl⟩,recover z⟩

theorem canonical_multiplicity_le_row (B : Finset Angle) (o a : ℂ) (nonzero : a ≠ 0)
    (g : Angle) :
    pairMultiplicity (B.map (place o a nonzero)) (‖a‖*chord g) ≤ (row B g).card := by
  classical
  let f := place o a nonzero
  let physical := (B.map f).offDiag.filter (fun p => dist p.1 p.2=‖a‖*chord g)
  let angularEdges := B.offDiag.filter (fun p => dist (point p.1) (point p.2)=chord g)
  have counts : angularEdges.card = physical.card := by
    apply card_bij (fun p _ => (f p.1,f p.2))
    · intro p hp
      obtain ⟨off,eq⟩ := mem_filter.mp hp
      obtain ⟨one,two,diff⟩ := mem_offDiag.mp off
      apply mem_filter.mpr
      exact ⟨mem_offDiag.mpr ⟨mem_map.mpr ⟨_,one,rfl⟩,mem_map.mpr ⟨_,two,rfl⟩,f.injective.ne diff⟩,
        (place_distance o a nonzero p.1 p.2).trans (congrArg (fun x : ℝ => ‖a‖*x) eq)⟩
    · intro p _ q _ eq
      exact Prod.ext (f.injective (congrArg Prod.fst eq)) (f.injective (congrArg Prod.snd eq))
    · rintro ⟨x,y⟩ edge
      obtain ⟨off,eq⟩ := mem_filter.mp edge
      obtain ⟨hx,hy,diff⟩ := mem_offDiag.mp off
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      have same : ‖a‖*dist (point u) (point v)=‖a‖*chord g :=
        (place_distance o a nonzero u v).symm.trans eq
      have uv : u≠v := fun e => diff (congrArg f e)
      refine ⟨(u,v),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hu,hv,uv⟩,?_⟩,rfl⟩
      exact mul_left_cancel₀ (norm_ne_zero_iff.mpr nonzero) same
  change physical.card/2 ≤ (row B g).card
  rw [← counts]
  exact physical_multiplicity_le_row B g

end Erdos132.CircleDifferences
#print axioms Erdos132.CircleDifferences.place_distance
#print axioms Erdos132.CircleDifferences.place_surjective_on_circle
#print axioms Erdos132.CircleDifferences.realize_subset
#print axioms Erdos132.CircleDifferences.canonical_multiplicity_le_row
