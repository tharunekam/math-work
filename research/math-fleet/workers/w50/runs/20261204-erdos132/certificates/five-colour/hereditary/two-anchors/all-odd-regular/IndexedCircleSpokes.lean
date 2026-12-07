import OldSpokeLower

namespace Erdos132.IndexedCircleSpokes
open Finset RegularCoreRecognition OldSpokeLower CircleRootEnclosure
open CircleIncidence (Plane)
open RegularRingCoordinates (chart rootValue)
open TwoRingGeometry (spectrum)
open scoped Classical Pointwise

noncomputable def vertex {t : ℕ} (o : Plane) (a z : ℂ) (j : Fin t) : Plane :=
  chart (chart.symm o+a*z^j.val)

theorem vertex_injective {t : ℕ} (o : Plane) {a z : ℂ} (ha : a≠0) (root : IsPrimitiveRoot z t) :
    Function.Injective (vertex (t:=t) o a z) := by
  intro i j eq
  have powers : z^i.val=z^j.val := mul_left_cancel₀ ha (add_left_cancel (chart.injective eq))
  exact Fin.ext (root.pow_inj i.isLt j.isLt powers)

/-- The same physical regular polygon is parametrized bijectively by the
ordinary residues j=0,...,t−1 of any chosen primitive complex root. -/
theorem image_vertices {t : ℕ} (ht : 0<t) (o : Plane) {a z : ℂ} (ha : a≠0)
    (root : IsPrimitiveRoot z t) :
    (univ : Finset (Fin t)).image (vertex o a z)=polygonOf t ht (chart.symm o) a ha := by
  classical
  letI : NeZero t := ⟨ht.ne'⟩
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨q,_,atX⟩ := mem_map.mp hx
    have power : (rootValue q)^t=1 := (mem_rootsOfUnity' t (q:ℂˣ)).mp q.property
    obtain ⟨j,lower,code⟩ := root.eq_pow_of_pow_eq_one power
    refine mem_image.mpr ⟨⟨j,lower⟩,mem_univ _,?_⟩
    change chart (chart.symm o+a*z^j)=x
    rw [code]
    exact atX
  · rw [card_image_of_injective _ (vertex_injective o ha root),card_univ,Fintype.card_fin,polygonOf_card]

/-- Pulling any subset of a polygon back to its residue indices preserves
its cardinality and includes exactly the selected physical vertices. -/
theorem reindex {t : ℕ} (ht : 0<t) (o : Plane) {a z : ℂ} (ha : a≠0)
    (root : IsPrimitiveRoot z t) (B : Finset Plane) (inside : B⊆polygonOf t ht (chart.symm o) a ha) :
    let I := (univ : Finset (Fin t)).filter (fun j => vertex o a z j∈B)
    I.image (vertex o a z)=B ∧ I.card=B.card := by
  classical
  let I := (univ : Finset (Fin t)).filter (fun j => vertex o a z j∈B)
  have eq : I.image (vertex o a z)=B := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    · intro x hx
      have full := inside hx
      rw [←image_vertices ht o ha root] at full
      obtain ⟨j,hj,atX⟩ := mem_image.mp full
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,atX.symm ▸ hx⟩,atX⟩
  refine ⟨eq,?_⟩
  simpa only [card_image_of_injective _ (vertex_injective o ha root)] using congrArg Finset.card eq

/-- Physical-to-complex similarity for an arbitrary observer and a
grid vertex, retaining the nonzero scale exactly. -/
theorem observer_distance {t : ℕ} (o x : Plane) {a : ℂ} (ha : a≠0) (z : ℂ) (j : Fin t) :
    dist x (vertex o a z j)=‖a‖*dist (relative o x/a) (z^j.val) := by
  have ret : x=chart (chart.symm x) := (chart.apply_symm_apply x).symm
  calc
    dist x (vertex o a z j)=dist (chart (chart.symm x)) (chart (chart.symm o+a*z^j.val)) := congrArg (fun w => dist w (vertex o a z j)) ret
    _ = ‖(chart.symm x)-(chart.symm o+a*z^j.val)‖ := by rw [chart.dist_map,dist_eq_norm]
    _ = _ := by
      have factor : chart.symm x-(chart.symm o+a*z^j.val)=a*(relative o x/a-z^j.val) := by
        dsimp [relative]
        field_simp [ha] <;> ring
      rw [factor,norm_mul,dist_eq_norm]

theorem two_vertex_dist {t : ℕ} (o : Plane) (a z : ℂ) (i j : Fin t) :
    dist (vertex o a z i) (vertex o a z j)=‖a‖*dist (z^i.val) (z^j.val) := by
  change dist (chart (chart.symm o+a*z^i.val)) (chart (chart.symm o+a*z^j.val))=_
  rw [chart.dist_map,dist_eq_norm,dist_eq_norm]
  have factor : chart.symm o+a*z^i.val-(chart.symm o+a*z^j.val)=a*(z^i.val-z^j.val) := by ring
  rw [factor,norm_mul]

/-- Direct small-order checker input. Each distinct ambient Euclidean
label is divided by the actual radius, preserving the palette count. -/
theorem physical_inputs {A B : Finset Plane} {o x : Plane} {t : ℕ} (ht : 0<t)
    {r : ℝ} (hr : 0<r) {a z : ℂ} (ha : a≠0) (radius : ‖a‖=r)
    (root : IsPrimitiveRoot z t) (sub : B⊆A)
    (place : B⊆polygonOf t ht (chart.symm o) a ha) (hx : x∈A) (outside : x∉B) :
    let I := (univ : Finset (Fin t)).filter (fun j => vertex o a z j∈B)
    let L := (spectrum A).image (fun d => d/r)
    I.card=B.card ∧ L.card=(spectrum A).card ∧
      (∀i∈I,∀j∈I,i≠j → dist (z^i.val) (z^j.val)∈L) ∧
      (∀i∈I,dist (relative o x/a) (z^i.val)∈L) := by
  classical
  refine ⟨(reindex ht o ha root B place).2,card_image_of_injective _ ?_,?_,?_⟩
  · intro u v eq
    have h := congrArg (fun y : ℝ => y*r) eq
    simpa only [div_mul_cancel₀ _ hr.ne'] using h
  · intro i hi j hj ne
    have vi := (mem_filter.mp hi).2
    have vj := (mem_filter.mp hj).2
    have distinct := (vertex_injective o ha root).ne ne
    let p := (vertex o a z i,vertex o a z j)
    have old : dist p.1 p.2∈spectrum A := mem_image.mpr ⟨p,mem_offDiag.mpr ⟨sub vi,sub vj,distinct⟩,rfl⟩
    apply mem_image.mpr
    refine ⟨_,old,(div_eq_iff hr.ne').mpr ?_⟩
    change dist (vertex o a z i) (vertex o a z j)=_
    rw [two_vertex_dist,radius,mul_comm]
  · intro i hi
    have vi := (mem_filter.mp hi).2
    have distinct : x≠vertex o a z i := fun e => outside (e.symm ▸ vi)
    have old : dist x (vertex o a z i)∈spectrum A :=
      mem_image.mpr ⟨(x,vertex o a z i),mem_offDiag.mpr ⟨hx,sub vi,distinct⟩,rfl⟩
    apply mem_image.mpr
    refine ⟨_,old,(div_eq_iff hr.ne').mpr ?_⟩
    rw [observer_distance o x ha,radius,mul_comm]

/-- Distinct residue positions for the sufficiently many old spokes on
the entire polygon. The use of Fin t prevents counting a periodic angle twice. -/
theorem many_indices {A B : Finset Plane} {o x : Plane} {r : ℝ} {t : ℕ} (ht : 0<t)
    {a z : ℂ} (ha : a≠0) (root : IsPrimitiveRoot z t) (sub : B⊆A)
    (cover : B⊆polygonOf t ht (chart.symm o) a ha) (size : 5≤A.card)
    (dense : 2*A.card<3*B.card) (period : B.card≤t) (top : t≤A.card)
    (order : t=(units B o/units B o).card) (hr : 0<r)
    (circle : ∀y∈B,dist o y=r) (hx : x∈A) (outside : x∉B) (nc : x≠o)
    (rare : (OMA.S_erdos_132.rareDistances A).card≤1) :
    t/2≤((univ : Finset (Fin t)).filter
      (fun j => dist x (vertex o a z j)∈spectrum B)).card := by
  let P := polygonOf t ht (chart.symm o) a ha
  have inc : hits P B x⊆P := filter_subset _ _
  obtain ⟨_,card⟩ := reindex ht o ha root (hits P B x) inc
  have physical := at_least_half_order sub cover size dense period top order hr circle hx outside nc rare
  have each (j : Fin t) : vertex o a z j∈P := by
    dsimp [P]
    rw [←image_vertices ht o ha root]
    exact mem_image_of_mem _ (mem_univ _)
  simpa only [hits,mem_filter,each,true_and] using physical.trans card.ge

end Erdos132.IndexedCircleSpokes
#print axioms Erdos132.IndexedCircleSpokes.image_vertices
#print axioms Erdos132.IndexedCircleSpokes.reindex
#print axioms Erdos132.IndexedCircleSpokes.observer_distance
#print axioms Erdos132.IndexedCircleSpokes.physical_inputs
#print axioms Erdos132.IndexedCircleSpokes.many_indices
