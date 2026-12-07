import CircleFourPhysical

namespace Erdos132.CircleFourMeasurements
open Finset
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def coord (o p : Plane) : ℂ := Complex.orthonormalBasisOneI.repr.symm (p-o)

private theorem coord_norm (o p : Plane) : ‖coord o p‖=dist p o := by
  simp only [coord,LinearIsometryEquiv.norm_map,dist_eq_norm]

private theorem coord_dist (o p q : Plane) : dist (coord o p) (coord o q)=dist p q := calc
  _=dist (p-o) (q-o) := Complex.orthonormalBasisOneI.repr.symm.dist_map _ _
  _=_ := by simp only [dist_eq_norm];congr 1;abel

private theorem coord_inj (o : Plane) : Function.Injective (coord o) := by
  intro p q same
  apply dist_eq_zero.mp
  rw [←coord_dist o p q,same,dist_self]

noncomputable def ranges (P B : Finset Plane) : Finset ℝ :=
  (P ×ˢ B).image (fun e => dist e.2 e.1)

noncomputable def distinctDistances (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun e => dist e.1 e.2)

noncomputable def occupied (A : Finset Plane) (o : Plane) (r : ℝ) : Finset ℝ :=
  (A.filter (fun p => p≠o ∧ dist p o≠r)).image (fun p => dist p o)

private theorem transported (P B : Finset Plane) (o : Plane) :
    palette (P.image (coord o)) (B.image (coord o))=ranges P B := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    obtain ⟨p,hp,ep⟩ := mem_image.mp (mem_product.mp he).1
    obtain ⟨b,hb,eb⟩ := mem_image.mp (mem_product.mp he).2
    exact mem_image.mpr ⟨(p,b),mem_product.mpr ⟨hp,hb⟩,by
      change dist b p=dist e.2 e.1
      rw [←ep,←eb,coord_dist]⟩
  · intro hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨(coord o e.1,coord o e.2),
      mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp he).1,mem_image_of_mem _ (mem_product.mp he).2⟩,
      coord_dist _ _ _⟩

/-- Mixed bound for an actual finite Euclidean-plane circle versus arbitrary
observers at distinct nonzero radii. It retains the bipartite label count. -/
theorem plane_spectrum (B Q : Finset Plane) (o : Plane) (r : ℝ) (rp : 0<r) (many : 2≤B.card)
    (circle : ∀b∈B,dist b o=r) (noncentral : ∀q∈Q,q≠o)
    (radii : ∀q∈Q,∀q'∈Q,dist q o=dist q' o → q=q') :
    B.card^4*Q.card≤5184*(ranges B B).card^2*(ranges Q B).card^2 := by
  classical
  have count (T : Finset Plane) : (T.image (coord o)).card=T.card :=
    card_image_of_injective _ (coord_inj o)
  have result := mixed_spectrum (B.image (coord o)) (Q.image (coord o)) r rp
    ((count B).symm ▸ many) (by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      exact (coord_norm _ _).trans (circle _ hb)) (by
      intro x hx zero
      obtain ⟨q,hq,eq⟩ := mem_image.mp hx
      have vanishes : dist q o=0 := by rw [←coord_norm o q,eq,zero,norm_zero]
      exact noncentral q hq (dist_eq_zero.mp vanishes)) (by
      intro x hx y hy norms
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      have eq := radii q hq p hp ((coord_norm o q).symm.trans (norms.trans (coord_norm o p)))
      rw [eq])
  simpa only [count,transported] using result

private theorem inside (A P B : Finset Plane) (inP : P⊆A) (inB : B⊆A) :
    ranges P B⊆insert 0 (distinctDistances A) := by
  classical
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  obtain ⟨hp,hb⟩ := mem_product.mp he
  by_cases eq : e.2=e.1
  · apply mem_insert.mpr
    exact Or.inl (dist_eq_zero.mpr eq)
  · apply mem_insert_of_mem
    exact mem_image.mpr ⟨(e.2,e.1),mem_offDiag.mpr ⟨inB hb,inP hp,eq⟩,rfl⟩

private theorem representatives (A : Finset Plane) (o : Plane) (r : ℝ) :
    ∃Q⊆A,Q.card=(occupied A o r).card ∧ (∀q∈Q,q≠o) ∧
      (∀q∈Q,∀q'∈Q,dist q o=dist q' o → q=q') := by
  classical
  let X := A.filter (fun p => p≠o ∧ dist p o≠r)
  let J := occupied A o r
  let pick (i : {d // d∈J}) := (mem_image.mp i.property).choose
  have data (i : {d // d∈J}) : pick i∈X ∧ dist (pick i) o=i.val :=
    (mem_image.mp i.property).choose_spec
  have recovered (i j : {d // d∈J}) (eq : dist (pick i) o=dist (pick j) o) : i=j :=
    Subtype.ext ((data i).2.symm.trans (eq.trans (data j).2))
  have inject : Function.Injective pick := by
    intro i j eq
    exact recovered i j (congrArg (fun x => dist x o) eq)
  let Q := J.attach.image pick
  have member {q : Plane} (hq : q∈Q) : q∈X := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact (data i).1
  refine ⟨Q,fun q hq => (mem_filter.mp (member hq)).1,?_,
    fun q hq => (mem_filter.mp (member hq)).2.1,?_⟩
  · change (J.attach.image pick).card=J.card
    rw [card_image_of_injective _ inject,card_attach]
  · intro x hx y hy eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact congrArg pick (recovered _ _ eq)

/-- A finite inequality in just the total distance count, the internal
distance count, and the number of distinct positive outsider radii. -/
theorem ambient (A B : Finset Plane) (sub : B⊆A) (o : Plane) (r : ℝ) (positive : 0<r)
    (circle : ∀b∈B,dist b o=r) (many : 2≤B.card) :
    B.card^4*(occupied A o r).card≤5184*((distinctDistances B).card+1)^2*
      ((distinctDistances A).card+1)^2 := by
  classical
  obtain ⟨Q,kept,size,away,distinct⟩ := representatives A o r
  have estimate := plane_spectrum B Q o r positive many circle away distinct
  rw [size] at estimate
  have a := (card_le_card (inside B B B (fun _ h => h) (fun _ h => h))).trans
    (card_insert_le 0 (distinctDistances B))
  have b := (card_le_card (inside A Q B kept sub)).trans (card_insert_le 0 (distinctDistances A))
  exact estimate.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 2))
    (Nat.pow_le_pow_left b 2))

end Erdos132.CircleFourMeasurements
#print axioms Erdos132.CircleFourMeasurements.plane_spectrum
#print axioms Erdos132.CircleFourMeasurements.ambient
