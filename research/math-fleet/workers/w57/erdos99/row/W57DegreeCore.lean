import W57DegreeRows

/-! Localizing the contact-degree condition to an original diameter-spanning
connected subset, allowing arbitrary contact degrees at every other site. -/

open Set Metric EuclideanGeometry
open scoped Classical
open E99.ContactMinimal E99.Skeleton

namespace W57.DegreeRows

/-- Pull a connected subset of the dominated configuration back along its labels.
If the subset carries the full diameter, its lift carries the full original diameter. -/
theorem exists_connected_pullback {A B S : Finset ℝ²} (hAB : W57.Active.Dominates A B)
    (hSB : S ⊆ B) (hne : S.Nonempty) (hD : diam (S : Set ℝ²) = diam (B : Set ℝ²))
    (hcon : (Erdos99.contactGraph S).Connected) :
    ∃ C ⊆ A, diam (C : Set ℝ²) = diam (A : Set ℝ²) ∧
      (Erdos99.contactGraph C).Connected ∧ W57.Active.Dominates C S := by
  classical
  obtain ⟨f,hf,hinj,hDAB,hU,hT⟩ := hAB
  let C := A.filter (fun p => f p ∈ S)
  have sub : C ⊆ A := Finset.filter_subset _ _
  have hCS : C.image f = S := by
    ext z
    constructor
    · rintro hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hw).2
    · intro hz
      have hzB := hSB hz
      rw [← hf] at hzB
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hzB
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hz⟩,rfl⟩
  have lifts (z : ↥S) : ∃ w : ↥C, f w.val = z.val := by
    have hz : z.val ∈ C.image f := hCS.ge z.property
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hz
    exact ⟨⟨w,hw⟩,he⟩
  choose g hg using lifts
  let L : Erdos99.contactGraph S →g Erdos99.contactGraph C :=
    ⟨g, fun {p q} he => hU _ (sub (g p).property) _ (sub (g q).property) (by
      rw [hg p,hg q]
      exact he)⟩
  have hsurj : Function.Surjective L := by
    intro w
    let z : ↥S := ⟨f w.val,(Finset.mem_filter.mp w.property).2⟩
    refine ⟨z,Subtype.ext (hinj (sub (g z).property) (sub w.property) (hg z))⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := exists_dist_eq_diam hne
  let p := g ⟨x,hx⟩
  let q := g ⟨y,hy⟩
  have hp : f p.val = x := hg _
  have hq : f q.val = y := hg _
  have hd := hT _ (sub p.property) _ (sub q.property) (by rw [hp,hq,hxy,hD])
  have hCA : diam (C : Set ℝ²) = diam (A : Set ℝ²) := le_antisymm
    (diam_mono (Finset.coe_subset.mpr sub) A.finite_toSet.isBounded)
    (hd.symm.le.trans (dist_le_diam_of_mem C.finite_toSet.isBounded p.property q.property))
  refine ⟨C,sub,hCA,hcon.map L hsurj,f,hCS,?_,hD.trans (hDAB.trans hCA.symm),?_,?_⟩
  · intro p hp q hq he
    exact hinj (sub hp) (sub hq) he
  · intro p hp q hq he
    exact hU p (sub hp) q (sub hq) he
  · intro p hp q hq he
    exact (hT p (sub hp) q (sub hq) (he.trans hD)).trans hCA.symm

/-- An arbitrary original triangle-free optimizer contains a connected
diameter-spanning subset C. A degree cap on C alone forces at least
(D - 3)/2 of the original diameter chords to have both ends in C. -/
theorem exists_connected_core_with_diameter_count {n : ℕ} {A : Finset ℝ²}
    (hA : TriangleFreeMinimizer n A) (hn : 3 ≤ n) :
    ∃ C ⊆ A, diam (C : Set ℝ²) = diam (A : Set ℝ²) ∧
      (Erdos99.contactGraph C).Connected ∧
      ((∀ p ∈ C, (C.filter (fun q => dist p q = 1)).card ≤ 3) →
        diam (A : Set ℝ²) ≤ 2 * ((Erdos99.diamPairs C).card : ℝ) + 3) := by
  obtain ⟨B,hAB,hB,hr⟩ := W57.LocalRows.exists_dominated_row_count hA hn
  obtain ⟨p,hp,q,hq,hpq⟩ := hB.1.2.1.2
  have hne : (skeleton B).Nonempty := ⟨p,(mem_skeleton_of_dist_eq_one hp hq hpq).1⟩
  obtain ⟨C,hCA,hD,hcon,hCS⟩ := exists_connected_pullback hAB (skeleton_subset B) hne
    (diam_skeleton_w57Active hB) (skeleton_connected_w57Active hB)
  refine ⟨C,hCA,hD,hcon,?_⟩
  intro hdeg
  have hedge := edges_le_of_degree_bound _ 3 (degree_bound_mono hCS (fun _ h => h) hdeg)
  have hchord := diamPairs_card_mono hCS
  have hnat : (skeleton B).card ≤ 2 * (Erdos99.diamPairs C).card + 4 := by omega
  have hreal : ((skeleton B).card : ℝ) ≤ 2 * ((Erdos99.diamPairs C).card : ℝ) + 4 := by
    exact_mod_cast hnat
  obtain ⟨_,_,_,hDAB,_,_⟩ := hAB
  linarith [diameter_add_one_le_skeleton hB]

#print axioms exists_connected_pullback
#print axioms exists_connected_core_with_diameter_count

end W57.DegreeRows
