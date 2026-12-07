import CircleMomentCounts

namespace Erdos132.CircleRowMoments
open Finset Erdos132.PlanarGram
open scoped Classical

/-- A positive realized radius satisfies this test precisely when its
unordered multiplicity is at most the number of sites. -/
noncomputable def rare (A : Finset Plane) : Finset ℝ :=
  (lengths A).filter (fun d=>ordered A d<2*(A.card+1))

private theorem positive_length {A : Finset Plane} {d : ℝ} (h : d∈lengths A) : 0<d := by
  obtain ⟨xy,member,eq⟩ := mem_image.mp h
  exact eq ▸ dist_pos.mpr (mem_offDiag.mp member).2.2

/-- A hypothetical exception to the two-rare conjecture cannot have a
vertex with these two-neighbour bounds at every frequent distance. -/
theorem two_of_degree_bounds (C : Finset Plane) (many : 5≤C.card) (v : Plane) (absent : v∉C)
    (bounds : ∀d∈lengths (insert v C),2*(C.card+2)≤ordered (insert v C) d→
      row C v d≤2 ∧ ∀a∈C,row C a d≤2) :
    2≤(rare (insert v C)).card := by
  classical
  by_contra! small
  have cap : (rare (insert v C)).card≤1 := by omega
  obtain ⟨e,ep,only⟩ : ∃e:ℝ,0<e ∧ ∀d∈rare (insert v C),d=e := by
    by_cases h : (rare (insert v C)).Nonempty
    · obtain ⟨e,he⟩ := h
      refine ⟨e,positive_length (mem_filter.mp he).1,?_⟩
      intro d hd
      exact card_le_one.mp cap hd he
    · exact ⟨1,by norm_num,fun d hd=>(h ⟨d,hd⟩).elim⟩
  have popular (d : ℝ) (hd : d∈lengths (insert v C)) (ne : d≠e) :
      2*(C.card+2)≤ordered (insert v C) d := by
    by_contra! low
    apply ne (only d (mem_filter.mpr ⟨hd,?_⟩))
    simpa only [card_insert_of_notMem absent,Nat.add_assoc] using low
  exact frequent_degree_obstruction C many v absent e ep popular
    (fun d hd ne=>bounds d hd (popular d hd ne))

theorem two_on_circle (C : Finset Plane) {o w : Plane} (different : w≠o) (r : ℝ)
    (shell : ∀x∈C,dist x o=r) (d : ℝ) : row C w d≤2 := by
  classical
  by_contra! many
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp many
  have facts (x : Plane) (hx : x∈C.filter (fun x=>dist x w=d)) :
      dist x o=r ∧ dist x w=d := ⟨shell x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  obtain ⟨ao,aw⟩ := facts a ha
  obtain ⟨bo,bw⟩ := facts b hb
  obtain ⟨co,cw⟩ := facts c hc
  exact (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (V:=Plane) finrank_euclideanSpace_fin (Ne.symm different) ab ao bo co aw bw cw).elim
      (Ne.symm ac) (Ne.symm bc)

theorem circle_and_noncentral_point (C : Finset Plane) (many : 5≤C.card) (o : Plane)
    (r : ℝ) (rp : 0<r) (shell : ∀x∈C,dist x o=r)
    (v : Plane) (absent : v∉C) (different : v≠o) : 2≤(rare (insert v C)).card := by
  apply two_of_degree_bounds C many v absent
  intro d _ _
  refine ⟨two_on_circle C different r shell d,?_⟩
  intro a ha
  exact two_on_circle C (dist_pos.mp (by rw [shell a ha]; exact rp)) r shell d

theorem circle_and_centre (C : Finset Plane) (many : 6≤C.card) (o : Plane)
    (r : ℝ) (rp : 0<r) (shell : ∀x∈C,dist x o=r) : 2≤(rare (insert o C)).card := by
  classical
  have away {x : Plane} (hx : x∈C) : x≠o := dist_pos.mp (by rw [shell x hx]; exact rp)
  have absent : o∉C := fun h=>away h rfl
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<C.card)
  let U := C.erase a
  let D := U.image (fun x=>dist x a)
  have fibres (d : ℝ) (_ : d∈D) : (U.filter (fun x=>dist x a=d)).card≤2 := by
    apply le_trans (card_le_card (filter_subset_filter _ (erase_subset a C)))
    exact two_on_circle C (away ha) r shell d
  have lower : U.card≤2*D.card :=
    card_le_mul_card_image_of_maps_to (fun x hx=>mem_image_of_mem _ hx) 2 fibres
  have size : U.card=C.card-1 := card_erase_of_mem ha
  have good : D.erase r⊆rare (insert o C) := by
    intro d hd
    obtain ⟨dr,inD⟩ := mem_erase.mp hd
    obtain ⟨x,hx,eq⟩ := mem_image.mp inD
    obtain ⟨xa,xc⟩ := mem_erase.mp hx
    have realized : d∈lengths (insert o C) :=
      mem_image.mpr ⟨(x,a),mem_offDiag.mpr ⟨mem_insert_of_mem xc,mem_insert_of_mem ha,xa⟩,eq⟩
    have none : row C o d=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨yc,ed⟩ := mem_filter.mp hy
      exact dr (ed.symm.trans (shell y yc))
    have rows : (∑y∈C,row C y d)≤2*C.card := calc
      _≤∑_y∈C,2 := sum_le_sum (fun y hy=>two_on_circle C (away hy) r shell d)
      _=_ := by simp [Nat.mul_comm]
    apply mem_filter.mpr ⟨realized,?_⟩
    rw [insert_ordered C absent (positive_length realized),none,card_insert_of_notMem absent]
    omega
  have atLeast : D.card-1≤(D.erase r).card := by
    by_cases hr : r∈D
    · rw [card_erase_of_mem hr]
    · rw [erase_eq_of_notMem hr]
      omega
  have result := card_le_card good
  omega

theorem circle_and_one (C : Finset Plane) (many : 6≤C.card) (o : Plane)
    (r : ℝ) (rp : 0<r) (shell : ∀x∈C,dist x o=r)
    (v : Plane) (absent : v∉C) : 2≤(rare (insert v C)).card := by
  by_cases equal : v=o
  · subst v
    exact circle_and_centre C many o r rp shell
  · exact circle_and_noncentral_point C (by omega) o r rp shell v absent equal

end Erdos132.CircleRowMoments
#print axioms Erdos132.CircleRowMoments.two_of_degree_bounds
#print axioms Erdos132.CircleRowMoments.circle_and_centre
#print axioms Erdos132.CircleRowMoments.circle_and_one
