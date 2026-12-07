import CircleMomentRows

namespace Erdos132.CircleRowMoments
open Finset Erdos132.PlanarGram
open scoped Classical

noncomputable def ordered (A : Finset Plane) (d : ℝ) : ℕ :=
  (A.offDiag.filter (fun p=>dist p.1 p.2=d)).card

noncomputable def lengths (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun p=>dist p.1 p.2)

theorem count_rows (A : Finset Plane) {d : ℝ} (positive : 0<d) :
    ordered A d=∑a∈A,row A a d := by
  classical
  have product : A.offDiag.filter (fun p=>dist p.1 p.2=d)=
      (A×ˢA).filter (fun p=>dist p.1 p.2=d) := by
    ext p
    constructor
    · intro h
      obtain ⟨off,eq⟩ := mem_filter.mp h
      have h' := mem_offDiag.mp off
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h'.1,h'.2.1⟩,eq⟩
    · intro h
      obtain ⟨pair,eq⟩ := mem_filter.mp h
      obtain ⟨one,two⟩ := mem_product.mp pair
      have ne : p.1≠p.2 := dist_pos.mp (eq.symm ▸ positive)
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨one,two,ne⟩,eq⟩
  unfold ordered
  rw [product]
  calc
    _=∑p∈A×ˢA,if dist p.1 p.2=d then (1:ℕ) else 0 := (sum_boole _ _).symm
    _=∑a∈A,∑x∈A,if dist a x=d then (1:ℕ) else 0 := by rw [Finset.sum_product]
    _=_ := by
      apply sum_congr rfl
      intro a _
      simp only [dist_comm a,row,sum_boole]

theorem insert_row (C : Finset Plane) {v : Plane} (absent : v∉C) (a : Plane) (d : ℝ) :
    row (insert v C) a d=row C a d+(if dist v a=d then 1 else 0) := by
  classical
  by_cases hit : dist v a=d <;> simp [row,filter_insert,hit,absent,Nat.add_comm]

theorem insert_ordered (C : Finset Plane) {v : Plane} (absent : v∉C) {d : ℝ} (positive : 0<d) :
    ordered (insert v C) d=(∑a∈C,row C a d)+2*row C v d := by
  classical
  rw [count_rows _ positive,sum_insert absent]
  simp_rw [insert_row C absent]
  rw [sum_add_distrib]
  have pinned : (∑a∈C,if dist v a=d then (1:ℕ) else 0)=row C v d := by
    simp only [dist_comm v,row,sum_boole]
  rw [pinned,dist_self,if_neg (ne_of_lt positive)]
  omega

private theorem full_rows {α : Type*} (C : Finset α) (f : α→ℕ) (h : ℕ)
    (rows : ∀a∈C,f a≤2) (hv : h≤2)
    (mass : 2*(C.card+2)≤(∑a∈C,f a)+2*h) :
    h=2 ∧ ∀a∈C,f a=2 := by
  have upper : (∑a∈C,f a)≤2*C.card := calc
    _≤∑_a∈C,2 := sum_le_sum rows
    _=_ := by simp [Nat.mul_comm]
  refine ⟨by omega,?_⟩
  intro a ha
  by_contra diff
  have small : f a<2 := lt_of_le_of_ne (rows a ha) diff
  have strict := sum_lt_sum rows ⟨a,ha,small⟩
  have smaller : (∑a∈C,f a)<2*C.card := by simpa [Nat.mul_comm] using strict
  omega

/-- Restricting the frequent edges after removing v need only bound the
degrees in their own graphs. The exception is allowed arbitrary degree.
The hypothesis uses the canonical ordered edge count, so nothing is
assumed about unobserved radii. -/
theorem frequent_degree_obstruction (C : Finset Plane) (many : 5≤C.card) (v : Plane) (absent : v∉C)
    (e : ℝ) (ep : 0<e)
    (popular : ∀d∈lengths (insert v C),d≠e→2*(C.card+2)≤ordered (insert v C) d)
    (bounded : ∀d∈lengths (insert v C),d≠e→row C v d≤2 ∧ ∀a∈C,row C a d≤2) : False := by
  classical
  apply no_single_row_exception C many v absent ep
  intro a ha d nz ne
  by_cases realized : d∈lengths (insert v C)
  · obtain ⟨p,hp,eq⟩ := mem_image.mp realized
    have pos : 0<d := eq ▸ dist_pos.mpr (mem_offDiag.mp hp).2.2
    have mass := popular d realized ne
    rw [insert_ordered C absent pos] at mass
    obtain ⟨dv,inside⟩ := bounded d realized ne
    obtain ⟨t,all⟩ := full_rows C (fun x=>row C x d) _ inside dv mass
    exact t.trans (all a ha).symm
  · have empty (w : Plane) (hw : w∈insert v C) : row C w d=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨xc,eq⟩ := mem_filter.mp hx
      have different : x≠w := fun same=>nz (eq.symm.trans (dist_eq_zero.mpr same))
      exact realized (mem_image.mpr
        ⟨(x,w),mem_offDiag.mpr ⟨mem_insert_of_mem xc,hw,different⟩,eq⟩)
    rw [empty v (mem_insert_self _ _),empty a (mem_insert_of_mem ha)]

end Erdos132.CircleRowMoments
#print axioms Erdos132.CircleRowMoments.count_rows
#print axioms Erdos132.CircleRowMoments.frequent_degree_obstruction
