module
public import DiameterSeparation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases

public section
namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram Finset

/-- A finite planar set has a projection with distinct values on all sites;
each pair with distinct second coordinates rules out just one slope. -/
theorem exists_injective_projection (A : Finset Plane) :
    ∃ k : ℝ, Set.InjOn (projection k) (A : Set Plane) := by
  classical
  let bad := (A ×ˢ A).image (fun t => (t.2 0-t.1 0)/(t.1 1-t.2 1))
  obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset bad
  refine ⟨k,?_⟩
  intro p hp q hq he
  change p 0+k*p 1 = q 0+k*q 1 at he
  have eqy : p 1=q 1 := by
    by_contra ne
    have hdiv : k=(q 0-p 0)/(p 1-q 1) := (eq_div_iff (sub_ne_zero.mpr ne)).mpr (by linarith)
    exact hk (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,hdiv.symm⟩)
  ext i
  fin_cases i
  · change p 0=q 0
    rw [eqy] at he
    exact add_right_cancel he
  · exact eqy

/-- List an arbitrary finite set in strictly increasing projected order. -/
theorem ordered_sites (A : Finset Plane) {n : ℕ} (hcard : A.card=n) :
    ∃ (k : ℝ) (p : Fin n → Plane), StrictMono (projection k ∘ p) ∧
      (∀ i, p i ∈ A) ∧ (∀ z ∈ A, ∃ i, p i=z) := by
  classical
  obtain ⟨k,hi⟩ := exists_injective_projection A
  let S := A.image (projection k)
  have c : S.card=n := (card_image_of_injOn hi).trans hcard
  let e := S.orderIsoOfFin c
  have pre (i : Fin n) : ∃ z ∈ A, projection k z=(e i).val := mem_image.mp (e i).property
  choose p hm hp using pre
  have mono : StrictMono (projection k ∘ p) := by
    intro i j h
    change projection k (p i) < projection k (p j)
    rw [hp,hp]
    exact e.strictMono h
  refine ⟨k,p,mono,hm,?_⟩
  intro z hz
  let t : S := ⟨projection k z,mem_image_of_mem _ hz⟩
  obtain ⟨i,he⟩ := e.surjective t
  exact ⟨i,hi (hm i) hz ((hp i).trans (congrArg Subtype.val he))⟩

/-- A set of eight sites always splits into two sets of four such that the
first contains no pair at the bounding diameter. The rows need not be in
increasing order after selecting which half avoids the diameter. -/
theorem eight_diameter_split (A : Finset Plane) (hcard : A.card=8) (D : ℝ)
    (bound : ∀ z ∈ A, ∀ w ∈ A, sqDist z w ≤ D) :
    ∃ q p : Fin 4 → Plane, Function.Injective q ∧ Function.Injective p ∧
      (∀ i, q i ∈ A) ∧ (∀ i, p i ∈ A) ∧ (∀ i j, q i ≠ p j) ∧
      (∀ z ∈ A, (∃ i, q i=z) ∨ (∃ j, p j=z)) ∧
      (∀ i j, i ≠ j → sqDist (q i) (q j)<D) := by
  classical
  obtain ⟨k,f,mono,mem,allSites⟩ := ordered_sites A hcard
  let left (i : Fin 4) : Fin 8 := ⟨i.val,by omega⟩
  let right (i : Fin 4) : Fin 8 := ⟨i.val+4,by omega⟩
  let lo := f ∘ left
  let hi := f ∘ right
  have fi : Function.Injective f := fun _ _ h => mono.injective (congrArg (projection k) h)
  have left_inj : Function.Injective left := by
    intro i j h
    exact Fin.ext (congrArg (fun z : Fin 8 => z.val) h)
  have li : Function.Injective lo := fi.comp left_inj
  have ri : Function.Injective hi := by
    intro i j h
    have h' := congrArg Fin.val (fi h)
    change i.val+4=j.val+4 at h'
    exact Fin.ext (by omega)
  have sep (i j : Fin 4) : projection k (lo i) < projection k (hi j) := by
    apply mono
    change i.val<j.val+4
    omega
  have cover (z : Plane) (hz : z∈A) : (∃ i,lo i=z) ∨ (∃ j,hi j=z) := by
    obtain ⟨i,hi'⟩ := allSites z hz
    by_cases h : i.val<4
    · left
      exact ⟨⟨i.val,h⟩,hi'⟩
    · right
      let j : Fin 4 := ⟨i.val-4,by omega⟩
      have eq : right j=i := Fin.ext (by change (i.val-4)+4=i.val; omega)
      exact ⟨j,(congrArg f eq).trans hi'⟩
  have disj (i j : Fin 4) : lo i≠hi j := fun h => (ne_of_lt (sep i j)) (congrArg _ h)
  by_cases good : ∀ i j : Fin 4, i≠j → sqDist (lo i) (lo j)<D
  · exact ⟨lo,hi,li,ri,fun i => mem _,fun i => mem _,disj,cover,good⟩
  · push Not at good
    obtain ⟨i,j,ne,lb⟩ := good
    have eq : sqDist (lo i) (lo j)=D := le_antisymm (bound _ (mem _) _ (mem _)) lb
    refine ⟨hi,lo,ri,li,fun i => mem _,fun i => mem _,fun i j => (disj j i).symm,
      fun z hz => (cover z hz).symm,?_⟩
    intro s t _
    rw [← eq]
    apply separated_pair_shorter k _ _ _ _ (li.ne ne) (sep i s) (sep i t) (sep j s) (sep j t)
    all_goals rw [eq]; exact bound _ (mem _) _ (mem _)

end Erdos132.DiameterSeparation
#print axioms Erdos132.DiameterSeparation.exists_injective_projection
#print axioms Erdos132.DiameterSeparation.ordered_sites
#print axioms Erdos132.DiameterSeparation.eight_diameter_split
