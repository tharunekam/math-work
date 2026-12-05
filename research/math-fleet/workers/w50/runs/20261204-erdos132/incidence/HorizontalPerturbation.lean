import UniquePlanarDistances
import HorizontalRuler
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

namespace Erdos132.HorizontalPerturbation

open Finset Polynomial
open Erdos132.UniquePlanarDistances (Plane upper mem_upper upper_card edgeLength sites)
open Erdos132.HorizontalRuler (mark)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical Polynomial

noncomputable def speed {n : ℕ} (i : Fin n) : ℝ := mark n i.val
noncomputable def gap {n : ℕ} (e : Fin n×Fin n) : ℝ := speed e.2-speed e.1
noncomputable def position {n : ℕ} (f : Fin n→Plane) (t : ℝ) (i : Fin n) : Plane :=
  f i + !₂[t*speed i,0]

theorem speed_nonnegative {n : ℕ} (i : Fin n) : 0≤ speed i := Nat.cast_nonneg _
theorem gap_pos {n : ℕ} {e : Fin n×Fin n} (he : e∈upper n) : 0<gap e := by
  apply sub_pos.mpr
  change (mark n e.1.val : ℝ) < (mark n e.2.val : ℝ)
  exact_mod_cast (Erdos132.HorizontalRuler.strictMono n (show e.1.val<e.2.val from mem_upper.mp he))

noncomputable def horizontal {n : ℕ} (f : Fin n→Plane) (e : Fin n×Fin n) : ℝ := f e.2 0-f e.1 0
noncomputable def vertical {n : ℕ} (f : Fin n→Plane) (e : Fin n×Fin n) : ℝ := f e.2 1-f e.1 1

/-- The leading coefficient is the squared, positive ruler gap for increasing indices. -/
noncomputable def law {n : ℕ} (f : Fin n→Plane) (e : Fin n×Fin n) : ℝ[X] :=
  monomial 2 ((gap e)^2) + monomial 1 (2*horizontal f e*gap e) +
    monomial 0 ((horizontal f e)^2+(vertical f e)^2)

theorem measured {n : ℕ} (f : Fin n→Plane) (t : ℝ) (e : Fin n×Fin n) :
    (edgeLength (position f t) e)^2 = (law f e).eval t := by
  unfold edgeLength
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  change ((f e.1 0+t*speed e.1)-(f e.2 0+t*speed e.2))^2 +
    ((f e.1 1+0)-(f e.2 1+0))^2 = _
  simp [law,horizontal,vertical,gap] <;> ring

theorem leading {n : ℕ} (f : Fin n→Plane) (e : Fin n×Fin n) : (law f e).coeff 2=(gap e)^2 := by
  simp only [law,coeff_add,coeff_monomial] <;> norm_num

theorem law_unique {n : ℕ} (f : Fin n→Plane) :
    Set.InjOn (law f) (↑(upper n) : Set (Fin n×Fin n)) := by
  rintro ⟨i,j⟩ ij ⟨k,l⟩ kl eq
  have ci := congrArg (fun p : ℝ[X] => p.coeff 2) eq
  change (law f (i,j)).coeff 2=(law f (k,l)).coeff 2 at ci
  rw [leading,leading] at ci
  have g := congrArg Real.sqrt ci
  rw [Real.sqrt_sq (gap_pos ij).le,Real.sqrt_sq (gap_pos kl).le] at g
  have a := (Erdos132.HorizontalRuler.strictMono n (show i.val<j.val from mem_upper.mp ij)).le
  have b := (Erdos132.HorizontalRuler.strictMono n (show k.val<l.val from mem_upper.mp kl)).le
  have converted : ((mark n j.val-mark n i.val : ℕ):ℝ)=((mark n l.val-mark n k.val : ℕ):ℝ) := by
    rw [Nat.cast_sub a,Nat.cast_sub b]
    exact g
  have same := Erdos132.HorizontalRuler.gap_injective n (mem_upper.mp ij) (mem_upper.mp kl)
    (show mark n j.val-mark n i.val=mark n l.val-mark n k.val by exact_mod_cast converted)
  exact Prod.ext same.1 same.2

noncomputable def identifier {n : ℕ} {e : Fin n×Fin n} (he : e∈upper n) : Fin (upper n).card :=
  (upper n).equivFin ⟨e,he⟩
noncomputable def which (n : ℕ) (i : Fin (upper n).card) : Fin n×Fin n :=
  ((upper n).equivFin.symm i).val

theorem which_mem {n : ℕ} (i : Fin (upper n).card) : which n i∈upper n :=
  ((upper n).equivFin.symm i).property
theorem which_identifier {n : ℕ} {e : Fin n×Fin n} (he : e∈upper n) : which n (identifier he)=e := by
  simp [which,identifier]
theorem which_injective (n : ℕ) : Function.Injective (which n) := by
  intro i j eq
  exact (upper n).equivFin.symm.injective (Subtype.ext eq)

noncomputable def zeroTime {n : ℕ} (f : Fin n→Plane) (e : Fin n×Fin n) : ℝ :=
  -(horizontal f e)/gap e

noncomputable def exceptions {n : ℕ} (f : Fin n→Plane) : Finset ℝ :=
  ((upper n).image (zeroTime f)) ∪ ((upper (upper n).card).biUnion fun pair =>
    (law f (which n pair.1)-law f (which n pair.2)).roots.toFinset)

private theorem distinct_sites {n : ℕ} (f : Fin n→Plane) {t : ℝ} (good : t∉exceptions f)
    {i j : Fin n} (ij : i<j) : position f t i ≠ position f t j := by
  intro eq
  have he : (i,j)∈upper n := mem_upper.mpr ij
  have x := congrArg (fun p : Plane => p 0) eq
  change f i 0+t*speed i=f j 0+t*speed j at x
  have collision : t=zeroTime f (i,j) := by
    apply (eq_div_iff (gap_pos he).ne').mpr
    change t*(speed j-speed i)= -(f j 0-f i 0)
    linear_combination -x
  exact good (mem_union_left _ (mem_image.mpr ⟨(i,j),he,collision.symm⟩))

theorem position_injective {n : ℕ} (f : Fin n→Plane) {t : ℝ} (good : t∉exceptions f) :
    Function.Injective (position f t) := by
  intro i j eq
  rcases lt_trichotomy i j with lt|same|gt
  · exact False.elim (distinct_sites f good lt eq)
  · exact same
  · exact False.elim (distinct_sites f good gt eq.symm)

private theorem values_unequal {n : ℕ} (f : Fin n→Plane) {t : ℝ} (good : t∉exceptions f)
    {i j : Fin (upper n).card} (ij : i<j) : (law f (which n i)).eval t ≠ (law f (which n j)).eval t := by
  intro eq
  have nz : law f (which n i)-law f (which n j)≠0 := sub_ne_zero.mpr
    (fun same => ij.ne (which_injective n (law_unique f (which_mem i) (which_mem j) same)))
  have root : IsRoot (law f (which n i)-law f (which n j)) t := by simp [IsRoot,eq]
  exact good (mem_union_right _ (mem_biUnion.mpr ⟨(i,j),mem_upper.mpr ij,
    Multiset.mem_toFinset.mpr ((mem_roots nz).mpr root)⟩))

theorem lengths_injective {n : ℕ} (f : Fin n→Plane) {t : ℝ} (good : t∉exceptions f) :
    Set.InjOn (edgeLength (position f t)) (↑(upper n) : Set (Fin n×Fin n)) := by
  intro e he d hd eq
  let i := identifier he
  let j := identifier hd
  have a : which n i=e := which_identifier he
  have b : which n j=d := which_identifier hd
  have val := congrArg (fun q : ℝ => q^2) eq
  change (edgeLength (position f t) e)^2=(edgeLength (position f t) d)^2 at val
  rw [measured,measured] at val
  have ev : (law f (which n i)).eval t=(law f (which n j)).eval t := by rwa [a,b]
  rcases lt_trichotomy i j with lt|same|gt
  · exact False.elim (values_unequal f good lt ev)
  · exact a.symm.trans ((congrArg (which n) same).trans b)
  · exact False.elim (values_unequal f good gt ev.symm)

theorem full_rare_count {n : ℕ} (f : Fin n→Plane) {t : ℝ} (good : t∉exceptions f) :
    (rareDistances (sites (position f t))).card=n.choose 2 :=
  Erdos132.UniquePlanarDistances.maximal _ (position_injective f good) (lengths_injective f good)

theorem each_once {n : ℕ} (f : Fin n→Plane) {t : ℝ} (good : t∉exceptions f)
    {i j : Fin n} (ij : i<j) :
    pairMultiplicity (sites (position f t)) (dist (position f t i) (position f t j))=1 :=
  Erdos132.UniquePlanarDistances.multiplicity_one _ (position_injective f good) (lengths_injective f good) ij

theorem every_distance_positive {n : ℕ} (f : Fin n→Plane) {t : ℝ} (good : t∉exceptions f)
    {i j : Fin n} (ij : i≠j) : 0 < dist (position f t i) (position f t j) :=
  dist_pos.mpr (fun eq => ij (position_injective f good eq))

end Erdos132.HorizontalPerturbation
#print axioms Erdos132.HorizontalPerturbation.measured
#print axioms Erdos132.HorizontalPerturbation.law_unique
#print axioms Erdos132.HorizontalPerturbation.position_injective
#print axioms Erdos132.HorizontalPerturbation.lengths_injective
#print axioms Erdos132.HorizontalPerturbation.full_rare_count
#print axioms Erdos132.HorizontalPerturbation.each_once
#print axioms Erdos132.HorizontalPerturbation.every_distance_positive
