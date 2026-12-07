import NineCycleGeometry
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

namespace Erdos132.NineCycleFibers
open OddDiameterChords NineCycleGeometry

def link (x a b : Fin 9) : Prop :=
  ∃ c k : Fin 9, 2≤k.val ∧ k.val≤7 ∧ x=shift c k.val ∧ a=close c k ∧ b=far c k

instance (x a b : Fin 9) : Decidable (link x a b) :=
  inferInstanceAs (Decidable (∃ c k : Fin 9, 2≤k.val ∧ k.val≤7 ∧ x=shift c k.val ∧ a=close c k ∧ b=far c k))

private theorem six_links : ∀ x : Fin 9,
    link x (shift x 2) (shift x 4) ∧ link x (shift x 4) (shift x 6) ∧ link x (shift x 6) (shift x 8) ∧
    link x (shift x 7) (shift x 5) ∧ link x (shift x 5) (shift x 3) ∧ link x (shift x 3) (shift x 1) := by
  decide +kernel

def row (x : Fin 9) (r : Bool) (i : Fin 4) : Fin 9 :=
  shift x ((if r then [7,5,3,1] else [2,4,6,8]).getD i.val 0)

private theorem covered : ∀ x a : Fin 9, a≠x → ∃ r : Bool, ∃ i : Fin 4, a=row x r i := by
  decide +kernel

private theorem four_injective (f : Fin 4 → ℝ) (ab : f 0<f 1) (bc : f 1<f 2)
    (cd : f 2<f 3) : Function.Injective f := by
  intro i j eq
  fin_cases i <;> fin_cases j <;> first | rfl | exfalso; linarith only [ab,bc,cd,eq]

theorem row_injective (d : Fin 9 → Fin 9 → ℝ)
    (steps : ∀ c k : Fin 9, 2≤k.val → k.val≤7 → d (shift c k.val) (close c k)<d (shift c k.val) (far c k))
    (x : Fin 9) (r : Bool) : Function.Injective (fun i => d x (row x r i)) := by
  have increasing {a b : Fin 9} (h : link x a b) : d x a<d x b := by
    obtain ⟨c,k,lo,hi,hx,ha,hb⟩ := h
    rw [hx,ha,hb]
    exact steps c k lo hi
  obtain ⟨a,b,c,e,f,g⟩ := six_links x
  cases r with
  | false => exact four_injective _ (increasing a) (increasing b) (increasing c)
  | true => exact four_injective _ (increasing e) (increasing f) (increasing g)

theorem no_three (d : Fin 9 → Fin 9 → ℝ)
    (steps : ∀ c k : Fin 9, 2≤k.val → k.val≤7 → d (shift c k.val) (close c k)<d (shift c k.val) (far c k))
    (x a b c : Fin 9) (xa : a≠x) (xb : b≠x) (xc : c≠x) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (eq1 : d x a=d x b) (eq2 : d x b=d x c) : False := by
  obtain ⟨ra,ia,rfl⟩ := covered x a xa
  obtain ⟨rb,ib,rfl⟩ := covered x b xb
  obtain ⟨rc,ic,rfl⟩ := covered x c xc
  have inj := row_injective d steps x
  cases ra <;> cases rb <;> cases rc
  all_goals first
    | exact ab (congrArg _ (inj _ eq1))
    | exact bc (congrArg _ (inj _ eq2))
    | exact ac (congrArg _ (inj _ (eq1.trans eq2)))

noncomputable def atDistance (d : Fin 9 → Fin 9 → ℝ) (x : Fin 9) (D : ℝ) : Finset (Fin 9) := by
  classical
  exact (Finset.univ.erase x).filter (fun b => d x b=D)

/-- Every circle centred at a vertex has at most two other polygon vertices. -/
theorem physical_degree_le_two (p : Fin 9 → Point) (R D : ℝ)
    (edge : ∀ a b, neighbour a b → sq (p b) (p a)=R)
    (cross : ∀ a b x y, legal a b x y →
      orient (p a) (p b) (p x)*orient (p a) (p b) (p y)<0) (x : Fin 9) :
    (atDistance (fun a b => sq (p a) (p b)) x D).card≤2 := by
  classical
  by_contra! large
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := Finset.two_lt_card.mp large
  have spec {y : Fin 9} (hy : y∈atDistance (fun a b => sq (p a) (p b)) x D) :
      y≠x ∧ sq (p x) (p y)=D := by
    obtain ⟨old,v⟩ := Finset.mem_filter.mp hy
    exact ⟨(Finset.mem_erase.mp old).1,v⟩
  have va := spec ha
  have vb := spec hb
  have vc := spec hc
  exact no_three _ (physical_steps p R edge cross) x a b c va.1 vb.1 vc.1 ab ac bc
    (va.2.trans vb.2.symm) (vb.2.trans vc.2.symm)

open scoped BigOperators

noncomputable def orderedCount (d : Fin 9 → Fin 9 → ℝ) (D : ℝ) : Nat :=
  ∑ x : Fin 9, (atDistance d x D).card

theorem ordered_count_le_eighteen (p : Fin 9 → Point) (R D : ℝ)
    (edge : ∀ a b, neighbour a b → sq (p b) (p a)=R)
    (cross : ∀ a b x y, legal a b x y →
      orient (p a) (p b) (p x)*orient (p a) (p b) (p y)<0) :
    orderedCount (fun a b => sq (p a) (p b)) D ≤ 18 := by
  calc
    _ ≤ ∑ _x : Fin 9, (2:Nat) :=
      Finset.sum_le_sum (fun x _ => physical_degree_le_two p R D edge cross x)
    _ = 18 := by decide +kernel

private theorem row_distinct : ∀ (x : Fin 9) (j : Fin 4), row x false j≠x := by decide +kernel

/-- A single monotone chain already gives four different squared distances. -/
theorem four_distances_from_each (p : Fin 9 → Point) (R : ℝ)
    (edge : ∀ a b, neighbour a b → sq (p b) (p a)=R)
    (cross : ∀ a b x y, legal a b x y →
      orient (p a) (p b) (p x)*orient (p a) (p b) (p y)<0) (x : Fin 9) :
    4 ≤ ((Finset.univ.erase x).image (fun y => sq (p x) (p y))).card := by
  classical
  let f := fun j : Fin 4 => sq (p x) (p (row x false j))
  have inj : Function.Injective f := row_injective _ (physical_steps p R edge cross) x false
  have sub : Finset.univ.image f ⊆ (Finset.univ.erase x).image (fun y => sq (p x) (p y)) := by
    intro v hv
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨row x false j,Finset.mem_erase.mpr ⟨row_distinct x j,Finset.mem_univ _⟩,eq⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at h
  simpa only [Finset.card_univ,Fintype.card_fin] using h

end Erdos132.NineCycleFibers
#print axioms Erdos132.NineCycleFibers.row_injective
#print axioms Erdos132.NineCycleFibers.no_three
#print axioms Erdos132.NineCycleFibers.physical_degree_le_two
#print axioms Erdos132.NineCycleFibers.ordered_count_le_eighteen
#print axioms Erdos132.NineCycleFibers.four_distances_from_each
