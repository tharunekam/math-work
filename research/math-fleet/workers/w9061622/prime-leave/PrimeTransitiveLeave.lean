module

public import PrimeLeaveGraph
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

namespace Erdos552.PrimeOrder

open scoped BigOperators
open Equiv

variable {V : Type*} [Fintype V] {p : ℕ} [prime : Fact p.Prime]

def relationGroup (R : V→V→Prop) : Subgroup (Perm V) where
  carrier := {f | ∀ i j,R (f i) (f j) ↔ R i j}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun f g i j => (f _ _).trans (g i j)
  inv_mem' := by
    intro f hf i j
    simpa using (hf (f.symm i) (f.symm j)).symm

/-- A transitive binary relation on prime many points has a translation chart. -/
theorem prime_transitive_chart (card : Fintype.card V=p) (R : V→V→Prop)
    (transitive : ∀ x y,∃ f : Perm V,f x=y ∧ ∀ i j,R (f i) (f j) ↔ R i j) :
    ∃ e : ZMod p ≃ V,∀ i j t,R (e (i+t)) (e (j+t)) ↔ R (e i) (e j) := by
  classical
  have pos : 0<Fintype.card V := card ▸ prime.out.pos
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp pos
  let H := relationGroup R
  let orbit := MulAction.orbit H v
  have onto (y : V) : y∈orbit := by
    obtain ⟨f,hf,hr⟩ := transitive v y
    exact ⟨(⟨f,hr⟩ : H),hf⟩
  let chart : orbit ≃ V := Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun y => ⟨⟨y,onto y⟩,rfl⟩⟩
  have orbitCard : Fintype.card (MulAction.orbit H v)=p := (Fintype.card_congr chart).trans card
  have divides : p ∣ Fintype.card H := by
    refine ⟨Fintype.card (MulAction.stabilizer H v),?_⟩
    rw [←orbitCard]
    exact (MulAction.card_orbit_mul_card_stabilizer_eq_card_group H v).symm
  obtain ⟨h,ho⟩ := exists_prime_orderOf_dvd_card p divides
  let f : Perm V := h.val
  have order : orderOf f=p := (Subgroup.orderOf_coe h).trans ho
  have cycle : f.IsCycle := Perm.isCycle_of_prime_order'' (card ▸ prime.out) (order.trans card.symm)
  have support := Finset.eq_univ_of_card f.support (cycle.orderOf.symm.trans (order.trans card.symm))
  have moving (x : V) : f x≠x := Perm.mem_support.mp <| by rw [support]; exact Finset.mem_univ x
  let visit := fun i : ZMod p => (f^i.val) v
  have cover : Function.Surjective visit := by
    intro y
    obtain ⟨i,hi,hv⟩ := (cycle.sameCycle (moving v) (moving y)).exists_pow_eq'
    exact ⟨(i:ZMod p),by simpa [visit,ZMod.val_natCast_of_lt (show i<p by rwa [order] at hi)] using hv⟩
  let e := Equiv.ofBijective visit ((Fintype.bijective_iff_surjective_and_card visit).2
    ⟨cover,(ZMod.card p).trans card.symm⟩)
  have shift (i t : ZMod p) : e (i+t)=(f^t.val) (e i) := by
    change (f^(i+t).val) v=(f^t.val) ((f^i.val) v)
    have reduce (n : ℕ) : f^(n%p)=f^n := by simpa only [order] using pow_mod_orderOf f n
    rw [ZMod.val_add,reduce,add_comm,pow_add,Perm.mul_apply]
  refine ⟨e,fun i j t => ?_⟩
  rw [shift,shift]
  exact (H.pow_mem h.property t.val : f^t.val ∈ relationGroup R) (e i) (e j)

/-- In an arbitrary finite simple regular C4-free graph of odd prime order,
vertex transitivity of the zero-common-neighbor relation forces degree at most two. -/
theorem prime_transitive_leave_degree (card : Fintype.card V=p) (odd : p≠2) (G : V→V→Bool)
    (k : ℕ) (loopless : ∀ i,G i i=false) (symmetry : ∀ i j,G i j=G j i)
    (regular : ∀ i,∑ j,(G i j).toNat=k)
    (squareFree : ∀ {u v x y},u≠v→G u x=true→G v x=true→G u y=true→G v y=true→x=y)
    (transitive : ∀ x y,∃ f : Perm V,f x=y ∧ ∀ i j,
      (¬∃ z,G (f i) z=true ∧ G (f j) z=true) ↔ (¬∃ z,G i z=true ∧ G j z=true)) : k≤2 := by
  classical
  let R := fun i j : V => ¬∃ z,G i z=true ∧ G j z=true
  obtain ⟨e,cyclic⟩ := prime_transitive_chart card R transitive
  let B := fun i j : ZMod p => G (e i) (e j)
  have deg (i : ZMod p) : ∑ j,(B i j).toNat=k :=
    (e.sum_comp (fun v => (G (e i) v).toNat)).trans (regular (e i))
  have step (v : ZMod p) : (B 0 v).toNat+(if v=0 then 1 else 0)≤1 := by
    by_cases eq : v=0
    · simp [eq,B,loopless]
    · cases B 0 v <;> simp [eq]
  have lim := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => step v)
  rw [Finset.sum_add_distrib,deg] at lim
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
    ZMod.card,smul_eq_mul,mul_one] at lim
  apply prime_leave_cyclic_degree odd k (by omega) (fun i => loopless _) (fun i j => symmetry _ _) deg
    (fun diff a b c d => e.injective (squareFree (fun h => diff (e.injective h)) a b c d)) 
  intro i j t _
  have rel (a b : ZMod p) : noCommon B a b ↔ R (e a) (e b) := by
    constructor
    · intro no ⟨z,hz⟩
      exact no ⟨e.symm z,by simpa [B] using hz⟩
    · intro no ⟨z,hz⟩
      exact no ⟨e z,hz⟩
  rw [rel,rel]
  exact cyclic i j t

#print axioms prime_transitive_chart
#print axioms prime_transitive_leave_degree

end Erdos552.PrimeOrder
