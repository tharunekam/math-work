import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-! Finite interfaces are a sufficient boundary condition for the
sponsor's finite-seed obstruction. A spatially constant triple turns
white in one Rule 30 tick, independently on each tail. -/
namespace W51.SponsorFiniteInterfaces

open Ruliology.CellularAutomata
open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30PeriodTwoSideways (FinConfig CQ01_iff_no_finite_alternating)
open Rule30PeriodTwoCoupled (CQ01 altCol)

def edge (x : Int → Bool) (p : Int) : Bool := xor (x p) (x (p+1))

theorem edge_cost (x : Int → Bool) (p : Int) :
    (evol x 1 p).toNat≤(edge x (p-1)).toNat+(edge x p).toNat := by
  change (rule (x (p-1)) (x p) (x (p+1))).toNat≤
    (xor (x (p-1)) (x (p-1+1))).toNat+(xor (x p) (x (p+1))).toNat
  rw [show p-1+1=p by omega]
  cases x (p-1) <;> cases x p <;> cases x (p+1) <;> decide

/-- Every change in the initial row produces a black output one or two
cells to its east at the next tick. -/
theorem edge_witness (x : Int → Bool) (p : Int) :
    (edge x p).toNat≤(evol x 1 (p+1)).toNat+(evol x 1 (p+2)).toNat := by
  change (xor (x p) (x (p+1))).toNat≤
    (rule (x (p+1-1)) (x (p+1)) (x (p+1+1))).toNat+
    (rule (x (p+2-1)) (x (p+2)) (x (p+2+1))).toNat
  rw [show p+1-1=p by omega,show p+1+1=p+2 by omega,show p+2-1=p+1 by omega,
    show p+2+1=p+3 by omega]
  cases x p <;> cases x (p+1) <;> cases x (p+2) <;> cases x (p+3) <;> decide

private theorem far (w : Nat) (p : Int) (outside : w+1<p.natAbs) :
    w<(p-1).natAbs ∧ w<p.natAbs ∧ w<(p+1).natAbs := by
  have l := Int.natAbs_add_le (p-1) 1
  have r := Int.natAbs_add_le (p+1) (-1)
  rw [show p-1+1=p by omega] at l
  rw [show p+1+(-1)=p by omega] at r
  change p.natAbs≤(p-1).natAbs+1 at l
  change p.natAbs≤(p+1).natAbs+1 at r
  omega

theorem finite_edge {x : Int → Bool} (finite : FinConfig x) : FinConfig (edge x) := by
  obtain ⟨w,dark⟩ := finite
  refine ⟨w+1,fun p out => ?_⟩
  obtain ⟨_,here,east⟩ := far w p out
  unfold edge
  rw [dark _ here,dark _ east]
  rfl

theorem finite_next_of_finite_edge {x : Int → Bool} (finite : FinConfig (edge x)) :
    FinConfig (evol x 1) := by
  obtain ⟨w,quiet⟩ := finite
  refine ⟨w+1,fun p out => ?_⟩
  obtain ⟨west,here,_⟩ := far w p out
  have cost := edge_cost x p
  rw [quiet _ west,quiet _ here] at cost
  cases val : evol x 1 p with
  | false => rfl
  | true => rw [val] at cost; exact False.elim (by exact Nat.not_succ_le_zero 0 cost)

theorem finite_edge_iff_finite_next (x : Int → Bool) : FinConfig (edge x) ↔ FinConfig (evol x 1) := by
  refine ⟨finite_next_of_finite_edge,?_⟩
  rintro ⟨w,off⟩
  refine ⟨w+2,fun p outside => ?_⟩
  have e1 := (far (w+1) p (by omega)).2.2
  have e2 := (far w (p+1) (by omega)).2.2
  have bound := edge_witness x p
  rw [off _ (by omega : w<(p+1).natAbs),off _ (by
    rw [show p+2=p+1+1 by omega]
    exact e2)] at bound
  cases bit : edge x p with
  | false => rfl
  | true => rw [bit] at bound; exact False.elim (Nat.not_succ_le_zero 0 bound)

theorem restart (x : Int → Bool) (s : Nat) : ∀ t p, evol (evol x s) t p=evol x (s+t) p
  | 0, _ => rfl
  | t+1, p => by
    change rule (evol (evol x s) t (p-1)) (evol (evol x s) t p) (evol (evol x s) t (p+1))=_
    rw [restart x s t (p-1),restart x s t p,restart x s t (p+1)]
    rfl

theorem finite_next {x : Int → Bool} (finite : FinConfig x) : FinConfig (evol x 1) :=
  finite_next_of_finite_edge (finite_edge finite)

theorem cq01_iff_finitely_many_interfaces :
    CQ01 ↔ ¬∃ x : Int → Bool, FinConfig (edge x) ∧ ∀ t, evol x t 0=altCol t := by
  rw [CQ01_iff_no_finite_alternating]
  constructor
  · rintro impossible ⟨x,changes,reading⟩
    have first := finite_next_of_finite_edge changes
    have second := finite_next first
    have shift : evol (evol x 1) 1=evol x 2 := funext (restart x 1 1)
    rw [shift] at second
    apply impossible ⟨evol x 2,second,?_⟩
    intro t
    rw [restart,reading]
    simp only [altCol,show (2+t)%2=t%2 by omega]
  · rintro impossible ⟨x,lamp,reading⟩
    exact impossible ⟨x,finite_edge lamp,reading⟩

#print axioms edge_cost
#print axioms edge_witness
#print axioms finite_edge_iff_finite_next
#print axioms finite_edge
#print axioms finite_next_of_finite_edge
#print axioms finite_next
#print axioms restart
#print axioms cq01_iff_finitely_many_interfaces
end W51.SponsorFiniteInterfaces
