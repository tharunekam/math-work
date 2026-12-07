import W51SponsorClockPopulation

/-! An explicit readout deadline applied to the actual singleton orbit.
The population is measured in the western half at the proposed start age;
the positions of those black sites enter no deadline parameter. -/
namespace W51.SponsorSingletonGateDeadline

open Ruliology.CellularAutomata
open Rule30Jen (cell cell_eq_false_of_lt)
open Rule30Realization (evol)
open Rule30PeriodTwoCoupled (altCol)
open Rule30PeriodTwoSideways (glue)
open W51.SponsorEtherCost (pop)

def western (A j : Nat) := cell A (-(j:Int))
def eastern (A j : Nat) := cell A (j:Int)
def westMass (A : Nat) := pop (western A) A

theorem restarts (A : Nat) : ∀ t q, evol (cell A) t q=cell (A+t) q
  | 0, _ => rfl
  | t+1, q => by
    change Rule30Jen.rule (evol (cell A) t (q-1)) (evol (cell A) t q) (evol (cell A) t (q+1))=_
    rw [restarts A t (q-1),restarts A t q,restarts A t (q+1)]
    rfl

theorem glue_at_age (A : Nat) (black : cell A 0=true) : glue (western A) (eastern A)=cell A := by
  funext q
  unfold glue
  split
  · unfold western
    congr 1
    omega
  · split
    · rename_i zero
      subst q
      exact black.symm
    · unfold eastern
      congr 1
      omega

theorem mass_bound (A h : Nat) : pop (western A) h≤westMass A := by
  have larger (k d : Nat) : pop (western A) k≤pop (western A) (k+d) := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      change _≤pop (western A) (k+d)+(western A (k+d+1)).toNat
      omega
  have beyond (d : Nat) : pop (western A) (A+d)=westMass A := by
    induction d with
    | zero => rfl
    | succ d ih =>
      change pop (western A) (A+d)+(western A (A+d+1)).toNat=westMass A
      have off : western A (A+d+1)=false := cell_eq_false_of_lt A _ (by omega)
      rw [off,ih]; rfl
  by_cases near : h≤A
  · have bound := larger h (A-h)
    simpa only [show h+(A-h)=A by omega,westMass] using bound
  · exact Nat.le_of_eq (by simpa only [show A+(h-A)=h by omega] using beyond (h-A))

theorem deadline (A h T p : Nat) (positive : 0<p) (long : 4*(T+p)*(westMass A+1)≤h)
    (alternating : ∀ t, t≤h → cell (A+t) 0=altCol t) :
    ∃ s, T≤s ∧ 2*(s+p)+1<h ∧ cell (A+(2*(s+p)+1)) 1≠cell (A+(2*s+1)) 1 := by
  have black : cell A 0=true := alternating 0 (Nat.zero_le _)
  have glued := glue_at_age A black
  have result := W51.SponsorClockPopulation.physical_gate_deadline (western A) (eastern A) h T p
    (westMass A) positive (mass_bound A h) long (by
      intro t inside
      rw [glued,restarts]
      exact alternating t inside)
  simpa only [glued,restarts] using result

theorem forever (A T p : Nat) (positive : 0<p) (alternating : ∀ t, cell (A+t) 0=altCol t) :
    ∃ s, T≤s ∧ 2*(s+p)+1<4*(T+p)*(westMass A+1) ∧
      cell (A+(2*(s+p)+1)) 1≠cell (A+(2*s+1)) 1 :=
  deadline A _ T p positive (Nat.le_refl _) (fun t _ => alternating t)

#print axioms restarts
#print axioms glue_at_age
#print axioms mass_bound
#print axioms deadline
#print axioms forever
end W51.SponsorSingletonGateDeadline
