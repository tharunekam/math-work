module

public import Ruliology.CellularAutomata.Rule30PeriodTwoMass
public import W51ForcedHalf

@[expose] public section
namespace W51.CanonicalSparseLag

open W51.ForcedHalf (simulate)
open Ruliology.CellularAutomata.Rule30ZeroBoundary.IntegerForm
  (F iter testBit_F_zero testBit_F_succ)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (gstep tr GWord wt)

def clock (t : Nat) : Bool := decide (t%2=1)

def Hit (Y t : Nat) : Prop :=
  clock t=true ∧ simulate clock Y.testBit t 0=clock (t+1)

/-- While every odd white-wall observation is black, the external black input
is absorbed at the boundary and the full canonical western half agrees. -/
theorem agrees (Y H : Nat) (active : ∀ t, t<H → t%2=1 → tr Y t=true)
    (t : Nat) (ht : t≤H) : ∀ j, simulate clock Y.testBit t j=(iter F t Y).testBit j := by
  induction t with
  | zero => intro j; rfl
  | succ t ih =>
    intro j
    have small : t≤H := by omega
    cases j with
    | zero =>
      change xor (simulate clock Y.testBit t 1) (simulate clock Y.testBit t 0 || clock t) =
        (F (iter F t Y)).testBit 0
      rw [ih small 1,ih small 0,testBit_F_zero]
      by_cases odd : t%2=1
      · have black : (iter F t Y).testBit 0=true := active t (by omega) odd
        rw [black]
      · simp [clock,odd]
    | succ j =>
      change xor (simulate clock Y.testBit t (j+2))
        (simulate clock Y.testBit t (j+1) || simulate clock Y.testBit t j) =
        (F (iter F t Y)).testBit (j+1)
      rw [ih small (j+2),ih small (j+1),ih small j,testBit_F_succ]

theorem words_delay (Y m : Nat) (word : GWord (tr Y) (2*m+2)) :
    ∀ t, t≤2*m+2 → ¬ Hit Y t := by
  have active (t : Nat) (ht : t<2*m+2) (odd : t%2=1) : tr Y t=true := by
    have good := word t ht
    have nz : t≠0 := by omega
    simpa only [gstep, if_neg nz, if_pos odd] using good
  intro t ht hit
  have odd : t%2=1 := of_decide_eq_true hit.1
  have early : t<2*m+2 := by omega
  have agree := agrees Y (2*m+2) active t ht 0
  have black : (iter F t Y).testBit 0=true := active t early odd
  have next : clock (t+1)=false := by simp [clock, show ¬(t+1)%2=1 by omega]
  have wrong := hit.2
  rw [agree,black,next] at wrong
  contradiction

#print axioms agrees
#print axioms words_delay
end W51.CanonicalSparseLag
