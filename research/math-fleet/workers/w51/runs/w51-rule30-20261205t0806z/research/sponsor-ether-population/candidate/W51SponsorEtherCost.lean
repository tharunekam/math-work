import W51SponsorMinimumMass

/-! Exact prefix population in the sponsor's phase-one western ether, whose
seven-site spatial period is proved in Rule30PeriodTwoCoupled. -/
namespace W51.SponsorEtherCost

open Ruliology.CellularAutomata
open Rule30PeriodTwoCoupled (etherLeft)

def pop (r : Nat → Bool) : Nat → Nat
  | 0 => 0
  | h+1 => pop r h+(r (h+1)).toNat

theorem west_seven (h : Nat) : pop (etherLeft 1) (h+7)=pop (etherLeft 1) h+3 := by
  induction h with
  | zero => decide +kernel
  | succ h ih =>
    change pop _ (h+7)+(etherLeft 1 (h+1+7)).toNat=pop _ h+(etherLeft 1 (h+1)).toNat+3
    rw [ih,Rule30PeriodTwoCoupled.etherLeft_depth_add_seven 1 (by omega)]
    omega

theorem west_count (h : Nat) : pop (etherLeft 1) h=3*(h/7)+min (h%7) 2 := by
  have blocks (q r : Nat) : pop (etherLeft 1) (7*q+r)=3*q+pop (etherLeft 1) r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 7*(q+1)+r=(7*q+r)+7 by omega,west_seven,ih]
      omega
  have tails : ∀ r : Fin 7, pop (etherLeft 1) r.val=min r.val 2 := by decide +kernel
  have decomp := blocks (h/7) (h%7)
  rw [show 7*(h/7)+h%7=h by omega,tails ⟨h%7,Nat.mod_lt _ (by decide)⟩] at decomp
  exact decomp

#print axioms west_seven
#print axioms west_count
end W51.SponsorEtherCost
