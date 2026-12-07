import W51SponsorEtherCost

/-! Exact initial population in an arbitrary spatially periodic western
half. The prefix convention counts positive depths 1 through h. -/
namespace W51.SponsorCyclePopulation
open W51.SponsorEtherCost (pop)

theorem one_cycle (L : Nat → Bool) (w : Nat)
    (period : ∀ j, L (j+w+1)=L (j+1)) (h : Nat) :
    pop L (h+w)=pop L h+pop L w := by
  induction h with
  | zero => simp [pop]
  | succ h ih =>
    rw [show h+1+w=(h+w)+1 by omega,pop,ih,period]
    change pop L h+pop L w+(L (h+1)).toNat=pop L h+(L (h+1)).toNat+pop L w
    omega

theorem exact_population (L : Nat → Bool) (w : Nat)
    (period : ∀ j, L (j+w+1)=L (j+1)) (h : Nat) :
    pop L h=(h/w)*pop L w+pop L (h%w) := by
  have blocks (q r : Nat) : pop L (q*w+r)=q*pop L w+pop L r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul,show q*w+w+r=(q*w+r)+w by omega,one_cycle L w period,ih,Nat.succ_mul]
      omega
  have normalization : (h/w)*w+h%w=h := by
    rw [Nat.mul_comm,Nat.div_add_mod]
  simpa only [normalization] using blocks (h/w) (h%w)

#print axioms one_cycle
#print axioms exact_population
end W51.SponsorCyclePopulation
