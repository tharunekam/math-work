prelude
import DiagonalReturn

namespace Rule30ProfileDistance
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (front)
open Rule30DyadicCoordinates (record before_record record_flip)
open Rule30DiagonalReturn (profile same)

private theorem repeatAt {α : Type} (f : Nat → α) (p : Nat)
    (period : ∀ t, f (t+p)=f t) (t q : Nat) : f (t+q*p)=f t := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul,←Nat.add_assoc,period,ih]

private theorem lower (x : Nat→Int→Bool) (ux : RuleLaw x)
    (seed : ∀ z : Int, x 0 z=decide (z=0)) (p q t i : Nat) (j : Int)
    (below : j < (record x p : Int)) :
    front x j (t+(p+q*(p+p))+i)=front x j (t+i) := by
  have one (s : Nat) := before_record x ux seed p s j below
  have two (s : Nat) : front x j (s+(p+p))=front x j s := by
    rw [←Nat.add_assoc,one,one]
  rw [show t+(p+q*(p+p))+i=(t+i+p)+q*(p+p) by omega,
    repeatAt _ _ two,one]

private theorem first (x : Nat→Int→Bool) (ux : RuleLaw x)
    (seed : ∀ z : Int, x 0 z=decide (z=0)) (p q t i : Nat) (positive : 0<p) :
    front x (record x p : Int) (t+(p+q*(p+p))+i)=
      !front x (record x p : Int) (t+i) := by
  have flip (s : Nat) := record_flip x ux seed p positive s
  have two (s : Nat) : front x (record x p : Int) (s+(p+p))=front x (record x p : Int) s := by
    rw [←Nat.add_assoc,flip,flip,Bool.not_not]
  rw [show t+(p+q*(p+p))+i=(t+i+p)+q*(p+p) by omega,
    repeatAt _ _ two,flip]

private theorem opposite (b : Bool) (bad : (!b)=b) : False := by
  cases b <;> contradiction

/-- The exact spatial agreement depth for any odd multiple of a phase difference.
Taking p to be a power of two gives the radial distance on singleton dyadic phases. -/
theorem same_prefix_iff (x : Nat→Int→Bool) (ux : RuleLaw x)
    (seed : ∀ z : Int, x 0 z=decide (z=0)) (p q t K : Nat) (positive : 0<p) :
    same K (profile x (t+(p+q*(p+p)))) (profile x t) ↔ 2*K < record x p := by
  constructor
  · intro eq_
    apply Classical.byContradiction
    intro no
    let e:=record x p
    have bound : e ≤ 2*K := by dsimp only [e]; omega
    by_cases even : e%2=0
    · let i:=e/2
      have index : i≤K := by dsimp only [i]; omega
      have atSite := (eq_ i index).2
      change front x ((2*i:Nat):Int) (t+(p+q*(p+p))+i)=front x ((2*i:Nat):Int) (t+i) at atSite
      have cast : ((2*i:Nat):Int)=(record x p : Int) := by change _=(e:Int); dsimp only [i]; omega
      rw [cast,first x ux seed p q t i positive] at atSite
      exact opposite _ atSite
    · let i:=e/2+1
      have index : i≤K := by dsimp only [i]; omega
      have atSite := (eq_ i index).1
      change front x (((2*i:Nat):Int)-1) (t+(p+q*(p+p))+i)=
        front x (((2*i:Nat):Int)-1) (t+i) at atSite
      have cast : ((2*i:Nat):Int)-1=(record x p : Int) := by change _=(e:Int); dsimp only [i]; omega
      rw [cast,first x ux seed p q t i positive] at atSite
      exact opposite _ atSite
  · intro below i hi
    constructor
    · exact lower x ux seed p q t i _ (by omega)
    · exact lower x ux seed p q t i _ (by omega)

end Rule30ProfileDistance
#print axioms Rule30ProfileDistance.same_prefix_iff
