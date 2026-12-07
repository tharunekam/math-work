prelude
import UniformRowReturns

namespace Rule30GapBudget
open Rule30PairSeparation (RuleLaw)

/-- A concrete uniform modulus for every nonempty finite starting
configuration. The number of initial black sites and their diameter
do not occur in the threshold. -/
theorem uniform_modulus (q : Nat) :
    ∃h₀:Nat,∀(x : Nat→Int→Bool),RuleLaw x → ∀(a h n : Nat) (c : Int),
      h₀≤h → x a c=true → x a (c+(n:Int))=true →
      (∀z:Int,z<c→x a z=false) → (∀z:Int,c+(n:Int)<z→x a z=false) →
      q*fCount x a h (c-(h:Int)) (h+n+h+1)≤bCount x (a+h) (c-(h:Int)) (h+n+h+1) := by
  let s:=90+60*q
  refine ⟨threshold s,?_⟩
  intro x law a h n c old left right west east
  have eq:=finite_row x law a h s n c (by dsimp [s];omega) old left right west east
  dsimp [s] at eq
  rw [Nat.add_mul,Nat.mul_assoc] at eq
  omega

/-- Every growing retrospective horizon, however slowly it grows, captures
a past black visit for asymptotically all black sites in the whole singleton
row. The integer q expresses an arbitrary inverse error tolerance. -/
theorem singleton_growing (x : Nat→Int→Bool) (law : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (window : Nat→Nat)
    (valid : ∀t,window t≤t) (grows : ∀b:Nat,∃T:Nat,∀t,T≤t→b≤window t)
    (q : Nat) : ∃T:Nat,∀t,T≤t →
      q*fCount x (t-window t) (window t) (-(t:Int)) (2*t+1)≤
        bCount x t (-(t:Int)) (2*t+1) := by
  let s:=90+60*q
  obtain ⟨T,settled⟩:=grows (threshold s)
  refine ⟨T,?_⟩
  intro t tT
  have age : t-window t+window t=t := by have := valid t;omega
  have d:=singleton_row x law seed (t-window t) (window t) s
    (by dsimp [s];omega) (settled t tT)
  rw [age] at d
  dsimp [s] at d
  rw [Nat.add_mul,Nat.mul_assoc] at d
  omega

end Rule30GapBudget
#print axioms Rule30GapBudget.uniform_modulus
#print axioms Rule30GapBudget.singleton_growing
