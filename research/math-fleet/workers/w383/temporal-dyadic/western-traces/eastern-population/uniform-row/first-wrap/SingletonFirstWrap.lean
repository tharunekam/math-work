prelude
import ConeSensitivity
import RingSpectrum
import FirstArrival

namespace Rule30FirstWrap
open Rule30PairSeparation (RuleLaw light_cone)
open Rule30RingCount (ringRow letter)

def evolution (f:Int→Bool) : Nat→Int→Bool
  | 0=>f
  | t+1=>fun z=>evolution f t (z-1) ^^ (evolution f t z || evolution f t (z+1))

private theorem alternates {a b c:Bool} (different:b≠c) : (a=c ↔ a≠b) := by
  cases a <;> cases b <;> cases c <;> decide +revert

/-- The first time the nonzero copies of the singleton can reach the origin.
All cells on the deciding ray belong to the genuine unwrapped orbit. -/
theorem compare_cone (x y:Nat→Int→Bool) (ux:RuleLaw x) (uy:RuleLaw y) (n:Nat)
    (pos:0<n) (single:∀z:Int,x 0 z=decide (z=0))
    (wrap:∀z:Int,-(n:Int)≤z→z≤(n:Int)→y 0 z=decide (z=0 ∨ z= -(n:Int) ∨ z=(n:Int))) :
    (x n 0=y n 0) ↔ ∀i:Nat,i<n→x i ((n:Int)-1-(i:Int))=false := by
  let u:=evolution (fun z:Int=>decide (z=0 ∨ z=(n:Int)))
  have lu:RuleLaw u:=fun _ _=>rfl
  have left:=west_endpoint u y lu uy n 0 (by
    change decide (0-(n:Int)=0 ∨ 0-(n:Int)=(n:Int))≠y 0 (0-(n:Int))
    rw [wrap _ (by omega) (by omega)]
    simp [show 0-(n:Int)≠0 by omega,show 0-(n:Int)≠(n:Int) by omega])
    (by
      intro v lo hi
      change decide (v=0 ∨ v=(n:Int))=y 0 v
      rw [wrap v (by omega) (by omega)]
      simp [show v≠ -(n:Int) by omega])
  have right:=east_endpoint x u ux lu n 0 (by
    change x 0 (0+(n:Int))≠decide (0+(n:Int)=0 ∨ 0+(n:Int)=(n:Int))
    rw [single];simp [show (n:Int)≠0 by omega])
    (by
      intro v lo hi
      change x 0 v=decide (v=0 ∨ v=(n:Int))
      rw [single];simp [show v≠(n:Int) by omega])
  simpa only [Int.zero_add] using (alternates (a:=x n 0) left).trans right

def singleWord (n:Nat) := true::List.replicate (n-1) false

private theorem zeros (m i:Nat) : letter (List.replicate m false) i=false := by
  induction m generalizing i with
  | zero=>rfl
  | succ m ih=>cases i with
    | zero=>rfl
    | succ i=>exact ih i

private theorem one (n i:Nat) : letter (singleWord n) i=decide (i=0) := by
  cases i with
  | zero=>rfl
  | succ i=>exact zeros (n-1) i

theorem ring_edges (n:Nat) (np:0<n) (z:Int) (lo:-(n:Int)≤z) (hi:z≤(n:Int)) :
    ringRow (singleWord n) 0 z=decide (z=0 ∨ z= -(n:Int) ∨ z=(n:Int)) := by
  have len:(singleWord n).length=n := by simp [singleWord];omega
  change letter (singleWord n) ((-z % ((singleWord n).length:Int)).toNat)=_
  rw [len,one]
  by_cases zero:z=0
  · subst z;simp
  by_cases west:z= -(n:Int)
  · subst z;simp
  by_cases east:z=(n:Int)
  · subst z
    rw [show -(n:Int)=0-(n:Int) by omega,Int.sub_emod_right]
    simp
  by_cases neg:z<0
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp [show (-z).toNat≠0 by omega,zero,west,east]
  · rw [show -z=((n:Int)-z)-(n:Int) by omega,Int.sub_emod_right,
       Int.emod_eq_of_lt (by omega) (by omega)]
    simp [show ((n:Int)-z).toNat≠0 by omega,zero,west,east]

theorem before_wrap (x:Nat→Int→Bool) (ux:RuleLaw x) (single:∀z:Int,x 0 z=decide (z=0))
    (n t:Nat) (before:t<n) : x t 0=ringRow (singleWord n) t 0 := by
  simpa only [Nat.zero_add] using light_cone x (ringRow (singleWord n)) ux (fun _ _=>rfl)
    0 (-(t:Int)) (t:Int) (fun z lo hi=>by
      rw [single,ring_edges n (by omega) z (by omega) (by omega)]
      simp [show z≠ -(n:Int) by omega,show z≠(n:Int) by omega]) t 0 (by omega) (by omega)

theorem first_wrap (x:Nat→Int→Bool) (ux:RuleLaw x) (single:∀z:Int,x 0 z=decide (z=0))
    (n:Nat) (pos:0<n) : (x n 0=ringRow (singleWord n) n 0) ↔
      ∀i:Nat,i<n→x i ((n:Int)-1-(i:Int))=false :=
  compare_cone x (ringRow (singleWord n)) ux (fun _ _=>rfl) n pos single (ring_edges n pos)

theorem odd_first_wrap (x:Nat→Int→Bool) (ux:RuleLaw x) (single:∀z:Int,x 0 z=decide (z=0))
    (n:Nat) (odd:n%2=1) : x n 0≠ringRow (singleWord n) n 0 := by
  intro eq
  let t:=n/2
  have white:=(first_wrap x ux single n (by omega)).mp eq t (by dsimp [t];omega)
  have black:=Rule30FirstArrival.left_corner x ux 0 t (t:Int) (by rw [single];simp)
    (fun z a b=>by rw [single];simp [show z≠0 by omega])
  rw [Nat.zero_add] at black
  rw [show (n:Int)-1-(t:Int)=(t:Int) by dsimp [t];omega,black] at white
  contradiction

end Rule30FirstWrap
#print axioms Rule30FirstWrap.compare_cone
#print axioms Rule30FirstWrap.ring_edges
#print axioms Rule30FirstWrap.before_wrap
#print axioms Rule30FirstWrap.first_wrap
#print axioms Rule30FirstWrap.odd_first_wrap
