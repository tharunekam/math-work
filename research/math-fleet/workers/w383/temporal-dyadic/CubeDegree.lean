import CubeBoundary
import DyadicBlocks

namespace Rule30Cube
open Rule30DyadicAnd (sign Small)

def weight (a b : Bool) : Int := if a=b then 0 else 1
def degree (f : Nat → Bool) : Nat → Nat → Int
  | 0,_=>0
  | k+1,t=>degree f k t+weight (f t) (f (mate (2^k) t))

private theorem signed_weight (a b : Bool) : sign a*weight a b=term a b := by
  cases a <;> cases b <;> decide

private theorem sign_abs (a : Bool) : |sign a|=1 := by cases a <;> decide

theorem signed_degree_prefix (f : Nat → Bool) (k n : Nat) :
    |part (fun t=>sign (f t)*degree f k t) 0 n|+1≤((2^k:Nat):Int) := by
  induction k with
  | zero => simp [degree,part]
  | succ k ih =>
    have hp : (0:Nat)<2^k := by positivity
    have edge:=flow_prefix f (2^k) n hp
    have split : part (fun t=>sign (f t)*degree f (k+1) t) 0 n=
        part (fun t=>sign (f t)*degree f k t) 0 n+part (flow f (2^k)) 0 n := by
      simp only [part,degree,Int.mul_add,signed_weight,flow,Finset.sum_add_distrib]
    rw [split,Nat.pow_succ]
    rw [Nat.cast_mul]
    have tri:=abs_add_le (part (fun t=>sign (f t)*degree f k t) 0 n) (part (flow f (2^k)) 0 n)
    omega

private theorem part_abs_dominated (f g : Nat → Int) (le : ∀i, |f i|≤g i)
    (a n : Nat) : |part f a n|≤part g a n := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    have pas (z : Nat → Int) : part z a (n+1)=part z a n+z (a+n) := by
      simp [part,Finset.sum_range_succ]
    rw [pas,pas]
    have tri:=abs_add_le (part f a n) (f (a+n))
    have b:=le (a+n)
    omega

theorem discrepancy_by_degree (f : Nat → Bool) (k n : Nat) (D : Int) (pos : 0≤D) :
    D*|part (fun t=>sign (f t)) 0 n|≤
      part (fun t=>|D-degree f k t|) 0 n+((2^k:Nat):Int)-1 := by
  let ε:=fun t=>sign (f t)*(D-degree f k t)
  let flowSum:=part (fun t=>sign (f t)*degree f k t) 0 n
  have a : D*part (fun t=>sign (f t)) 0 n=part ε 0 n+flowSum := by
    unfold flowSum part
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp [ε]
    ring
  have le : |part ε 0 n|≤part (fun t=>|D-degree f k t|) 0 n := by
    apply part_abs_dominated
    intro i
    simp [ε,abs_mul,sign_abs]
  have v:=signed_degree_prefix f k n
  change |flowSum|+1≤_ at v
  have ab:=abs_add_le (part ε 0 n) flowSum
  rw [←a,abs_mul,abs_of_nonneg pos] at ab
  omega

/-- For every requested precision, choose a finite collection of dyadic
directions. Its allowed relative degree error is uniform at all late times. -/
def DegreeControl (f : Nat → Bool) : Prop :=
  ∀q : Nat, 0<q → ∃ k D : Nat, 0<D ∧ ∃N, ∀n : Nat, N≤n →
    ((2*q:Nat):Int)*part (fun t=>|(D:Int)-degree f k t|) 0 n≤(D:Int)*(n:Int)

theorem small_of_degree_control (f : Nat → Bool) (control : DegreeControl f) :
    Small (part (fun t=>sign (f t)) 0) := by
  intro q hq
  obtain ⟨k,D,dpos,n₀,cap⟩:=control q hq
  refine ⟨max n₀ (2*q*2^k),?_⟩
  intro n large
  have first : n₀≤n := by omega
  have budget : 2*q*2^k≤n := by omega
  have bud : ((2*q:Nat):Int)*((2^k:Nat):Int)≤(n:Int) := by exact_mod_cast budget
  have d : (0:Int)<(D:Int) := by exact_mod_cast dpos
  have dn : (n:Int)≤(D:Int)*(n:Int) := by
    have h:=mul_le_mul_of_nonneg_right (show (1:Int)≤(D:Int) by omega)
      (show (0:Int)≤(n:Int) by positivity)
    simpa using h
  have edge:=discrepancy_by_degree f k n D (by positivity)
  have scaled:=mul_le_mul_of_nonneg_left edge (show (0:Int)≤((2*q:Nat):Int) by positivity)
  have bc:=cap n first
  have result : (D:Int)*((q:Int)*|part (fun t=>sign (f t)) 0 n|)≤(D:Int)*(n:Int) := by
    push_cast at scaled bc bud
    nlinarith
  by_contra bad
  exact (not_lt_of_ge result) (mul_lt_mul_of_pos_left (lt_of_not_ge bad) d)

end Rule30Cube
#print axioms Rule30Cube.signed_degree_prefix
#print axioms Rule30Cube.discrepancy_by_degree
#print axioms Rule30Cube.small_of_degree_control
