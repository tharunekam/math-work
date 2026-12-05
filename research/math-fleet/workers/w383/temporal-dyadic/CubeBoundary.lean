import Mathlib
import DyadicAnd

namespace Rule30Cube
open Rule30DyadicAnd (sign)

def part (f : Nat → Int) (a n : Nat) : Int :=
  ∑ i ∈ Finset.range n, f (a+i)

theorem part_split (f : Nat → Int) (a r n : Nat) :
    part f a (r+n)=part f a r+part f (a+r) n := by
  simp only [part,Finset.sum_range_add,Nat.add_assoc]

theorem part_abs (f : Nat → Int) (bounded : ∀i, |f i|≤1) (a n : Nat) :
    |part f a n|≤(n:Int) := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    have eq : part f a (n+1)=part f a n+f (a+n) := by
      simp [part,Finset.sum_range_succ]
    rw [eq]
    have tri:=abs_add_le (part f a n) (f (a+n))
    have b:=bounded (a+n)
    omega

/-- Each complete pairing block contributes zero. There is only one
incomplete block at the end of a prefix, with at most h uncancelled terms. -/
theorem paired_prefix (f : Nat → Int) (h : Nat) (hp : 0<h) (bounded : ∀i, |f i|≤1)
    (pairing : ∀b i : Nat, i<h → f ((h+h)*b+h+i) = - f ((h+h)*b+i))
    (n : Nat) : |part f 0 n|≤(h:Int) := by
  have block (b : Nat) : part f ((h+h)*b) (h+h)=0 := by
    rw [part_split]
    have neg : part f ((h+h)*b+h) h= -part f ((h+h)*b) h := by
      unfold part
      rw [←Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi=>pairing b i (Finset.mem_range.mp hi)
    omega
  have complete (b : Nat) : part f 0 ((h+h)*b)=0 := by
    induction b with
    | zero => simp [part]
    | succ b ih => rw [Nat.mul_succ,part_split,ih,Nat.zero_add,block,Int.zero_add]
  let b:=n/(h+h)
  let r:=n%(h+h)
  let s:=(h+h)*b
  have br : s+r=n := Nat.div_add_mod _ _
  have small : r<h+h := Nat.mod_lt _ (by omega)
  have same : part f 0 n=part f s r := by
    rw [←br,part_split]
    change part f 0 ((h+h)*b)+part f (0+s) r=part f s r
    rw [complete,Nat.zero_add,Int.zero_add]
  rw [same]
  by_cases first : r≤h
  · have z:=part_abs f bounded s r
    omega
  · let rem:=h+h-r
    have fill : r+rem=h+h := by dsimp [rem]; omega
    have z:=block b
    change part f s (h+h)=0 at z
    rw [←fill,part_split] at z
    have e : part f s r= -part f (s+r) rem := by omega
    rw [e,abs_neg]
    have tail:=part_abs f bounded (s+r) rem
    dsimp [rem] at *
    omega

def mate (h n : Nat) := if n%(h+h)<h then n+h else n-h

def term (a b : Bool) : Int := if a=b then 0 else sign a

def flow (f : Nat → Bool) (h n : Nat) := term (f n) (f (mate h n))

private theorem term_anti (a b : Bool) : term b a= -term a b := by
  cases a <;> cases b <;> decide

theorem mate_halves (h b i : Nat) (inside : i<h) :
    mate h ((h+h)*b+i)=(h+h)*b+h+i ∧ mate h ((h+h)*b+h+i)=(h+h)*b+i := by
  have low : i<h+h := by omega
  have high : h+i<h+h := by omega
  constructor
  · rw [mate,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt low,if_pos inside]
    omega
  · rw [show (h+h)*b+h+i=(h+h)*b+(h+i) by omega,mate,
      Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt high,if_neg (by omega)]
    omega

theorem flow_prefix (f : Nat → Bool) (h n : Nat) (hp : 0<h) :
    |part (flow f h) 0 n|≤(h:Int) := by
  refine paired_prefix _ h hp ?_ ?_ n
  · intro i
    change |term (f i) (f (mate h i))|≤1
    cases f i <;> cases f (mate h i) <;> decide
  · intro b i hi
    have m:=mate_halves h b i hi
    simp only [flow,m.1,m.2]
    exact term_anti _ _

/-- The spatial AND-source parity for adjacent dyadic times, including
the two outer physical cells whenever they lie inside the light cone. -/
def spatialGate (x : Rule30DyadicAnd.Orbit) (k t : Nat) :=
  Rule30DyadicAnd.gate x k t 0 ^^
    (x t (0-((2^k:Nat):Int)) ^^ x t (0+((2^k:Nat):Int)))

theorem actual_edge (x : Rule30DyadicAnd.Orbit) (law : Rule30DyadicAnd.Law x)
    (k t : Nat) : (x (t+2^k) 0 ^^ x t 0)=spatialGate x k t := by
  rw [Rule30DyadicAnd.cone x law k t 0]
  unfold spatialGate Rule30DyadicAnd.lin
  cases x t (0-((2^k:Nat):Int)) <;> cases x t 0 <;>
    cases x t (0+((2^k:Nat):Int)) <;> cases Rule30DyadicAnd.gate x k t 0 <;> decide

end Rule30Cube
#print axioms Rule30Cube.paired_prefix
#print axioms Rule30Cube.mate_halves
#print axioms Rule30Cube.flow_prefix
#print axioms Rule30Cube.actual_edge
