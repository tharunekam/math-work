module
public import Std.Sat.CNF.Basic
public section

namespace Erdos132.SparsePrefixCNF

open Std.Sat

/-- The number of the first i new edges carrying colour c. -/
@[expose] def count (w : Nat → Nat) (c : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => count w c i + if w i = c then 1 else 0

/-- Lean's literal variables are zero-based. DIMACS prints these values plus one. -/
@[expose] def atom (i c : Nat) : Nat := 5*i+c
@[expose] def thresholdVar (c i j : Nat) : Nat := 105+((22*c+i)*11+j)

@[expose] def assignment (w : Nat → Nat) (v : Nat) : Bool :=
  if v < 105 then decide (w (v/5) = v%5)
  else let h := v-105
       decide (h%11 ≤ count w (h/11/22) (h/11%22))

theorem atom_value (w : Nat → Nat) {i c : Nat} (hi : i<21) (hc : c<5) :
    assignment w (atom i c) = decide (w i = c) := by
  have low : 5*i+c < 105 := by omega
  have div : (5*i+c)/5=i := by omega
  have md : (5*i+c)%5=c := by omega
  simp [assignment,atom,low,div,md]

theorem prefix_value (w : Nat → Nat) {c i j : Nat} (hi : i<22) (hj : j<11) :
    assignment w (thresholdVar c i j) = decide (j ≤ count w c i) := by
  let a := (22*c+i)*11+j
  have div : a/11=22*c+i := by dsimp [a]; omega
  have md : a%11=j := by dsimp [a]; omega
  have dc : (22*c+i)/22=c := by omega
  have di : (22*c+i)%22=i := by omega
  change assignment w (105+a) = _
  have high : ¬ 105+a < 105 := by omega
  simp [assignment,high,div,md,dc,di]

theorem recurrence (w : Nat → Nat) (c i j : Nat) :
    decide (j+1 ≤ count w c (i+1)) =
    (decide (j+1 ≤ count w c i) || (decide (w i=c) && decide (j ≤ count w c i))) := by
  by_cases colour : w i=c
  · simp [count,colour] <;> omega
  · simp [count,colour]

/-- Every clause of the exact forward and reverse Tseitin equivalence is true. -/
@[expose] def gate (s a x b : Nat) : List (CNF.Clause Nat) :=
  [[(a,false),(s,true)],[(x,false),(b,false),(s,true)],[(s,false),(a,true),(x,true)],
   [(s,false),(a,true),(b,true)]]

theorem gate_sound {v : Nat → Bool} {s a x b : Nat}
    (h : v s = (v a || (v x && v b))) :
    ∀ cl ∈ gate s a x b, cl.eval v = true := by
  intro cl member
  simp only [gate,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;>
    simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, h] <;>
    cases v a <;> cases v x <;> cases v b <;> rfl

theorem physical_gate (w : Nat → Nat) {c i j : Nat} (hc : c<5) (hi : i<21) (hj : j<10) :
    ∀ cl ∈ gate (thresholdVar c (i+1) (j+1)) (thresholdVar c i (j+1)) (atom i c) (thresholdVar c i j),
      cl.eval (assignment w) = true := by
  apply gate_sound
  rw [prefix_value w (by omega) (by omega),prefix_value w (by omega) (by omega),
      atom_value w hi hc,prefix_value w (by omega) (by omega)]
  exact recurrence w c i j

end Erdos132.SparsePrefixCNF
#print axioms Erdos132.SparsePrefixCNF.physical_gate
