prelude
import RamseyPaleyAutomatonBounds
import Init.Data.Int.Pow

set_option exponentiation.threshold 512
set_option maxRecDepth 64000

namespace Erdos77PaleyCliqueScale

open Erdos77PaleyAutomaton

private def evalCount : Nat → Nat × Nat
  | 0 => (1,4)
  | n+1 => let v := evalCount n; (v.2,4*v.2+v.1)

private theorem eval_exact (n : Nat) : evalCount n=(count n,count (n+1)) := by
  induction n with
  | zero => rw [counts.1,counts.2.1]; rfl
  | succ n ih => rw [evalCount,ih,counts.2.2 n]

private theorem step (n : Nat) : 4^277*count (n+1) ≤ count ((n+1)+266) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      change 4^277*count 1 ≤ count 267
      rw [← show (evalCount 1).1=count 1 from congrArg Prod.fst (eval_exact 1),
          ← show (evalCount 267).1=count 267 from congrArg Prod.fst (eval_exact 267)]
      decide +kernel
    | succ n =>
      cases n with
      | zero =>
        change 4^277*count 2 ≤ count 268
        rw [← show (evalCount 2).1=count 2 from congrArg Prod.fst (eval_exact 2),
            ← show (evalCount 268).1=count 268 from congrArg Prod.fst (eval_exact 268)]
        decide +kernel
      | succ n =>
        have h0 := ih n (by omega)
        have h1 := ih (n+1) (by omega)
        change 4^277*count ((n+1)+2) ≤ count (((n+1)+266)+2)
        rw [counts.2.2,counts.2.2 ((n+1)+266),Nat.mul_add]
        have h1' := Nat.mul_le_mul_left 4 h1
        have e : 4^277*(4*count ((n+1)+1))=4*(4^277*count ((n+1)+1)) := by ac_rfl
        rw [e]
        exact Nat.add_le_add h1' h0

private theorem four_le (n : Nat) : 4^n ≤ count n := by
  induction n with
  | zero => simp [counts.1]
  | succ n ih =>
    cases n with
    | zero => rw [counts.2.1]; decide
    | succ n =>
      rw [Nat.pow_succ,counts.2.2]
      have h := Nat.mul_le_mul_left 4 ih
      omega

/-- For every n, even assigning an arbitrary fresh coloring to *all pairs of
constructed words* forces a large ordinary monochromatic clique. This is the
finite order comparison needed by the actual graph specialization. -/
theorem exponential_threshold (n : Nat) : 4^(n+11*((n-1)/266)) ≤ count n := by
  cases n with
  | zero => simp [counts.1]
  | succ n =>
    have blocks (t r : Nat) : 4^((r+1)+277*t) ≤ count ((r+1)+266*t) := by
      induction t with
      | zero => simpa using four_le (r+1)
      | succ t ih =>
        have h := step (r+266*t)
        have e : (r+266*t)+1=(r+1)+266*t := by omega
        rw [e] at h
        have hh := Nat.mul_le_mul_left (4^277) ih
        rw [← Nat.pow_add] at hh
        have idx : (r+1)+266*(t+1) = (r+1)+266*t+266 := by omega
        have exp : (r+1)+277*(t+1) = 277+((r+1)+277*t) := by omega
        rw [idx,exp]
        exact Nat.le_trans hh h
    have h := blocks (n/266) (n%266)
    have div := Nat.div_add_mod n 266
    have h1 : n%266+1+266*(n/266) = n+1 := by omega
    have h2 : n%266+1+277*(n/266) = n+1+11*(n/266) := by omega
    simpa only [h1,h2,Nat.add_sub_cancel] using h

end Erdos77PaleyCliqueScale
#print axioms Erdos77PaleyCliqueScale.exponential_threshold
