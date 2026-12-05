import Rule30Gap16Orbit

/-! The packed row computes the actual singleton Rule 30 spacetime in
coordinates j-t. The two assumptions below are exactly the defining equations
of the upstream bi-infinite spacetime. -/

namespace W51.Gap16Packed.Spacetime

def rows : Nat → Nat
  | 0 => 1
  | t+1 => ((rows t <<< 2) ^^^ ((rows t <<< 1) ||| rows t))

private theorem exterior (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0))
    (update : ∀ t x, s (t+1) x = xor (s t (x-1)) (s t x || s t (x+1))) :
    ∀ (t : Nat) (x : Int), x < -(t : Int) → s t x=false := by
  intro t
  induction t with
  | zero =>
    intro x hx
    rw [start]
    simp [show x≠0 by omega]
  | succ t ih =>
    intro x hx
    rw [update,ih (x-1) (by omega),ih x (by omega),ih (x+1) (by omega)]
    rfl

/-- Physical correctness for every western-edge coordinate and every time. -/
theorem physical (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0))
    (update : ∀ t x, s (t+1) x = xor (s t (x-1)) (s t x || s t (x+1))) :
    ∀ t j, (rows t).testBit j=s t ((j:Int)-(t:Int)) := by
  intro t
  induction t with
  | zero =>
    intro j
    cases j with
    | zero => simp [rows,start]
    | succ j =>
      have bit : (1:Nat).testBit (j+1)=false := by
        rw [Nat.testBit_succ]
        exact Nat.zero_testBit j
      change (1:Nat).testBit (j+1) = s 0 ((j+1:Nat):Int)
      rw [bit,start]
      exact (decide_eq_false (show ((j+1:Nat):Int)≠0 by omega)).symm
  | succ t ih =>
    intro j
    have earlier (k : Nat) :
        (decide (k≤j) && (rows t).testBit (j-k)) =
          s t ((j:Int)-(t:Int)-(k:Int)) := by
      by_cases bound : k≤j
      · rw [decide_eq_true bound,Bool.true_and,ih]
        exact congrArg (s t) (by omega)
      · rw [decide_eq_false bound,Bool.false_and]
        exact (exterior s start update t _ (by omega)).symm
    change (((rows t <<< 2) ^^^ ((rows t <<< 1) ||| rows t))).testBit j =
      s (t+1) ((j:Int)-((t+1:Nat):Int))
    rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
      earlier 2,earlier 1,ih j,update]
    rw [show (j:Int)-((t+1:Nat):Int)-1=(j:Int)-(t:Int)-2 by omega,
      show (j:Int)-((t+1:Nat):Int)+1=(j:Int)-(t:Int) by omega,
      show (j:Int)-((t+1:Nat):Int)=(j:Int)-(t:Int)-1 by omega]
    rfl

/-- A finite calculation identifies the least simultaneous diagonal return
obstruction in the infinite physical spacetime. -/
theorem physical_cutoff (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0))
    (update : ∀ t x, s (t+1) x = xor (s t (x-1)) (s t x || s t (x+1)))
    (p R U : Nat) (positive : 0<p) (ok : verifies p R U=true) (r : Nat) :
    (∃ t, ∀ j≤r, s t ((j:Int)-(t:Int))=s (t+p) ((j:Int)-((t+p:Nat):Int))) ↔ r<R := by
  simpa only [physical s start update] using
    exact_word_cutoff p R U positive ok rows rfl (fun _ => rfl) r

#print axioms physical
#print axioms physical_cutoff
end W51.Gap16Packed.Spacetime
