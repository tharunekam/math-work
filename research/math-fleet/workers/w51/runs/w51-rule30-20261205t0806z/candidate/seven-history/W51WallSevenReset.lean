import W51WallBlockComposition

/-! A 26-bit terminal word resets seven inverse layers to the same
gate. Its unavoidable seven-bit output prefix is the seven-bit input
prefix of the block, so this saves two cells per group of seven.
No optimality claim at depth seven is required. -/
namespace W51.WallSevenReset

open W51.WallCascade W51.WallFiveReset W51.WallBlockComposition

private def g : Pair := (true,false)
private def p := [false,true,false,true,false,true,false]
private def q := [false,false,false,false,false,false,true,false,false,true,true,false,false,false,true,false,true,false,true]
private def known := [g,g,g,g,g,g,g]

def allStacks : Nat → List (List Pair)
  | 0 => [[]]
  | n+1 => (allStacks n).flatMap fun s =>
    [(false,false)::s,(false,true)::s,(true,false)::s,(true,true)::s]

private theorem every (n : Nat) (s : List Pair) (size : s.length=n) : s∈allStacks n := by
  induction n generalizing s with
  | zero => cases s <;> simp_all [allStacks]
  | succ n ih =>
    cases s with
    | nil => contradiction
    | cons u us =>
      rcases u with ⟨a,b⟩
      apply List.mem_flatMap.mpr
      have len : us.length+1=n+1 := size
      refine ⟨us,ih us (by omega),?_⟩
      cases a <;> cases b <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : (allStacks 7).all (fun s => decide (run (p++q) s=known))=true := by decide +kernel

private theorem normal (s : List Pair) (size : s.length=7) : run (p++q) s=known :=
  of_decide_eq_true (List.all_eq_true.mp checked s (every 7 s size))

private theorem align (xs : List Bool) : signal known (encode known (p++xs))=p++xs := by
  let y0 := p++xs
  let y1 := wire g y0
  let y2 := wire g y1
  let y3 := wire g y2
  let y4 := wire g y3
  let y5 := wire g y4
  let y6 := wire g y5
  change emit (emit (emit (emit (emit (emit (emit (wire g y6) g) g) g) g) g) g) g=y0
  rw [wire_sends g y6 (by rfl),wire_sends g y5 (by rfl),wire_sends g y4 (by rfl),
    wire_sends g y3 (by rfl),wire_sends g y2 (by rfl),wire_sends g y1 (by rfl),wire_sends g y0 (by rfl)]

def powers (n : Nat) := chain (p++q) known n

theorem power_length (n : Nat) : (powers n).length=26*n := chain_length _ _ _

theorem power_closes (n : Nat) (a b : List Pair) (ha : a.length=7*n) (hb : b.length=7*n) :
    run (powers n) a=run (powers n) b := chain_closes 7 p q known normal align n a b ha hb

private def four := [false,true,false,true]
private theorem four_gate : ∀ s : Pair, headRun four s=g := by decide +kernel

def extend (m : Nat) : Nat → List Bool
  | 0 => powers m
  | n+1 => four++wire g (extend m n)

private theorem starts (m r : Nat) : (extend m r).headD false=false := by
  cases r with
  | zero => cases m <;> rfl
  | succ r => rfl

theorem extend_length (m r : Nat) : (extend m r).length=26*m+4*r := by
  induction r with
  | zero => exact power_length m
  | succ r ih =>
    have len : (wire g (extend m r)).length=(extend m r).length := encoded_length [g] _
    rw [extend,List.length_append,len,ih,show four.length=4 by rfl]
    omega

private theorem next (m r : Nat) (s : Pair) (ss : List Pair) :
    run (extend m (r+1)) (s::ss)=headRun (wire g (extend m r)) g::run (extend m r) (run (emit four s) ss) := by
  rw [extend,append_run,peel,four_gate,peel,wire_sends g (extend m r) (starts m r)]

theorem extend_closes (m r : Nat) (a b : List Pair) (ha : a.length=7*m+r) (hb : b.length=7*m+r) :
    run (extend m r) a=run (extend m r) b := by
  induction r generalizing a b with
  | zero => exact power_closes m a b ha hb
  | succ r ih =>
    cases a with
    | nil => simp at ha
    | cons x a =>
      cases b with
      | nil => simp at hb
      | cons y b =>
        rw [next,next]
        apply congrArg (List.cons _)
        apply ih
        · rw [run_length]
          change a.length+1=7*m+(r+1) at ha
          omega
        · rw [run_length]
          change b.length+1=7*m+(r+1) at hb
          omega

def efficient (k : Nat) := extend (k/7) (k%7)

theorem length (k : Nat) : (efficient k).length=4*k-2*(k/7) := by
  rw [efficient,extend_length]
  omega

theorem closes (k : Nat) (a b : List Pair) (ha : a.length=k) (hb : b.length=k) :
    run (efficient k) a=run (efficient k) b := by
  apply extend_closes <;> omega

#print axioms power_length
#print axioms power_closes
#print axioms length
#print axioms closes
end W51.WallSevenReset
