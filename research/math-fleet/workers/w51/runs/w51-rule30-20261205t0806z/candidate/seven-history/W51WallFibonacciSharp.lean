import W51WallControlledRows

/-! The branch-count bound is sharp for all horizons. Alternating
interior bits realize the full Fibonacci branching tree. Nevertheless
all final rows from the same extremizing start agree above bit zero. -/
namespace W51.WallFibonacciSharp

open W51.ForcedPacked W51.WallControlledRows

def Striped (x h : Nat) := ∀ j, 0<j → j≤h → x.testBit j=decide (j%2=1)

private theorem higher (b : Bool) (x j : Nat) :
    (tick b x).testBit (j+1)=xor (x.testBit (j+2)) (x.testBit (j+1) || x.testBit j) :=
  (physical (fun _ => b) x).2 0 j

theorem shrinks (b : Bool) (x h : Nat) (stripe : Striped x (h+1)) : Striped (tick b x) h := by
  intro j pos inRange
  cases j with
  | zero => omega
  | succ j =>
    rw [higher,stripe (j+2) (by omega) (by omega),stripe (j+1) (by omega) (by omega)]
    by_cases odd : (j+1)%2=1
    · rw [decide_eq_true odd,decide_eq_false (show (j+2)%2≠1 by omega)] <;> rfl
    · have prior : j%2=1 := by omega
      rw [decide_eq_false odd,decide_eq_true (show (j+2)%2=1 by omega),
        stripe j (by omega) (by omega),decide_eq_true prior] <;> rfl

theorem saturated (k x : Nat) (stripe : Striped x k) :
    (reach k x).length=(if x.testBit 0 then (capacity k).2 else (capacity k).1) := by
  induction k generalizing x with
  | zero => cases h : x.testBit 0 <;> rfl
  | succ k ih =>
    have one : x.testBit 1=true := stripe 1 (by decide) (by omega)
    have next (b : Bool) := ih (tick b x) (shrinks b x k stripe)
    cases h : x.testBit 0 with
    | false =>
      have left : (tick false x).testBit 0=true := by rw [edge,one,h] <;> rfl
      have right : (tick true x).testBit 0=false := by rw [edge,one,h] <;> rfl
      simp only [reach,h,Bool.false_eq_true,if_false,List.length_append,capacity,
        next false,next true,left,right,if_true]
      exact Nat.add_comm _ _
    | true =>
      have off : (tick false x).testBit 0=false := by rw [edge,one,h] <;> rfl
      simp only [reach,h,if_true,next false,off,Bool.false_eq_true,if_false,capacity]

def initial (k : Nat) := W51.SevenHistory.pack (fun j => decide (j%2=1)) (k+1) 0

theorem initial_bits (k j : Nat) (low : j≤k) : (initial k).testBit j=decide (j%2=1) := by
  simpa only [initial,Nat.zero_add] using W51.SevenHistory.packed_value (fun i => decide (i%2=1)) (k+1) 0 j (by omega)

theorem maximum (k : Nat) : (reach k (initial k)).length=(capacity k).1 ∧
    ∀ x, (reach k x).length≤(capacity k).1 := by
  have exactSize := saturated k (initial k) (fun j _ small => initial_bits k j small)
  rw [initial_bits k 0 (by omega)] at exactSize
  refine ⟨exactSize,fun x => ?_⟩
  have cmp : (capacity k).2≤(capacity k).1 := by
    cases k with
    | zero => decide
    | succ k => change (capacity k).1≤(capacity k).1+(capacity k).2; omega
  have lim := W51.WallControlledRows.bound x k
  cases h : x.testBit 0 with
  | false => simpa only [h,Bool.false_eq_true,if_false] using lim
  | true => exact Nat.le_trans (by simpa only [h,if_true] using lim) cmp

private theorem common_step (a b : Bool) (x y : Nat) (one : x.testBit 1=true)
    (same : ∀ j, x.testBit (j+1)=y.testBit (j+1)) :
    ∀ j, (tick a x).testBit (j+1)=(tick b y).testBit (j+1) := by
  intro j
  rw [higher,higher,same (j+1),same j]
  cases j with
  | zero => rw [←same 0,one] <;> rfl
  | succ j => rw [same j]

theorem common_tail (k x y : Nat) (a b : Nat → Bool) (stripe : Striped x k)
    (same : ∀ j, x.testBit (j+1)=y.testBit (j+1)) :
    ∀ j, (rows a x k).testBit (j+1)=(rows b y k).testBit (j+1) := by
  induction k generalizing x y a b with
  | zero => exact same
  | succ k ih =>
    rw [shift a,shift b]
    exact ih _ _ _ _ (shrinks _ _ _ stripe)
      (common_step _ _ _ _ (stripe 1 (by decide) (by omega)) same)

theorem stripe_at (x : Nat) (a : Nat → Bool) (t h : Nat) (seed : Striped x (t+h)) :
    Striped (rows a x t) h := by
  induction t generalizing x a with
  | zero => simpa only [rows,Nat.zero_add] using seed
  | succ t ih =>
    rw [shift]
    apply ih
    apply shrinks
    rwa [show t+h+1=(t+1)+h by omega]

theorem gate_words (x k : Nat) (stripe : Striped x k) (z : Nat → Bool) :
    (∃ a, ∀ t, t≤k → (rows a x t).testBit 0=z t) ↔
      x.testBit 0=z 0 ∧ ∀ t, t<k → z t=true → z (t+1)=false := by
  have one (a : Nat → Bool) (t : Nat) (early : t<k) : (rows a x t).testBit 1=true := by
    apply stripe_at x a t (k-t) (by rwa [show t+(k-t)=k by omega]) 1 (by decide) (by omega)
  constructor
  · rintro ⟨a,path⟩
    refine ⟨path 0 (by omega),fun t early on => ?_⟩
    have later := path (t+1) (by omega)
    rw [rows,edge,one a t early,path t (by omega),on] at later
    exact later.symm
  · rintro ⟨start,legal⟩
    let a := fun t => !z (t+1)
    refine ⟨a,fun t upto => ?_⟩
    induction t with
    | zero => exact start
    | succ t ih =>
      rw [rows,edge,one a t (by omega),ih (by omega)]
      change xor true (z t || !z (t+1))=z (t+1)
      cases h : z t with
      | false => cases z (t+1) <;> rfl
      | true => rw [legal t (by omega) h] <;> rfl

theorem two_endpoints (k : Nat) :
    ∃ base, ∀ a : Nat → Bool, rows a (initial k) k=2*base ∨ rows a (initial k) k=2*base+1 := by
  let z := rows (fun _ => false) (initial k) k
  refine ⟨z/2,fun a => ?_⟩
  have away := common_tail k (initial k) (initial k) a (fun _ => false)
    (fun j _ h => initial_bits k j h) (fun _ => rfl)
  have shared : rows a (initial k) k/2=z/2 := by
    apply Nat.eq_of_testBit_eq
    intro j
    simpa only [Nat.testBit_succ] using away j
  omega

#print axioms shrinks
#print axioms saturated
#print axioms maximum
#print axioms common_tail
#print axioms gate_words
#print axioms two_endpoints
end W51.WallFibonacciSharp
