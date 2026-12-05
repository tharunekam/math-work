import Init

namespace Rule30SevenWedge

def rule (l c r : Bool) : Bool := xor l (c || r)

theorem invert (l c r : Bool) : xor (rule l c r) (c || r) = l := by
  cases l <;> cases c <;> cases r <;> rfl

def states : Array Nat := #[4590,14168,11346,10611,14730,1406,16193,8351,3984,2071,3036,11889,14469,695,7148,13897,9353,1165,1739,9642,5502]
def step (s : Nat) := if s=20 then 6 else s+1

def advance (s : Nat) : Nat → Nat
  | 0 => s
  | k+1 => step (advance s k)

def slot := advance 0

theorem advance_add (s m k : Nat) : advance s (m+k) = advance (advance s m) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg step ih

theorem slot_lt (m : Nat) : slot m < 21 := by
  induction m with
  | zero => decide
  | succ m ih =>
    change step (slot m)<21
    unfold step
    split <;> omega

def low (s t : Nat) : Bool := ((states.getD s 0)%128).testBit t
def high (s t : Nat) : Bool := ((states.getD s 0)/128).testBit t
def first (d t : Nat) : Bool := low (slot d) (t%7)
def second (d t : Nat) : Bool := high (slot d) (t%7)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem finite_transition : ∀ s : Fin 21, ∀ t : Fin 7,
    low (step s.val) t.val =
      xor (low s.val ((t.val+1)%7)) (low s.val t.val || high s.val t.val) ∧
    high (step s.val) t.val = low s.val t.val := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem finite_black : ∀ s : Fin 21, ∀ t : Fin 7, ∃ k : Fin 7,
    low (advance s.val k.val) t.val = true := by decide

theorem transition (d t : Nat) :
    first (d+1) t = xor (first d (t+1)) (first d t || second d t) ∧
    second (d+1) t = first d t := by
  have e := finite_transition ⟨slot d,slot_lt d⟩ ⟨t%7,Nat.mod_lt _ (by decide)⟩
  have h : (t+1)%7 = (t%7+1)%7 := by omega
  have hs : slot (d+1) = step (slot d) := rfl
  simpa only [first,second,hs,h] using e

theorem black_within (d t : Nat) : ∃ k : Fin 7, first (d+k.val) t = true := by
  obtain ⟨k,h⟩ := finite_black ⟨slot d,slot_lt d⟩ ⟨t%7,Nat.mod_lt _ (by decide)⟩
  refine ⟨k,?_⟩
  simpa only [first,slot,advance_add] using h

theorem white_left (x : Nat → Int → Bool)
    (update : ∀ t i, x (t+1) i = rule (x t (i-1)) (x t i) (x t (i+1)))
    (initial : ∀ i : Int, i<0 → x 0 i = false)
    (t : Nat) (i : Int) (hi : i < -(t:Int)) : x t i = false := by
  induction t generalizing i with
  | zero => exact initial i (by omega)
  | succ t ih =>
    rw [update, ih (i-1) (by omega), ih i (by omega), ih (i+1) (by omega)]
    rfl

theorem forced_pair (x : Nat → Int → Bool)
    (update : ∀ t i, x (t+1) i = rule (x t (i-1)) (x t i) (x t (i+1)))
    (a phase length : Nat)
    (observed : ∀ k < length, x (a+k) 0 = first 0 (phase+k) ∧
                             x (a+k) 1 = second 0 (phase+k))
    (d k : Nat) (hdk : d+k < length) :
    x (a+k) (-(d:Int)) = first d (phase+k) ∧
    x (a+k) (1-(d:Int)) = second d (phase+k) := by
  induction d generalizing k with
  | zero => simpa using observed k (by omega)
  | succ d ih =>
    have cur := ih k (by omega)
    have nxt := ih (k+1) (by omega)
    have e := update (a+k) (-(d:Int))
    have inv := invert (x (a+k) (-(d:Int)-1)) (x (a+k) (-(d:Int))) (x (a+k) (-(d:Int)+1))
    rw [←e] at inv
    have aeq : a+k+1=a+(k+1) := by omega
    have ieq : -(d:Int)+1=1-(d:Int) := by omega
    rw [aeq,nxt.1,cur.1,ieq,cur.2] at inv
    have law := transition d (phase+k)
    have peq : phase+(k+1) = phase+k+1 := by omega
    rw [peq] at inv
    constructor
    · rw [show -((d+1:Nat):Int) = -(d:Int)-1 by omega, law.1]
      exact inv.symm
    · rw [show 1-((d+1:Nat):Int) = -(d:Int) by omega, law.2]
      exact cur.1

/-- Any orbit initially white on the negative half-line, including the single black seed,
can match the prescribed seven-periodic pair for at most a+7 rows starting at time a. -/
theorem duration_le (x : Nat → Int → Bool)
    (update : ∀ t i, x (t+1) i = rule (x t (i-1)) (x t i) (x t (i+1)))
    (initial : ∀ i : Int, i<0 → x 0 i = false)
    (a phase length : Nat)
    (observed : ∀ k < length, x (a+k) 0 = first 0 (phase+k) ∧
                             x (a+k) 1 = second 0 (phase+k)) :
    length ≤ a+7 := by
  by_cases h : length ≤ a+7
  · exact h
  apply False.elim
  obtain ⟨k,hk⟩ := black_within (a+1) phase
  have hlen : (a+1+k.val)+0 < length := by omega
  have force := (forced_pair x update a phase length observed (a+1+k.val) 0 hlen).1
  simp only [Nat.add_zero] at force
  have clear := white_left x update initial a (-(↑(a+1+k.val):Int)) (by omega)
  rw [hk] at force
  rw [clear] at force
  contradiction

theorem words : (states.getD (slot 0) 0)%128 = 110 ∧ (states.getD (slot 0) 0)/128 = 35 := by decide

end Rule30SevenWedge
#print axioms Rule30SevenWedge.finite_transition
#print axioms Rule30SevenWedge.finite_black
#print axioms Rule30SevenWedge.forced_pair
#print axioms Rule30SevenWedge.duration_le
#print axioms Rule30SevenWedge.words
