import W51CanonicalComb

namespace W51.CanonicalComb

open W51.Rule30Line

def gateA (t : Nat) := ether t (t:Int)
def gateB (t : Nat) := ether t ((t:Int)+1)

def sample (t s : Nat) (i : Int) :=
  if i = -2 then gateB t else if i = -1 then gateA t else s.testBit i.toNat

private theorem sample_nat (t s j : Nat) : sample t s j=s.testBit j := by
  simp only [sample,if_neg (show (j:Int)≠ -2 by omega),if_neg (show (j:Int)≠ -1 by omega)]

private theorem sample_m1 (t s : Nat) : sample t s (-1)=gateA t := rfl
private theorem sample_m2 (t s : Nat) : sample t s (-2)=gateB t := rfl

def push (s : Nat) (v : Bool) := (s <<< 1) ||| v.toNat

private theorem push_zero (s : Nat) (v : Bool) : (push s v).testBit 0 = v := by
  cases v <;> simp [push,Nat.testBit_shiftLeft]

private theorem push_succ (s : Nat) (v : Bool) (j : Nat) : (push s v).testBit (j+1) = s.testBit j := by
  have zero : v.toNat.testBit (j+1)=false := by
    cases v <;> simp [Nat.testBit_succ]
  simp [push,Nat.testBit_shiftLeft,zero]

private theorem xor_rule (a b c : Bool) : (a ^^ (b || c)) = rule a b c := by
  cases a <;> cases b <;> cases c <;> rfl

def move (t s : Nat) : Nat :=
  let p := push s (gateA t)
  (s ^^^ (p ||| push p (gateB t))) % (2^19)

private theorem move_bit (t s j : Nat) (small : j<19) :
    (move t s).testBit j = rule (sample t s j) (sample t s ((j:Int)-1)) (sample t s ((j:Int)-2)) := by
  have one : (push s (gateA t)).testBit j = sample t s ((j:Int)-1) := by
    cases j with
    | zero => exact push_zero s (gateA t)
    | succ j =>
      rw [show ((j+1:Nat):Int)-1=(j:Int) by omega,sample_nat,push_succ]
  have two : (push (push s (gateA t)) (gateB t)).testBit j = sample t s ((j:Int)-2) := by
    cases j with
    | zero => exact push_zero _ _
    | succ j =>
      cases j with
      | zero => exact (push_succ _ _ 0).trans (push_zero _ _)
      | succ j =>
        rw [show ((j+1+1:Nat):Int)-2=(j:Int) by omega,sample_nat,push_succ,push_succ]
  simp only [move,Nat.testBit_mod_two_pow,decide_eq_true small,Bool.true_and,
    Nat.testBit_xor,Nat.testBit_or,one,two,sample_nat,xor_rule]

def moving : Nat → Nat
  | 0 => 0
  | t+1 => move t (moving t)

def forward (t s : Nat) : Nat → Nat
  | 0 => s
  | n+1 => move (t+n) (forward t s n)

theorem moving_add (t n : Nat) : moving (t+n)=forward t (moving t) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,moving,forward,ih]

private theorem gate_congr (a b : Nat) (eq4 : a%4=b%4) (eq7 : a%7=b%7) :
    gateA a=gateA b ∧ gateB a=gateB b := by
  constructor
  · simp only [gateA,ether,eq4,show (a:Int)%7=(b:Int)%7 by omega]
  · simp only [gateB,ether,eq4,show ((a:Int)+1)%7=((b:Int)+1)%7 by omega]

theorem forward_congr (a b s n : Nat) (eq4 : a%4=b%4) (eq7 : a%7=b%7) :
    forward a s n=forward b s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨l,r⟩ := gate_congr (a+n) (b+n) (by omega) (by omega)
    simp only [forward,ih,move,l,r]

private theorem gates (q t : Nat) :
    model t (((7*q:Nat):Int)-t-1) = gateA t ∧
    model t (((7*q:Nat):Int)-t-2) = gateB t := by
  constructor
  · simp only [model,gateA,ether,show (-(((7*q:Nat):Int)-t-1)-1)%7=(t:Int)%7 by omega]
  · simp only [model,gateB,ether,show (-(((7*q:Nat):Int)-t-2)-1)%7=((t:Int)+1)%7 by omega]

/-- In the frame that starts at the first omitted spike and moves toward
the wall, the 19-cell state is independent of the number of spikes until impact. -/
theorem tracked (u : Nat → Nat → Bool) (law : Law u) (q : Nat)
    (init : ∀ j, u 0 j=seed q j) (t : Nat) (le : t≤7*q) (j : Nat) (small : j<19) :
    extend u t (((7*q:Nat):Int)-t+j) = (moving t).testBit j := by
  induction t generalizing j with
  | zero =>
    have co : ((7*q:Nat):Int)-(0:Nat)+(j:Int) = ((7*q+j:Nat):Int) := by omega
    rw [co,extend_nat,init,seed,decide_eq_false (by omega),moving]
    simp
  | succ t ih =>
    let edge : Int := ((7*q:Nat):Int)-(t:Int)
    have pre (k : Int) (h : -2≤k) (hi : k<19) : extend u t (edge+k)=sample t (moving t) k := by
      by_cases neg : k<0
      · have a : k = -2 ∨ k = -1 := by omega
        have same := before u law (7*q) (fun j hj => (init j).trans (seed_prefix q j hj))
          t (edge+k) (by dsimp [edge];omega)
        rcases a with e | e <;> subst k
        · exact same.trans (gates q t).2
        · exact same.trans (gates q t).1
      · have k' : (k.toNat:Int)=k := by omega
        have p := ih (by omega) k.toNat (by omega)
        have val : extend u t (edge+k)=(moving t).testBit k.toNat := by
          simpa only [edge,k'] using p
        simpa only [sample,if_neg (show k≠ -2 by omega),if_neg (show k≠ -1 by omega)] using val
    let z := edge-1+(j:Int)
    change extend u (t+1) _ = (move t (moving t)).testBit j
    rw [show ((7*q:Nat):Int)-(t+1:Nat)+(j:Int)=z by dsimp [edge,z];omega,
      extend_rule u law t z (by dsimp [edge,z];omega),move_bit t (moving t) j small]
    rw [show z+1=edge+(j:Int) by dsimp [z];omega,
      show z-1=edge+((j:Int)-2) by dsimp [z];omega,
      show z=edge+((j:Int)-1) by dsimp [z];omega,
      pre (j:Int) (by omega) (by omega),pre ((j:Int)-1) (by omega) (by omega),
      pre ((j:Int)-2) (by omega) (by omega)]

theorem joined (u : Nat → Nat → Bool) (law : Law u) (q : Nat)
    (init : ∀ j, u 0 j=seed q j) (j : Nat) (small : j<19) :
    u (7*q) j = (moving (7*q)).testBit j := by
  simpa only [Int.sub_self,Int.zero_add,extend_nat] using tracked u law q init (7*q) (Nat.le_refl _) j small

def afterStep (s : Nat) (wall : Bool) := (s >>> 1) ^^^ (s ||| push s wall)

def after (t s : Nat) : Nat → Nat
  | 0 => s
  | n+1 => afterStep (after t s n) (clock (t+n))

private theorem after_zero (s : Nat) (a : Bool) :
    (afterStep s a).testBit 0 = rule (s.testBit 1) (s.testBit 0) a := by
  simp only [afterStep,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,push_zero,xor_rule]

private theorem after_succ (s j : Nat) (a : Bool) :
    (afterStep s a).testBit (j+1) = rule (s.testBit (j+2)) (s.testBit (j+1)) (s.testBit j) := by
  simp only [afterStep,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,push_succ,
    show 1+(j+1)=j+2 by omega,xor_rule]

theorem after_congr (a b s n : Nat) (eq2 : a%2=b%2) : after a s n=after b s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [after,ih,clock,show (a+n)%2=(b+n)%2 by omega]

theorem after_sound (u : Nat → Nat → Bool) (law : Law u) (D s : Nat)
    (fit : ∀ j < 19, u D j=s.testBit j) (n j : Nat) (small : n+j<19) :
    u (D+n) j=(after D s n).testBit j := by
  induction n generalizing j with
  | zero => exact fit j (by omega)
  | succ n ih =>
    rw [Nat.add_succ,after]
    cases j with
    | zero => rw [law.1,after_zero,ih 0 (by omega),ih 1 (by omega)]
    | succ j => rw [law.2,after_succ,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]

#print axioms tracked
#print axioms joined
#print axioms after_sound
end W51.CanonicalComb
