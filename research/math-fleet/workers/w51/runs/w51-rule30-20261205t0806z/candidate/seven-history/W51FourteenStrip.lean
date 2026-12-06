import W51ResetPathExact

/-! A fourteen-cell eastern strip with unrestricted exterior input.
Capping a black run at 47 may discard the preceding row. Every real
ending state is still among the images of the last 47 black ticks. -/
namespace W51.FourteenStrip
open W51.SevenHistory W51.ResetPathExact

def tick (center outside : Bool) (x : Nat) : Nat :=
  (((x <<< 1) ||| center.toNat) ^^^
    (x ||| (((x >>> 1)%2^13) ||| (outside.toNat <<< 13))))%2^14

private theorem near_bit : ∀ b : Bool, ∀ i : Fin 14,
    b.toNat.testBit i.val=(if i.val=0 then b else false) := by decide +kernel
private theorem far_bit : ∀ b : Bool, ∀ i : Fin 14,
    (b.toNat <<< 13).testBit i.val=(if i.val=13 then b else false) := by decide +kernel

theorem tick_bit (center outside : Bool) (x j : Nat) (inside : j<14) :
    (tick center outside x).testBit j=
      xor (if j=0 then center else x.testBit (j-1))
        (x.testBit j || (if j=13 then outside else x.testBit (j+1))) := by
  have first := near_bit center ⟨j,inside⟩
  have last := far_bit outside ⟨j,inside⟩
  change center.toNat.testBit j=(if j=0 then center else false) at first
  change (outside.toNat <<< 13).testBit j=(if j=13 then outside else false) at last
  rw [tick,Nat.testBit_mod_two_pow,decide_eq_true inside,Bool.true_and,Nat.testBit_xor,
    Nat.testBit_or,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,first,last]
  by_cases zero : j=0
  · subst j
    simp
  by_cases end_ : j=13
  · subst j
    simp
  have pos : 1≤j := by omega
  have small : j<13 := by omega
  simp [zero,end_,pos,small,Nat.add_comm]

def row (s : Nat → Int → Bool) (t : Nat) : Nat :=
  pack (fun j => s t ((j+1 : Nat) : Int)) 14 0

theorem row_bit (s : Nat → Int → Bool) (t j : Nat) (inside : j<14) :
    (row s t).testBit j=s t ((j+1 : Nat) : Int) := by
  simpa only [row,Nat.zero_add] using
    packed_value (fun i => s t ((i+1 : Nat) : Int)) 14 0 j inside

theorem row_bound (s : Nat → Int → Bool) (t : Nat) : row s t<2^14 :=
  packed_bound _ _ _

theorem row_step (s : Nat → Int → Bool) (update : Evolves s) (t : Nat) :
    row s (t+1)=tick (s t 0) (s t 15) (row s t) := by
  have same : Agree 14 (row s (t+1)) (tick (s t 0) (s t 15) (row s t)) := by
    intro j inside
    rw [row_bit _ _ _ inside,tick_bit _ _ _ _ inside,update,row_bit _ _ _ inside]
    congr 1
    · by_cases zero : j=0
      · subst j
        rfl
      · rw [if_neg zero,row_bit _ _ _ (by omega)]
        congr 1 <;> omega
    · congr 1
      by_cases edge : j=13
      · subst j
        rfl
      · rw [if_neg edge,row_bit _ _ _ (by omega)]
        congr 1 <;> omega
  have eq := mod_of_agree same
  have small : tick (s t 0) (s t 15) (row s t)<2^14 := Nat.mod_lt _ (by decide)
  rwa [Nat.mod_eq_of_lt (row_bound s _),Nat.mod_eq_of_lt small] at eq

abbrev Rows := Nat → Prop

def image (A : Rows) (center : Bool) (y : Nat) : Prop :=
  ∃ x outside, A x ∧ y=tick center outside x

def black (A : Rows) : Nat → Rows
  | 0 => A
  | k+1 => image (black A k) true

def initial : Rows := fun x => x<2^14

def capped (A : Rows) (gap : Nat) : Rows :=
  if 47≤gap then black initial 47 else black A gap

def nextWhite (A : Rows) (gap : Nat) : Rows := capped (image A false) gap

theorem black_image (s : Nat → Int → Bool) (update : Evolves s) (a n : Nat)
    (A : Rows) (start : A (row s a)) (color : ∀ j, j<n → s (a+j) 0=true) :
    black A n (row s (a+n)) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    refine ⟨row s (a+n),s (a+n) 15,ih (fun j hj => color j (by omega)),?_⟩
    rw [show a+(n+1)=a+n+1 by omega,row_step s update (a+n),color n (by omega)]

theorem capped_image (s : Nat → Int → Bool) (update : Evolves s) (a n : Nat)
    (A : Rows) (start : A (row s a)) (color : ∀ j, j<n → s (a+j) 0=true) :
    capped A n (row s (a+n)) := by
  by_cases long : 47≤n
  · rw [capped,if_pos long]
    have tail := black_image s update (a+n-47) 47 initial (row_bound _ _)
      (fun j hj => by
        rw [show a+n-47+j=a+(n-47+j) by omega]
        exact color _ (by omega))
    rwa [show a+n-47+47=a+n by omega] at tail
  · rw [capped,if_neg long]
    exact black_image s update a n A start color

theorem next_white_image (s : Nat → Int → Bool) (update : Evolves s) (a gap : Nat)
    (A : Rows) (start : A (row s a)) (white : s a 0=false)
    (dark : ∀ j, j<gap → s (a+1+j) 0=true) :
    nextWhite A gap (row s (a+1+gap)) := by
  apply capped_image s update (a+1) gap (image A false) _ dark
  exact ⟨row s a,s a 15,start,by rw [row_step s update a,white]⟩

theorem east_value (s : Nat → Int → Bool) (t : Nat) (A : Rows) (bit : Bool)
    (known : ∀ x, A x → x.testBit 0=bit) (inside : A (row s t)) : s t 1=bit := by
  have eq := known _ inside
  rwa [row_bit _ _ _ (by decide)] at eq

#print axioms tick_bit
#print axioms row_step
#print axioms black_image
#print axioms capped_image
#print axioms next_white_image
#print axioms east_value
end W51.FourteenStrip
