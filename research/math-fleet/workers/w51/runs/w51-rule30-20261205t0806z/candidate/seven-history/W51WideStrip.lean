import W51StripTemplates

/-! An arbitrary positive-width eastern strip. The parameter n counts
cells after the first one, so the strip has width n+1. The far side
takes the actual exterior bit, which may vary freely at every step. -/
namespace W51.WideStrip
open W51.SevenHistory W51.ResetPathExact W51.StripTemplates

def next (n : Nat) (center outside : Bool) (x : Nat) : Nat :=
  (((x <<< 1) ||| center.toNat) ^^^
    (x ||| (((x >>> 1)%2^n) ||| (outside.toNat <<< n))))%2^(n+1)

private theorem bool_bit (b : Bool) (j : Nat) :
    b.toNat.testBit j=if j=0 then b else false := by
  cases b <;> cases j <;> simp [Nat.testBit_succ]

private theorem left_bit (x j : Nat) (center : Bool) :
    ((x <<< 1) ||| center.toNat).testBit j=if j=0 then center else x.testBit (j-1) := by
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,bool_bit]
  cases j <;> simp

private theorem right_bit (x n j : Nat) (outside : Bool) (bound : j<n+1) :
    (((x >>> 1)%2^n) ||| (outside.toNat <<< n)).testBit j=
      if j=n then outside else x.testBit (j+1) := by
  rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,bool_bit]
  by_cases eq : j=n
  · subst j; simp
  · have low : j<n := by omega
    have below : ¬n≤j := by omega
    simp [eq,low,below,Nat.add_comm]

theorem next_bit (n : Nat) (center outside : Bool) (x j : Nat) (inside : j<n+1) :
    (next n center outside x).testBit j=
      xor (if j=0 then center else x.testBit (j-1))
        (x.testBit j || if j=n then outside else x.testBit (j+1)) := by
  rw [next,Nat.testBit_mod_two_pow,decide_eq_true inside,Bool.true_and,Nat.testBit_xor,
    left_bit,Nat.testBit_or,right_bit _ _ _ _ inside]

def row (n : Nat) (s : Nat → Int → Bool) (t : Nat) : Nat :=
  pack (fun j => s t ((j+1 : Nat) : Int)) (n+1) 0

theorem row_bit (n : Nat) (s : Nat → Int → Bool) (t j : Nat) (inside : j<n+1) :
    (row n s t).testBit j=s t ((j+1 : Nat) : Int) := by
  simpa only [row,Nat.zero_add] using
    packed_value (fun i => s t ((i+1 : Nat) : Int)) (n+1) 0 j inside

theorem row_size (n : Nat) (s : Nat → Int → Bool) (t : Nat) : row n s t<2^(n+1) :=
  packed_bound _ _ _

theorem actual_step (n : Nat) (s : Nat → Int → Bool) (update : Evolves s) (t : Nat) :
    row n s (t+1)=next n (s t 0) (s t ((n+2 : Nat) : Int)) (row n s t) := by
  have same : Agree (n+1) (row n s (t+1)) (next n (s t 0) (s t ((n+2 : Nat) : Int)) (row n s t)) := by
    intro j inside
    rw [row_bit _ _ _ _ inside,next_bit _ _ _ _ _ inside,update,row_bit _ _ _ _ inside]
    congr 1
    · by_cases zero : j=0
      · subst j; rfl
      · rw [if_neg zero,row_bit _ _ _ _ (by omega)]
        congr 1 <;> omega
    · congr 1
      by_cases edge : j=n
      · subst j
        rw [if_pos rfl] <;> congr 1 <;> omega
      · rw [if_neg edge,row_bit _ _ _ _ (by omega)]
        congr 1 <;> omega
  have eq := mod_of_agree same
  have small : next n (s t 0) (s t ((n+2 : Nat) : Int)) (row n s t)<2^(n+1) :=
    Nat.mod_lt _ (Nat.pow_pos (by decide) _)
  rwa [Nat.mod_eq_of_lt (row_size _ _ _),Nat.mod_eq_of_lt small] at eq

def full (n : Nat) : Code := ⟨2^(n+1),id⟩
def linked (n : Nat) (A B : Code) (color : Bool) : Prop :=
  ∀ x, member A x → ∀ exterior, member B (next n color exterior x)

inductive Walk (n : Nat) : Code → List Bool → Code → Prop where
  | nil (A : Code) : Walk n A [] A
  | cons {A B C : Code} {b : Bool} {cs : List Bool} :
    linked n A B b → Walk n B cs C → Walk n A (b::cs) C

theorem physical {n : Nat} {A B : Code} {cs : List Bool} (path : Walk n A cs B)
    (s : Nat → Int → Bool) (update : Evolves s) (t : Nat)
    (initial : member A (row n s t)) (driver : follows s t cs) :
    member B (row n s (t+cs.length)) := by
  induction path generalizing t with
  | nil A => exact initial
  | @cons A B C b cs one more ih =>
    have step := one _ initial (s t ((n+2 : Nat) : Int))
    rw [←driver.1,←actual_step n s update t] at step
    have finish := ih (t+1) step driver.2
    change member C (row n s (t+(cs.length+1)))
    rwa [show t+(cs.length+1)=t+1+cs.length by omega]

theorem forces {n : Nat} {cs : List Bool} {B : Code} {bit : Bool} (path : Walk n (full n) cs B)
    (known : observes B bit) : Forces cs bit := by
  intro s update t drive
  have init : member (full n) (row n s t) := ⟨⟨row n s t,row_size n s t⟩,rfl⟩
  obtain ⟨i,same⟩ := physical path s update t init drive
  exact (row_bit n s (t+cs.length) 0 (by omega)).symm.trans
    ((congrArg (fun x : Nat => x.testBit 0) same).symm.trans (known i))

def field (width data i : Nat) : Nat := (data >>> (width*i))%2^width

def packed (width size data : Nat) : Code := ⟨size,field width data⟩

def arrow (n : Nat) (A B : Code) (color : Bool) (links i : Nat) : Prop :=
  let x := A.atIndex i
  let lo := field (n+1) links (2*i)
  let hi := field (n+1) links (2*i+1)
  lo<B.size ∧ B.atIndex lo=next n color false x ∧
    hi<B.size ∧ B.atIndex hi=next n color true x

instance (n : Nat) (A B : Code) (color : Bool) (links i : Nat) : Decidable (arrow n A B color links i) := by
  unfold arrow
  infer_instance

theorem checked (n : Nat) (A B : Code) (color : Bool) (links : Nat)
    (all : ∀ i : Fin A.size, arrow n A B color links i.val) : linked n A B color := by
  rintro _ ⟨i,rfl⟩ exterior
  have ok := all i
  cases exterior with
  | false => exact ⟨⟨field (n+1) links (2*i.val),ok.1⟩,ok.2.1⟩
  | true => exact ⟨⟨field (n+1) links (2*i.val+1),ok.2.2.1⟩,ok.2.2.2⟩

#print axioms checked
#print axioms next_bit
#print axioms actual_step
#print axioms physical
#print axioms forces
end W51.WideStrip
