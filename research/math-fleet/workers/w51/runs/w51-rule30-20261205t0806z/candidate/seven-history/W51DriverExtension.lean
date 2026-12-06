import W51SevenHistory

/-! Rule 30 is permutive in its western argument. Recursively solving that
argument extends every prescribed eastern half-line to a full two-sided
trajectory. This is the standard left-permutivity construction, with
no finiteness assumption on the reconstructed western initial row. -/

namespace W51.DriverExtension
open W51.SevenHistory

def west (u : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0,t => u t 0
  | 1,t => xor (u (t+1) 0) (u t 0 || u t 1)
  | n+2,t => xor (west u (n+1) (t+1)) (west u (n+1) t || west u n t)

def full (u : Nat → Nat → Bool) (t : Nat) (i : Int) : Bool :=
  if i<0 then west u (-i).toNat t else u t i.toNat

theorem east_value (u : Nat → Nat → Bool) (t p : Nat) :
    full u t (p : Int)=u t p := by
  have nonnegative : ¬(p : Int)<0 := by omega
  simp only [full,if_neg nonnegative,Int.toNat_natCast]

theorem west_value (u : Nat → Nat → Bool) (t p : Nat) :
    full u t (-(p : Int))=west u p t := by
  cases p with
  | zero => simp [full,west]
  | succ p =>
    have negative : -((p+1 : Nat) : Int)<0 := by omega
    simp only [full,if_pos negative,Int.neg_neg,Int.toNat_natCast]

private theorem inverse (a b : Bool) : a=xor (xor a b) b := by
  cases a <;> cases b <;> rfl

theorem evolves (u : Nat → Nat → Bool)
    (update : ∀ t p, u (t+1) (p+1)=xor (u t p) (u t (p+1) || u t (p+2))) :
    Evolves (full u) := by
  intro t i
  by_cases zero : i=0
  · subst i
    have left : full u t ((0 : Int)-1)=west u 1 t := by
      simpa only [Int.zero_sub,Int.natCast_one] using west_value u t 1
    have middle : full u t 0=u t 0 := east_value u t 0
    have next : full u (t+1) 0=u (t+1) 0 := east_value u (t+1) 0
    have right : full u t ((0 : Int)+1)=u t 1 := by
      simpa only [Int.zero_add,Int.natCast_one] using east_value u t 1
    rw [left,middle,next,right]
    change u (t+1) 0=xor (xor (u (t+1) 0) (u t 0 || u t 1)) (u t 0 || u t 1)
    exact inverse _ _
  by_cases positive : 0<i
  · let p := (i-1).toNat
    have left : i-1=(p : Int) := by dsimp [p]; omega
    have middle : i=((p+1 : Nat) : Int) := by dsimp [p]; omega
    have right : i+1=((p+2 : Nat) : Int) := by dsimp [p]; omega
    rw [left,right,middle,east_value,east_value,east_value,east_value]
    exact update t p
  · let p := (-i-1).toNat
    have left : i-1=-((p+2 : Nat) : Int) := by dsimp [p]; omega
    have middle : i=-((p+1 : Nat) : Int) := by dsimp [p]; omega
    have right : i+1=-(p : Int) := by dsimp [p]; omega
    rw [left,right,middle,west_value,west_value,west_value,west_value]
    change west u (p+1) (t+1)=xor
      (xor (west u (p+1) (t+1)) (west u (p+1) t || west u p t))
      (west u (p+1) t || west u p t)
    exact inverse _ _

private theorem inserted_first (x : Nat) (b : Bool) :
    (2*x+b.toNat).testBit 0=b := by
  rw [Nat.testBit_zero]
  cases b <;> simp [Bool.toNat,Nat.add_mod]

private theorem inserted_later (x : Nat) (b : Bool) (j : Nat) :
    (2*x+b.toNat).testBit (j+1)=x.testBit j := by
  rw [Nat.testBit_succ]
  have divided : (2*x+b.toNat)/2=x := by
    cases b with
    | false => change (2*x+0)/2=x; omega
    | true => change (2*x+1)/2=x; omega
  rw [divided]

def half (word initial t : Nat) : Nat → Bool
  | 0 => word.testBit t
  | p+1 => (east word initial t).testBit p

theorem half_step (word initial : Nat) :
    ∀ t p, half word initial (t+1) (p+1)=
      xor (half word initial t p) (half word initial t (p+1) || half word initial t (p+2)) := by
  intro t p
  let x := east word initial t
  cases p with
  | zero =>
    change ((2*x+(word.testBit t).toNat) ^^^ (x ||| (x >>> 1))).testBit 0=
      xor (word.testBit t) (x.testBit 0 || x.testBit 1)
    rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,inserted_first]
  | succ p =>
    change ((2*x+(word.testBit t).toNat) ^^^ (x ||| (x >>> 1))).testBit (p+1)=
      xor (x.testBit p) (x.testBit (p+1) || x.testBit (p+2))
    rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,inserted_later]
    rw [show 1+(p+1)=p+2 by omega]

theorem prescribed_driver (word initial : Nat) :
    Evolves (full (half word initial)) ∧
      (∀ t, full (half word initial) t 0=word.testBit t) ∧
      (∀ t p, full (half word initial) t ((p+1 : Nat) : Int)=(east word initial t).testBit p) := by
  refine ⟨evolves _ (half_step word initial),?_,?_⟩
  · intro t
    exact east_value _ t 0
  · intro t p
    exact east_value _ t (p+1)

#print axioms east_value
#print axioms west_value
#print axioms evolves
#print axioms half_step
#print axioms prescribed_driver
end W51.DriverExtension
