import W51BitParallel
import W51Triangle

/-! Evaluate the Rule 30 triangle on all completions of a fixed low prefix.
Every bit position of a computed mask represents one choice of the high
input bits. Four-bit observations can be tested using four intersections. -/
namespace W51.PackedCone
open W51.BitParallel W51.Triangle

def seed (width low prefix j : Nat) : Nat :=
  if j<low then if prefix.testBit j then mask width else 0
  else inputPlane width (j-low)

def plane (width low prefix : Nat) : Nat → Nat → Nat
  | 0,j => seed width low prefix j
  | t+1,j => plane width low prefix t j ^^^
      (plane width low prefix t (j+1) ||| plane width low prefix t (j+2))

theorem seed_value (width low prefix i j : Nat) (small : prefix<2^low)
    (inside : i<2^width) :
    (seed width low prefix j).testBit i=(prefix+2^low*i).testBit j := by
  rw [Nat.add_comm prefix,Nat.testBit_two_pow_mul_add i small j]
  by_cases h : j<low
  · rw [if_pos h,seed,if_pos h]
    cases b : prefix.testBit j
    · simp only [Bool.false_eq_true,if_false,Nat.zero_testBit]
    · simp only [if_true,mask_value width i inside]
  · rw [if_neg h,seed,if_neg h,variable_value width (j-low) i inside]

theorem plane_value (width low prefix i : Nat) (small : prefix<2^low)
    (inside : i<2^width) (t j : Nat) :
    (plane width low prefix t j).testBit i=(cone (prefix+2^low*i) t).testBit j := by
  induction t generalizing j with
  | zero => exact seed_value width low prefix i j small inside
  | succ t ih =>
    rw [plane,cone,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,show 1+j=j+1 by omega,show 2+j=j+2 by omega,
      ih j,ih (j+1),ih (j+2)]

def matches (width : Nat) (rows : Nat → Nat) (value j : Nat) : Nat :=
  if value.testBit j then rows j else mask width ^^^ rows j

def nibble (width : Nat) (rows : Nat → Nat) (value : Nat) : Nat :=
  (matches width rows value 0 &&& matches width rows value 1) &&&
    (matches width rows value 2 &&& matches width rows value 3)

theorem nibble_value (width : Nat) (rows : Nat → Nat) (i y v : Nat)
    (inside : i<2^width) (same : y%16=v) (correct : ∀ j, (rows j).testBit i=y.testBit j) :
    (nibble width rows v).testBit i=true := by
  have matchAt (j : Nat) (hj : j<4) : (matches width rows v j).testBit i=true := by
    have low : (y%2^4).testBit j=y.testBit j := by
      rw [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]
    have e : y.testBit j=v.testBit j := low.symm.trans (congrArg (fun z : Nat => z.testBit j) same)
    unfold matches
    cases h : v.testBit j with
    | false => rw [if_neg (by decide : ¬ false=true),Nat.testBit_xor,mask_value width i inside,correct,e,h] <;> rfl
    | true => rw [if_pos rfl,correct,e,h]
  rw [nibble,Nat.testBit_and,Nat.testBit_and,Nat.testBit_and,
    matchAt 0 (by decide),matchAt 1 (by decide),matchAt 2 (by decide),matchAt 3 (by decide)] <;> rfl

#print axioms seed_value
#print axioms plane_value
#print axioms nibble_value
end W51.PackedCone
