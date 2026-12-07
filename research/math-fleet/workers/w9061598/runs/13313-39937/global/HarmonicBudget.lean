prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic

/-! Integer expansion of the registered repeated-prime product, keeping all its linear terms. -/
namespace E1052Harmonic

def product : List Nat → Nat
  | [] => 1
  | x::xs => x * product xs

def shifted (c : Nat) : List Nat → Nat
  | [] => 1
  | x::xs => (x+c) * shifted c xs

/-- Sum of products in which exactly one denominator is omitted. -/
def singleOmissions : List Nat → Nat
  | [] => 0
  | x::xs => product xs + x*singleOmissions xs

theorem product_lower (c : Nat) (xs : List Nat) :
    product xs + c*singleOmissions xs ≤ shifted c xs := by
  induction xs with
  | nil => simp [product,singleOmissions,shifted]
  | cons x xs ih =>
    change x*product xs + c*(product xs+x*singleOmissions xs) ≤ (x+c)*shifted c xs
    apply Nat.le_trans _ (Nat.mul_le_mul_left (x+c) ih)
    simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]
    omega

/-- If all listed denominators are positive, singleOmissions/product is their reciprocal sum. -/
theorem registered_harmonic_int {k : Nat} (d : List Nat)
    (registered : (2097*13314*39938)*shifted (k+3) d ≤
       (2101*(13311-k)*(39935-k))*product d) :
    (2097*13314*39938)*(product d+(k+3)*singleOmissions d) ≤
      (2101*(13311-k)*(39935-k))*product d :=
  Nat.le_trans (Nat.mul_le_mul_left _ (product_lower (k+3) d)) registered

theorem sixteen_total (d : List Nat) (pos : 0 < product d)
    (registered : (2097*13314*39938)*shifted (16+3) d ≤
       (2101*(13311-16)*(39935-16))*product d) :
    10000000000 * singleOmissions d < 911 * product d := by
  have b := registered_harmonic_int (k:=16) d registered
  simp only [Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] at b
  omega

#print axioms registered_harmonic_int
#print axioms sixteen_total
end E1052Harmonic
