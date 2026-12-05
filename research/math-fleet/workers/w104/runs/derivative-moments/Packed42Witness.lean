prelude
import PackedDerivative
import Init.Data.BitVec.Lemmas
import Init.Data.List.Pairwise

namespace A401119.Packed42Witness

abbrev W := BitVec 42

/-- Multiplication by the polynomial variable modulo X^42+X^5+X^2+X+1. -/
def xtime (x : W) : W := (x <<< 1) ^^^ (if x.getLsbD 41 then 0x27#42 else 0#42)

def mulAux : Nat → W → W → W → W
  | 0, _, _, acc => acc
  | k+1, x, y, acc =>
    mulAux k (xtime x) (y >>> 1) (if y.getLsbD 0 then acc ^^^ x else acc)

def mul (x y : W) : W := mulAux 42 x y 0#42

def pow11 (x : W) : W :=
  let x2 := mul x x
  let x4 := mul x2 x2
  let x8 := mul x4 x4
  mul (mul x8 x2) x

def roots : List W :=
  [0x0#42, 0x1#42, 0x2223632a2e#42, 0x2223632a2f#42,
   0x1dc0fbba192#42, 0x1dc0fbba193#42, 0x262680381dc#42,
   0x262680381dd#42, 0x3be67b8204e#42, 0x3be67b8204f#42]

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem ten_words : roots.length = 10 ∧ roots.Nodup := by decide
theorem common_output : ∀ x ∈ roots, pow11 (x ^^^ 1#42) ^^^ pow11 x = 1#42 := by decide
theorem unit_exponent : Nat.gcd 11 (2^42-1) = 1 := by decide

/-- The 42 successive Frobenius squares of the residue of X. -/
def squares : List W := [
  0x2#42, 0x4#42, 0x10#42, 0x100#42, 0x10000#42,
  0x100000000#42, 0x9c00000#42, 0x27b2c#42, 0x415450450#42, 0x119c19445c#42,
  0x148dbab3d50#42, 0x11b77b68dd9#42, 0xdfde232198#42, 0x2e204264a67#42, 0x1df3744892d#42,
  0x33742af7643#42, 0x2bb67483403#42, 0x11c9b6bb346#42, 0x18e6b7e8e21#42, 0x2e68bed5a34#42,
  0x19aa8365804#42, 0x2af84157079#42, 0x44d5b0885e#42, 0x19cdea546c3#42, 0x3aa3ef3591c#42,
  0x190466d09ca#42, 0x3e8c0ddebb1#42, 0x15826a946bc#42, 0x116a033fc49#42, 0xcc2c071028#42,
  0x2fbed25e840#42, 0x1d1c849f4f8#42, 0x3649e3e2592#42, 0x32f9a6a4b72#42, 0x2a1d0fe83ee#42,
  0x34b209780#42, 0x6f4b1ee7#42, 0x4501ed9649#42, 0xcdd4d41b4a#42, 0x3fee6604ea8#42,
  0x199ffeaa#42, 0x155555ffff4#42, 0x2#42]

def checkedChain : List W → Bool
  | x::y::xs => (mul x x == y) && checkedChain (y::xs)
  | _ => true

def polyAux : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,acc => acc
  | k+1,x,y,acc =>
    polyAux k (x <<< 1) (y >>> 1) (if y.testBit 0 then acc ^^^ x else acc)

/-- Carryless product with an explicitly bounded second factor. -/
def poly (x y : Nat) := polyAux 43 x y 0

theorem frobenius_certificate : checkedChain squares = true ∧
    squares[0]? = some 2#42 ∧ squares[42]? = some 2#42 ∧
    squares[6]? = some 0x9c00000#42 ∧
    squares[14]? = some 0x1df3744892d#42 ∧
    squares[21]? = some 0x2af84157079#42 := by decide

theorem bezout_certificates :
    (poly 0x40000000027 0x77b9c8b ^^^ poly 0x9c00002 0x3e0de88a368) = 1 ∧
    (poly 0x40000000027 0xb3c411d988 ^^^ poly 0x1df3744892f 0x3eaf0d273db) = 1 ∧
    (poly 0x40000000027 0x5859e7fae5 ^^^ poly 0x2af8415707b 0x9dbf5fef06) = 1 := by decide

theorem at_least_ten :
    10 ≤ (PackedDerivative.words 42).countP (fun x => decide (pow11 (x ^^^ 1#42) ^^^ pow11 x = 1#42)) := by
  rw [List.countP_eq_length_filter, ←ten_words.1]
  apply ten_words.2.length_le_of_subset
  intro x hx
  exact List.mem_filter.mpr ⟨PackedDerivative.words_complete _, by simp [common_output x hx]⟩

/-- The single certified fibre suffices to refute the equality over all 2^42
words. The proof never enumerates that ambient list. -/
theorem moment_failure : ¬ PackedDerivative.momentEquality 1#42 pow11 :=
  PackedDerivative.failure_of_dense_fibre 1#42 1#42 (by decide) pow11
    (Nat.lt_of_lt_of_le (by decide : 4 < 10) at_least_ten)

end A401119.Packed42Witness
#print axioms A401119.Packed42Witness.ten_words
#print axioms A401119.Packed42Witness.common_output
#print axioms A401119.Packed42Witness.unit_exponent

#print axioms A401119.Packed42Witness.frobenius_certificate
#print axioms A401119.Packed42Witness.bezout_certificates
#print axioms A401119.Packed42Witness.moment_failure
