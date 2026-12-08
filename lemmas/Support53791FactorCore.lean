import Support53791RuleData
import Support53791Tree

/-! Numerical meaning of all ordinary supplier edges in the 305-vertex catalogue.
Each successor factors into the two exceptional primes and its ordinary children. -/
namespace Erdos1052.Support53791.Instance

set_option maxRecDepth 16384

def valueTable : Array Nat := primes.toArray

def primeValue (i : Nat) : Nat := valueTable[i]?.getD 0

/-- Each catalogue successor is below 2^40. The fuel limits repeated division,
and the certified factorization below checks every resulting exponent. -/
private def exponentAt (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x % p = 0 then exponentAt p n (x/p) + 1 else 0

def binaryMultiplicity (i : Nat) : Nat := exponentAt 2 40 (primeValue i+1)
def fortyOneMultiplicity (i : Nat) : Nat := exponentAt 41 40 (primeValue i+1)
def ordinaryPart (i : Nat) : Nat := ((kidIdx i).map primeValue).prod

namespace FactorCertificate

def positionMask : List Nat → Nat
  | [] => 0
  | j::js => 2^j ||| positionMask js

theorem mask_position (js : List Nat) (i : Nat) : Has (positionMask js) i ↔ i ∈ js := by
  induction js with
  | nil => simp [positionMask,Has]
  | cons j js ih =>
    simp only [positionMask, Has, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons] at *
    simp [ih, eq_comm]

def FactorRow (i : Nat) : Prop :=
  primeValue i+1 = 2^binaryMultiplicity i * 41^fortyOneMultiplicity i * ordinaryPart i ∧
  0 < binaryMultiplicity i ∧ ordinaryPart i % 2 = 1 ∧ ordinaryPart i % 41 ≠ 0 ∧
  direct i = positionMask (kidIdx i) ∧ (kidIdx i).Nodup ∧
  (i+1 < 305 → primeValue i < primeValue (i+1)) ∧
  (kidIdx i).all (fun j => decide (j<i ∧ primeValue j ∣ primeValue i+1)) = true

private def factorCheck (i : Nat) : Bool :=
  let q := primeValue i
  let v := binaryMultiplicity i
  let w := fortyOneMultiplicity i
  let u := ordinaryPart i
  let js := kidIdx i
  decide (q+1 = 2^v * 41^w * u) && decide (0<v) && decide (u%2=1) &&
    decide (u%41≠0) && decide (direct i=positionMask js) && decide js.Nodup &&
    decide (i+1 < 305 → q < primeValue (i+1)) &&
    js.all (fun j => decide (j<i ∧ primeValue j ∣ q+1))

private theorem factorCheck_sound {i : Nat} (h : factorCheck i=true) : FactorRow i := by
  simpa only [factorCheck, FactorRow, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

def Covers (a b : Nat) : Prop := ∀ i, a ≤ i → i < b → FactorRow i

theorem checkedBlock (a width : Nat)
    (ok : (List.range width).all (fun k => factorCheck (a+k)) = true) : Covers a (a+width) := by
  intro i hlo hhi
  have member : i-a ∈ List.range width := List.mem_range.mpr (by omega)
  have row := factorCheck_sound (List.all_eq_true.mp ok _ member)
  rwa [show a+(i-a)=i by omega] at row

theorem join {a m b : Nat} (left : Covers a m) (right : Covers m b) : Covers a b := by
  intro i lo hi
  by_cases h : i < m
  · exact left i lo h
  · exact right i (by omega) hi

end FactorCertificate

end Erdos1052.Support53791.Instance
