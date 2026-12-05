prelude
import RamseyTripleEnergy
import BinaryFibers

namespace Erdos77CubeEnum

open Erdos77Binary (Cube)

/-- Successive blocks of natural numbers enumerate, in order, the false and true halves. -/
def decode : (n : Nat) → Nat → Cube n
  | 0, _ => ()
  | n+1, i => if i < 2^n then (false,decode n i) else (true,decode n (i-2^n))

def encode : (n : Nat) → Cube n → Nat
  | 0, _ => 0
  | n+1, (b,x) => if b then 2^n + encode n x else encode n x

theorem encode_bound (n : Nat) (x : Cube n) : encode n x < 2^n := by
  induction n with
  | zero => cases x; decide
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    have h := ih x
    have hpos : 0 < 2^n := Nat.two_pow_pos _
    rw [Nat.pow_succ]
    cases b with
    | false => change encode n x < 2^n*2; omega
    | true => change 2^n+encode n x < 2^n*2; omega

theorem decode_encode (n : Nat) (x : Cube n) : decode n (encode n x) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    have h := encode_bound n x
    cases b with
    | false => simp [encode,decode,h,ih]; rfl
    | true =>
      have neg : ¬(2^n + encode n x < 2^n) := by omega
      simp [encode,decode,neg,ih]; rfl

theorem encode_decode {n i : Nat} (hi : i < 2^n) : encode n (decode n i) = i := by
  induction n generalizing i with
  | zero =>
    have eq : i=0 := by simpa using hi
    subst i; rfl
  | succ n ih =>
    rw [Nat.pow_succ] at hi
    by_cases a : i < 2^n
    · simp [decode,a,encode,ih a]
    · have b : i-2^n < 2^n := by omega
      have split : decode (n+1) i = (true,decode n (i-2^n)) := by
        exact if_neg a
      rw [split]
      change 2^n+encode n (decode n (i-2^n))=i
      rw [ih b]
      omega

theorem total_append (n m : Nat) (f : Nat → Int) :
    Erdos77TripleEnergy.total (n+m) f = Erdos77TripleEnergy.total n f +
      Erdos77TripleEnergy.total m (fun j => f (n+j)) := by
  induction m with
  | zero => simp [Erdos77TripleEnergy.total]
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [Erdos77TripleEnergy.total,ih]
    omega

/-- The scalar matrix sums in the orthogonal-table theorems use precisely the
same vertices as the recursive Walsh transform on the binary cube. -/
theorem total_decode (n : Nat) (f : Cube n → Int) :
    Erdos77TripleEnergy.total (2^n) (fun j => f (decode n j)) = Erdos77Binary.total n f := by
  induction n with
  | zero => simp [Erdos77TripleEnergy.total, Erdos77Binary.total, decode]
  | succ n ih =>
    have twice : 2^(n+1) = 2^n+2^n := by rw [Nat.pow_succ]; omega
    rw [twice,total_append]
    change _ = Erdos77Binary.total n (fun x => f (false,x)) + Erdos77Binary.total n (fun x => f (true,x))
    rw [← ih (fun x => f (false,x)), ← ih (fun x => f (true,x))]
    congr 1
    · apply Erdos77TripleEnergy.total_congr; intro j hj
      simp [decode,hj]
    · apply Erdos77TripleEnergy.total_congr; intro j _
      have neg : ¬(2^n+j < 2^n) := by omega
      simp [decode,neg]

end Erdos77CubeEnum

#print axioms Erdos77CubeEnum.encode_bound
#print axioms Erdos77CubeEnum.decode_encode
#print axioms Erdos77CubeEnum.encode_decode
#print axioms Erdos77CubeEnum.total_decode
