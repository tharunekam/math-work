import Mathlib

/-! Draft finite arithmetic certificate for the elevated-13 successor obstruction.
No assertion of kernel acceptance; the local environment has no Lean executable.
The Fermat and CRT/Dirichlet bridge is supplied in the accompanying proof note. -/
namespace W13Elevated13FourPrime

def powMod (b m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | e+1 => (powMod b m e * b) % m

theorem powMod_eq (b m e : ℕ) : powMod b m e = b^e % m := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    rw [powMod, ih, pow_succ]
    calc
      (b^e % m * b) % m = ((b^e % m) % m * (b % m)) % m := Nat.mul_mod _ _ _
      _ = (b^e % m * (b % m)) % m := by rw [Nat.mod_mod]
      _ = (b^e * b) % m := (Nat.mul_mod _ _ _).symm

def shift : ℕ → ℕ
  | 0 => 7
  | 1 => 14
  | 2 => 15
  | _ => 30

def witness (t : ℕ) : ℕ → ℕ × ℕ
  | 0 => (41,14)
  | 1 => (41,11)
  | 2 =>
    match t % 130 with
    | 9 => (1301,60)
    | 29 => (131,26)
    | 49 => (131,62)
    | 69 => (131,62)
    | 79 => (131,8)
    | _ => (1301,610)
  | _ =>
    match t % 130 with
    | 9 => (53,1)
    | 29 => (131,17)
    | 49 => (1301,491)
    | 69 => (1301,360)
    | 79 => (53,4)
    | _ => (131,18)

def image (p t a : ℕ) : ℕ :=
  let e := t % (p-1)
  let b := (5460 * powMod 13 p e) % p
  (2 * powMod b p (e-1) + 2 * powMod a p 6 + (p-2)) % p

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allowed130 :
    ∀ t : Fin 130, t.val % 10 = 9 → t.val^6 % 13 = 1 →
      t.val ∈ ([9,29,49,69,79,129] : List ℕ) := by decide

/-- Explicit witnesses, not an existential search over all primes. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_cover :
    ∀ t : Fin 2600, t.val.Coprime 2600 → t.val % 10 = 9 →
      t.val^6 % 13 = 1 → ∀ i : Fin 4,
      let p := (witness t.val i.val).1
      let a := (witness t.val i.val).2
      p ∈ ([41,53,131,1301] : List ℕ) ∧
      0 < a ∧ a < p ∧ p-1 ∣ 2600 ∧
      image p t.val a = shift i.val % p := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_and_period :
    ∀ p : Fin 1302, p.val ∈ ([41,53,131,1301] : List ℕ) →
      p.val.Prime ∧ p.val.Coprime 36082846800 ∧
      p.val-1 ∣ 3603600 := by decide

#print axioms powMod_eq
#print axioms allowed130
#print axioms finite_cover
#print axioms prime_and_period

end W13Elevated13FourPrime
