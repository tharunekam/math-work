import W21Rule30.PrefixExtensionClassification
import FormalConjectures.Other.Rule30

/-!
The high bits of a finite western profile are independent of future wall
choices.  The exact singleton profile at age nine therefore excludes a
specific finite energy-obstruction witness at its possible age of 120.
This is a causal-prefix restriction, not an exclusion of a center period.
-/
namespace MathFleetW21Rule30.BoundaryResearch

/-- Bit j is the cell at -(j+1); the wall b is its center neighbor. -/
def westWithWall (x : ℕ) (b : Bool) : ℕ :=
  (x >>> 1) ^^^ (x ||| ((x <<< 1) ||| b.toNat))

def highOne (x : ℕ) : ℕ := (x >>> 2) ^^^ ((x >>> 1) ||| x)

def highIter : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => highOne (highIter n x)

theorem westWithWall_high (x : ℕ) (b : Bool) :
    westWithWall x b >>> 1 = highOne x := by
  have hb : b.toNat >>> 1 = 0 := by cases b <;> decide
  have hl : (x <<< 1) >>> 1 = x := by
    simpa using shift_left_one_cancel x 0
  simp only [westWithWall, highOne, Nat.shiftRight_xor_distrib,
    Nat.shiftRight_or_distrib, shift_right_add, hl, hb, Nat.or_zero] <;> rfl

theorem highOne_shift (x n : ℕ) :
    highOne (x >>> n) = highOne x >>> n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [highOne, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The n highest surviving generations of bits are independent of the
entire intervening wall word, even if the word was chosen adaptively. -/
theorem high_transport_of_evolution (X : ℕ → ℕ) (b : ℕ → Bool)
    (evolve : ∀ u, X (u + 1) = westWithWall (X u) (b u)) (s n : ℕ) :
    X (s+n) >>> n = highIter n (X s) := by
  induction n with
  | zero => simp [highIter]
  | succ n ih =>
    calc
      X (s+(n+1)) >>> (n+1) =
          (westWithWall (X (s+n)) (b (s+n)) >>> 1) >>> n := by
        rw [show s+(n+1) = (s+n)+1 by omega, evolve, shift_right_add]
        rw [Nat.add_comm 1 n]
      _ = highOne (X (s+n)) >>> n := by rw [westWithWall_high]
      _ = highOne (X (s+n) >>> n) := (highOne_shift _ _).symm
      _ = highIter (n+1) (X s) := congrArg highOne ih

def westAt : ℕ → ℕ
  | 0 => 0
  | t+1 => westWithWall (westAt t) (Rule30.centerColumn t)

theorem westWithWall_bit_zero (x : ℕ) (b : Bool) :
    (westWithWall x b).testBit 0 = xor (x.testBit 1) (x.testBit 0 || b) := by
  simp only [westWithWall, Nat.testBit_xor, Nat.testBit_or,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_bool_toNat] <;> simp

theorem westWithWall_bit_succ (x : ℕ) (b : Bool) (j : ℕ) :
    (westWithWall x b).testBit (j+1) =
      xor (x.testBit (j+2)) (x.testBit (j+1) || x.testBit j) := by
  simp only [westWithWall, Nat.testBit_xor, Nat.testBit_or,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_bool_toNat] <;>
    simp [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]

/-- Binds the integer encoding directly to the canonical singleton state. -/
theorem westAt_testBit (t j : ℕ) :
    (westAt t).testBit j = Rule30.state t (-((j : ℤ)+1)) := by
  induction t generalizing j with
  | zero =>
    have hj : -((j : ℤ)+1) ≠ 0 := by omega
    simp [westAt, Rule30.state_zero, hj] <;> omega
  | succ t ih =>
    cases j with
    | zero =>
      rw [westAt, westWithWall_bit_zero, ih, ih]
      rfl
    | succ j =>
      rw [westAt, westWithWall_bit_succ, ih, ih, ih]
      simp only [Rule30.state_succ, Rule30.step]
      congr 3 <;> push_cast <;> omega

theorem actual_high_transport (s n : ℕ) :
    westAt (s+n) >>> n = highIter n (westAt s) :=
  high_transport_of_evolution westAt Rule30.centerColumn (fun _ => rfl) s n

theorem actual_west_nine : westAt 9 = 445 := by decide

def phaseNine : ℕ → ℕ
  | 0 => 445
  | 1 => 400
  | 2 => 444
  | _ => 401

theorem highIter_add (n q x : ℕ) :
    highIter (n+q) x = highIter q (highIter n x) := by
  induction q with
  | zero => rfl
  | succ q ih => exact congrArg highOne ih

theorem highIter_shift (n x k : ℕ) :
    highIter n (x >>> k) = highIter n x >>> k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change highOne (highIter n (x >>> k)) = highOne (highIter n x) >>> k
    rw [ih, highOne_shift]

theorem highIter_445 (n : ℕ) : highIter n 445 = phaseNine (n % 4) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change highOne (highIter n 445) = phaseNine ((n+1) % 4)
    rw [ih]
    have ht : ∀ i : Fin 4, highOne (phaseNine i.val) =
        phaseNine ((i.val + 1) % 4) := by decide
    have hm : ((n % 4) + 1) % 4 = (n+1) % 4 := by omega
    rw [← hm]
    exact ht ⟨n%4, Nat.mod_lt _ (by decide)⟩

theorem actual_edge_nine_phase (n : ℕ) :
    westAt (9+n) >>> n = phaseNine (n%4) := by
  rw [actual_high_transport, actual_west_nine, highIter_445]

/-- A constraint only on exact profile-prefix recurrences. An eventually
periodic center is not asserted to cause such a recurrence. -/
theorem four_dvd_of_actual_prefix_recurrence (n q : ℕ)
    (h : highIter q (westAt (9+n)) = westAt (9+n)) : 4 ∣ q := by
  have edge := actual_high_transport 9 n
  rw [actual_west_nine] at edge
  have hh := congrArg (fun z : ℕ => z >>> n) h
  change highIter q (westAt (9+n)) >>> n = westAt (9+n) >>> n at hh
  rw [← highIter_shift, edge, ← highIter_add] at hh
  simp only [highIter_445] at hh
  have hinj : ∀ a b : Fin 4, phaseNine a.val = phaseNine b.val → a=b := by decide
  have he := congrArg Fin.val (hinj
    ⟨(n+q)%4, Nat.mod_lt _ (by decide)⟩
    ⟨n%4, Nat.mod_lt _ (by decide)⟩ hh)
  change (n+q)%4 = n%4 at he
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem actual_high_at_120 : westAt 120 >>> 111 = 401 := by
  have h := actual_edge_nine_phase 111
  rw [show (9+111 : ℕ) = 120 by decide,
    show phaseNine (111 % 4) = 401 by decide] at h
  exact h

theorem actual_west_ne_energy_witness :
    westAt 120 ≠ 1040339709325262448634734442822280035 := by
  intro h
  have e := actual_high_at_120
  rw [h] at e
  revert e
  decide

end MathFleetW21Rule30.BoundaryResearch
