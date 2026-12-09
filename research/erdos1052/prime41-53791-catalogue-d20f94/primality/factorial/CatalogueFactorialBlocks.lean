import CatalogueFactorialCriterion

namespace Erdos1052.Catalogue53791.Factorial

/-- Product of the integers starting at a+1 and ending at a+n. -/
def interval (a : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (a+n+1) * interval a n

theorem factorial_add (a n : Nat) : fac (a+n) = fac a * interval a n := by
  induction n with
  | zero => simp [interval]
  | succ n ih =>
    rw [Nat.add_succ, fac, interval, ih]
    ac_rfl

theorem interval_add (a m n : Nat) :
    interval a (m+n) = interval a m * interval (a+m) n := by
  induction n with
  | zero => simp [interval]
  | succ n ih =>
    rw [Nat.add_succ, interval, ih, interval, Nat.add_assoc a m n]
    ac_rfl

/-- Balanced multiplication of a dyadic interval, with modular reduction at every node. -/
def blockMod (N : Nat) : Nat → Nat → Nat
  | 0, a => (a+1) % N
  | k+1, a => (blockMod N k a * blockMod N k (a+2^k)) % N

theorem blockMod_spec (N k a : Nat) : blockMod N k a = interval a (2^k) % N := by
  induction k generalizing a with
  | zero => simp [blockMod,interval]
  | succ k ih =>
    rw [blockMod, ih, ih, Nat.pow_succ, Nat.mul_two, interval_add]
    exact (Nat.mul_mod _ _ _).symm

def width : List Nat → Nat
  | [] => 0
  | k::ks => 2^k + width ks

def blocksMod (N a : Nat) : List Nat → Nat
  | [] => 1 % N
  | k::ks => (blockMod N k a * blocksMod N (a+2^k) ks) % N

theorem blocksMod_spec (N a : Nat) (ks : List Nat) :
    blocksMod N a ks = interval a (width ks) % N := by
  induction ks generalizing a with
  | nil => rfl
  | cons k ks ih =>
    rw [blocksMod, width, interval_add, blockMod_spec, ih]
    exact (Nat.mul_mod _ _ _).symm

/-- A certified interval and the previous residue determine a new factorial residue. -/
theorem residue_step {N a b r s t : Nat} {ks : List Nat}
    (endpoint : b = a + width ks) (prev : fac a % N = r)
    (block : blocksMod N a ks = s) (join : (r*s) % N = t) : fac b % N = t := by
  rw [endpoint, factorial_add, Nat.mul_mod, prev, ← blocksMod_spec, block]
  exact join

#print axioms residue_step

end Erdos1052.Catalogue53791.Factorial
