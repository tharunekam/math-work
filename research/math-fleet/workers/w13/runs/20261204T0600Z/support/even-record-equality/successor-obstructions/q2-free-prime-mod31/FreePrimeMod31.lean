import Mathlib

/-! Finite residue certificate for the degree-six distinguished-2 free-prime
branch. This is an uncompiled research draft, not a root proof. -/
namespace W13FreePrimeMod31

def powMod31 (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => (powMod31 b e * b) % 31

def residue (t b a : ℕ) : ℕ :=
  (2 * powMod31 (5460*b) (t-1) + 2 * powMod31 a 6 + 29) % 31

def bad : List ℕ := [1,2,3,4,5,6,8,9,10,12,16,18,20,24]
def rejected19 : List ℕ := [1,5,6,8,9,14,17,22,23,25,26,30]
def rejected29 : List ℕ := [1,8,9,22,23,30]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded19 : ∀ b a : Fin 31, 0 < a.val →
    b.val ∈ rejected19 → residue 19 b.val a.val ∈ bad := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded29 : ∀ b a : Fin 31, 0 < a.val →
    b.val ∈ rejected29 → residue 29 b.val a.val ∈ bad := by decide

/-- The divisor certificate uses only fixed, small integer data. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem margins : ∀ j : Fin 31, j.val ∈ bad →
    0 < j.val ∧ j.val ∣ 720720 ∧ j.val.Coprime 31 ∧
      j.val+2 < 2*(31*j.val).divisors.card := by decide

#print axioms excluded19
#print axioms excluded29
#print axioms margins
end W13FreePrimeMod31
