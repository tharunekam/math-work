prelude
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Init.Omega

/-! Modular certificates for shifted powers of 53. All residues are
computed by binary powering; the unrestricted exponent stays symbolic. -/
namespace ParitySeeds

/-- Digits are recorded least significant first. -/
def exponent : List Bool → Nat
  | [] => 0
  | b :: bs => 2 * exponent bs + b.toNat

def residue (q : Nat) : List Bool → Nat
  | [] => 1 % q
  | b :: bs =>
    let r := residue q bs
    (r * r % q * (53 ^ b.toNat)) % q

theorem residue_correct (q : Nat) (bs : List Bool) :
    residue q bs = 53 ^ exponent bs % q := by
  induction bs with
  | nil => simp [residue, exponent]
  | cons b bs ih =>
    simp only [residue, exponent, ih]
    rw [Nat.pow_add, Nat.mul_comm 2, Nat.pow_mul, Nat.pow_two]
    rw [← Nat.mul_mod, Nat.mod_mul_mod]

/-- A minus-one residue persists under every positive odd power. -/
theorem odd_power {x q : Nat} (hq : 1 < q) (hx : x % q + 1 = q) (t : Nat) :
    x ^ (2*t+1) % q + 1 = q := by
  have square : x ^ 2 % q = 1 := by
    rw [Nat.pow_two, Nat.mul_mod]
    have decr : x % q = q - 1 := by omega
    rw [decr]
    have id : (q-1)*(q-1) = (q-2)*q+1 := by
      obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le (show 2 ≤ q by omega)
      subst q
      simp only [Nat.add_sub_cancel_left]
      simp [Nat.mul_add, Nat.mul_comm] <;> omega
    rw [id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    rw [show 2*(t+1)+1 = (2*t+1)+2 by omega, Nat.pow_add, Nat.mul_mod, square,
      Nat.mul_one, Nat.mod_mod]
    exact ih

def bits (n : Nat) : Nat → List Bool
  | 0 => []
  | fuel + 1 => decide (n % 2 = 1) :: bits (n / 2) fuel

def seeds : List (Nat × Nat × Nat) :=
  [(18,337,8349429006337), (18,9419,474073792513), (18,13337,881046061057),
   (24,2707,149327557165057), (24,38959,70591344279553)]

private def checkSeed (s : Nat × Nat × Nat) : Bool :=
  let m := 2^s.1 * s.2.1
  let bs := bits m 48
  decide (exponent bs = m ∧ 1 < s.2.2 ∧ residue s.2.2 bs + 1 = s.2.2 ∧
    s.2.2 % 12 = 1 ∧ (s.2.2+1) % 53 = 0 ∧ (s.2.2+1) % (53*53) ≠ 0)

set_option maxRecDepth 4096 in
private theorem checks : seeds.all checkSeed = true := by decide +kernel

/-- Every seed divides the full shifted power for every odd multiple of its
exponent. Each seed has the two congruences needed by the successor test. -/
theorem seed_for_odd_multiple {k d q : Nat} (h : (k,d,q) ∈ seeds) (t : Nat) :
    q ∣ 53 ^ (2^k*d*(2*t+1)) + 1 ∧ q % 12 = 1 ∧
    (q+1) % 53 = 0 ∧ (q+1) % (53*53) ≠ 0 := by
  obtain ⟨digits, hq, r, c12, c53, c53sq⟩ := of_decide_eq_true
    ((List.all_eq_true.mp checks) (k,d,q) h : checkSeed (k,d,q) = true)
  rw [residue_correct, digits] at r
  have full := odd_power hq r t
  refine ⟨Nat.dvd_of_mod_eq_zero ?_, c12, c53, c53sq⟩
  rw [Nat.pow_mul, ← Nat.mod_add_mod, full, Nat.mod_self]

#print axioms seed_for_odd_multiple

end ParitySeeds
