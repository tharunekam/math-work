prelude
import GuardedCover

namespace Fleet687.PackedRows
open Fleet687.Weighted

/-- Encode the sites using shifts in a radix that is a power of two. -/
def shiftedSites (bits : Nat) : Samples → Nat
  | [] => 0
  | s :: ss => (s.2 <<< (bits * s.1)) + shiftedSites bits ss

private theorem shifted_sites_eq (bits : Nat) (ss : Samples) :
    shiftedSites bits ss = encoded (2^bits) 0 ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change (s.2 <<< (bits*s.1)) + shiftedSites bits ss =
      s.2 * (2^bits)^(s.1 % 0) + encoded (2^bits) 0 ss
    rw [Nat.shiftLeft_eq, Nat.mod_zero, Nat.pow_mul, ih]

private theorem repeated_scale (b d n : Nat) :
    repeatedDigit b d n = d * repeatedDigit b 1 n := by
  induction n with
  | zero => simp [repeatedDigit]
  | succ n ih =>
    change d + b * repeatedDigit b d n = d * (1 + b * repeatedDigit b 1 n)
    rw [ih, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm b d]

private theorem repeated_geometric (b n : Nat) (hb : 1 < b) :
    (b - 1) * repeatedDigit b 1 n + 1 = b^n := by
  induction n with
  | zero => simp [repeatedDigit]
  | succ n ih =>
    change (b-1) * (1 + b * repeatedDigit b 1 n) + 1 = b^(n+1)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (b-1) b]
    have bb : b-1+1=b := by omega
    calc
      _ = b * ((b-1) * repeatedDigit b 1 n) + (b-1+1) := by omega
      _ = b * (((b-1) * repeatedDigit b 1 n) + 1) := by rw [bb, Nat.mul_add, Nat.mul_one]
      _ = b^(n+1) := by rw [ih, Nat.pow_succ, Nat.mul_comm]

private theorem repeated_quotient (b d n : Nat) (hb : 1 < b) :
    repeatedDigit b d n = d * ((b^n-1)/(b-1)) := by
  have total := repeated_geometric b n hb
  have numer : b^n-1 = (b-1) * repeatedDigit b 1 n := by omega
  rw [repeated_scale, numer, Nat.mul_div_cancel_left _ (show 0 < b-1 by omega)]

/-- One modulus and geometric sum for a row of p residue digits. -/
def shiftedGuard (k cap p full : Nat) : Bool :=
  let b := 2^(k+1)
  let h := 2^k
  let modulus := (1 <<< ((k+1)*p)) - 1
  let ones := modulus / (b-1)
  let val := full % modulus
  let flags := h * ones
  decide (cap < h ∧ val &&& flags = 0 ∧ (val + (h-1-cap)*ones) &&& flags = 0)

private theorem to_guarded (k cap p full : Nat)
    (ok : shiftedGuard k cap p full = true) :
    guardedDigits k cap p (full % ((2^(k+1))^p - 1)) = true := by
  have hb : 1 < 2^(k+1) := by
    have hp : 0 < 2^k := Nat.two_pow_pos k
    rw [Nat.pow_succ]
    omega
  simp only [shiftedGuard, Nat.one_shiftLeft, Nat.pow_mul] at ok
  simpa only [guardedDigits, repeated_quotient _ _ _ hb] using ok

def fastCyclicOK (k full : Nat) (spec : Spec) (phase samples caps : Profile) : Bool :=
  decide (
    (∀ s ∈ samples, (1 ≤ s.1 ∧ s.1 ≤ spec.length) ∧ ∀ z ∈ phase, s.1 % z.1 ≠ z.2) ∧
    (∀ p ∈ spec.primes, (∃ z ∈ phase, z.1 = p) ∨ (∃ c ∈ caps, c.1 = p)) ∧
    full = shiftedSites (k+1) samples ∧
    (∀ c ∈ caps, 0 < c.1 ∧ shiftedGuard k c.2 c.1 full = true) ∧
    weight caps < weight samples ∧ weight samples + 1 < 2^(k+1))

theorem leaf_of_fast_cyclic {k full : Nat} {spec : Spec} (phase samples caps : Profile)
    (checked : fastCyclicOK k full spec phase samples caps = true) :
    LeafOK spec phase samples caps = true := by
  obtain ⟨sites, primes, encoding, rows, gap, small⟩ := of_decide_eq_true checked
  apply leaf_of_guarded_cyclic (k := k) (full := full)
  apply decide_eq_true
  refine ⟨sites, primes, encoding.trans (shifted_sites_eq _ _), ?_, gap, small⟩
  intro c hc
  obtain ⟨pos, ok⟩ := rows c hc
  exact ⟨pos, to_guarded _ _ _ _ ok⟩

#print axioms leaf_of_fast_cyclic
end Fleet687.PackedRows
