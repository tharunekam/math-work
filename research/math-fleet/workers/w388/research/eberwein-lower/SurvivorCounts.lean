import BlockRepair
import Mathlib.Data.Nat.Totient

/-!
# Necessary survivor counts and a finite primorial-density bound

A block longer than the actual maximum forces at least one more survivor than
there are fresh prime rows. Counting complete blocks yields a lower bound for
the holes left by every earlier system of residues. Applying it to zero residues
over whole periods of the old primorial gives the exact totient inequality.
-/

namespace W388SurvivorCounts

open WheelAdmissible W388BlockRepair

theorem lower_count {u z H : ℕ} {a : ℕ → ℕ} {S P : Finset ℕ}
    (uz : u ≤ z) (outside : ∀ j ∈ Finset.Icc 1 H, j ∉ S → Hits a u j)
    (fresh : ∀ p ∈ P, u < p ∧ p ≤ z ∧ p.Prime) :
    (P.card+1) * (H/(Erdos687.Y z + 1)) ≤ S.card := by
  by_contra! tooFew
  let w := Erdos687.Y z + 1
  let T := H / w
  have fits : T * w ≤ H := Nat.div_mul_le_self H w
  have few : S.card < T * (P.card+1) := by simpa only [Nat.mul_comm] using tooFew
  have impossible : w ≤ Erdos687.Y z := complete_block uz fits outside fresh few
  dsimp [w] at impossible
  omega

theorem canonical_residual_lower {u z H : ℕ} (a : ℕ → ℕ) {P : Finset ℕ}
    (uz : u ≤ z) (fresh : ∀ p ∈ P, u < p ∧ p ≤ z ∧ p.Prime) :
    (P.card+1) * (H/(Erdos687.Y z + 1)) ≤ (residual a u 0 H).card := by
  apply lower_count uz _ fresh
  intro j hj absent
  by_contra missed
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hj
  exact absent (mem_residual.mpr ⟨by omega, by simpa only [Nat.zero_add] using hi, missed⟩)

/-- This holds for every old cutoff and every set of available new prime rows. -/
theorem totient_lower {u z : ℕ} {P : Finset ℕ} (uz : u ≤ z)
    (fresh : ∀ p ∈ P, u < p ∧ p ≤ z ∧ p.Prime) :
    (P.card+1) * primorial u ≤ (Erdos687.Y z + 1) * (primorial u).totient := by
  classical
  let Q := primorial u
  let W := Erdos687.Y z + 1
  let R := P.card + 1
  let F := Q.totient
  have qPos : 0 < Q := primorial_pos u
  have wPos : 0 < W := Nat.succ_pos _
  have period (k : ℕ) : k*(R*Q) ≤ k*(W*F) + F := by
    let H := (k*Q)*W
    let S := (Finset.Ico 1 (1+H)).filter fun n => Q.Coprime n
    have outside : ∀ j ∈ Finset.Icc 1 H, j ∉ S → Hits (fun _ => 0) u j := by
      intro j hj absent
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
      have bad : ¬ Q.Coprime j := fun h =>
        absent (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lo, by omega⟩,h⟩)
      obtain ⟨p, prime, dq, dj⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      have factor : p ∈ (primorial u).primeFactors := prime.mem_primeFactors dq qPos.ne'
      rw [primeFactors_primorial] at factor
      refine ⟨p, (Nat.mem_primesLE.mp factor).1, prime, ?_⟩
      change j % p = 0 % p
      simpa only [Nat.zero_mod] using Nat.mod_eq_zero_of_dvd dj
    have lower : R * (H/W) ≤ S.card := lower_count uz outside fresh
    have upper : S.card ≤ F*(H/Q+1) := Nat.Ico_filter_coprime_le 1 H qPos.ne'
    have hw : H/W = k*Q := Nat.mul_div_cancel _ wPos
    have hq : H/Q = k*W := by
      change ((k*Q)*W)/Q = k*W
      rw [show (k*Q)*W = (k*W)*Q by ring, Nat.mul_div_cancel _ qPos]
    calc k*(R*Q) = R*(H/W) := by rw [hw]; ring
      _ ≤ S.card := lower
      _ ≤ F*(H/Q+1) := upper
      _ = k*(W*F) + F := by rw [hq]; ring
  change R*Q ≤ W*F
  by_contra! bad
  have strict : W*F + 1 ≤ R*Q := bad
  have scaled := Nat.mul_le_mul_left (F+1) strict
  rw [Nat.mul_add, Nat.mul_one] at scaled
  have upper := period (F+1)
  omega

#print axioms lower_count
#print axioms canonical_residual_lower
#print axioms totient_lower

end W388SurvivorCounts
