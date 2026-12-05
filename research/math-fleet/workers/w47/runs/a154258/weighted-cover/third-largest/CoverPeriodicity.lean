prelude
import CyclicGap

namespace A154258.SparseOrbit

/-- A common period with no least-common-multiple infrastructure. -/
def commonPeriod : List ClassPair → Nat
  | [] => 1
  | x :: xs => x.period * commonPeriod xs

theorem commonPeriod_pos (xs : List ClassPair) : 0 < commonPeriod xs := by
  induction xs with
  | nil => decide
  | cons p ps ih => exact Nat.mul_pos p.positive ih

theorem period_dvd_common {p : ClassPair} {xs : List ClassPair} (hp : p ∈ xs) :
    p.period ∣ commonPeriod xs := by
  induction xs with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hm
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hm) (Nat.dvd_mul_left _ _)

theorem covered_add_period {xs : List ClassPair} {n t : Nat} :
    hitsAny xs (n + commonPeriod xs * t) ↔ hitsAny xs n := by
  constructor
  · rintro ⟨p, hp, hh⟩
    refine ⟨p, hp, ?_⟩
    have hd := Nat.dvd_trans (period_dvd_common hp) (Nat.dvd_mul_right (commonPeriod xs) t)
    have red : (n + commonPeriod xs * t) % p.period = n % p.period := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
    simpa only [ClassPair.hits, red] using hh
  · rintro ⟨p, hp, hh⟩
    refine ⟨p, hp, ?_⟩
    have hd := Nat.dvd_trans (period_dvd_common hp) (Nat.dvd_mul_right (commonPeriod xs) t)
    have red : (n + commonPeriod xs * t) % p.period = n % p.period := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
    simpa only [ClassPair.hits, red] using hh

theorem tail_covers_all (xs : List ClassPair) (start : Nat)
    (ray : ∀ j, hitsAny xs (start+j)) (n : Nat) : hitsAny xs n := by
  have big : start ≤ commonPeriod xs * start := by
    calc
      start = 1 * start := by rw [Nat.one_mul]
      _ ≤ commonPeriod xs * start := Nat.mul_le_mul_right start (commonPeriod_pos xs)
  have hle : start ≤ n + commonPeriod xs * start := by omega
  have atIndex := ray (n + commonPeriod xs * start - start)
  have eqn : start + (n + commonPeriod xs * start - start) = n + commonPeriod xs * start := by omega
  rw [eqn] at atIndex
  exact covered_add_period.mp atIndex

#print axioms covered_add_period
#print axioms tail_covers_all

end A154258.SparseOrbit
