import BranchMultiplierInterval

/-! Divisors of a power of two and the multipliers along a branching path. -/

namespace PrimePathBinaryFactors

open BranchPathGain BranchMultiplierInterval

/-- A factor of a power of two is itself a power of two. -/
theorem divisor_of_binary_power {d e : Nat} (h : d ∣ 2^e) :
    ∃ k : Nat, d = 2^k := by
  induction e generalizing d with
  | zero => exact ⟨0, Nat.eq_one_of_dvd_one h⟩
  | succ e ih =>
    obtain ⟨c, hc⟩ := h
    rw [Nat.pow_succ] at hc
    by_cases hd : d % 2 = 0
    · have repr : d = (d/2)*2 := by omega
      have old : 2^e = (d/2)*c := by
        apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
        calc
          2^e*2 = d*c := hc
          _ = ((d/2)*2)*c := congrArg (fun v => v*c) repr
          _ = _ := by ac_rfl
      obtain ⟨k, hk⟩ := ih (show d/2 ∣ 2^e from ⟨c,old⟩)
      exact ⟨k+1, repr.trans (by rw [hk, Nat.pow_succ])⟩
    · have cm : c % 2 = 0 := by
        have parity := congrArg (fun x => x % 2) hc
        rw [Nat.mul_mod d c, show d%2 = 1 by omega, Nat.one_mul, Nat.mod_mod] at parity
        omega
      have repr : c = (c/2)*2 := by omega
      have old : 2^e = d*(c/2) := by
        apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
        calc
          2^e*2 = d*c := hc
          _ = d*((c/2)*2) := congrArg (fun v => d*v) repr
          _ = _ := by ac_rfl
      exact ih (show d ∣ 2^e from ⟨c/2,old⟩)

theorem factor_dvd_total {ss : List Step} {s : Step} (hs : s ∈ ss) :
    factor s ∣ total ss := by
  induction ss with
  | nil => simp at hs
  | cons a as ih =>
    change factor s ∣ total as * factor a
    rcases List.mem_cons.mp hs with rfl | ht
    · exact ⟨total as, Nat.mul_comm _ _⟩
    · obtain ⟨k, hk⟩ := ih ht
      exact ⟨k * factor a, by rw [hk, Nat.mul_assoc]⟩

/-- A power-of-two total excludes odd side factors on every edge. -/
theorem binary_factors {ss : List Step} {e : Nat} (h : total ss ∣ 2^e) :
    ∀ s ∈ ss, ∃ k : Nat, factor s = 2^k := by
  intro s hs
  exact divisor_of_binary_power (Nat.dvd_trans (factor_dvd_total hs) h)

end PrimePathBinaryFactors
