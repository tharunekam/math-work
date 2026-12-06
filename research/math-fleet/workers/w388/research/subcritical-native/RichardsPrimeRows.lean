import RichardsInterval
import Mathlib.Data.Nat.Prime.Defs

namespace WheelRichards

theorem primeFactor_iff_prime (p : Nat) : PrimeFactor p ↔ p.Prime := by
  rw [PrimeFactor, Nat.prime_def_lt']
  constructor
  · rintro ⟨hp, no⟩
    refine ⟨hp, ?_⟩
    rintro a ha lt ⟨b, eq⟩
    apply no
    have hb : 2 ≤ b := by
      cases b with
      | zero => simp at eq; omega
      | succ b =>
        cases b with
        | zero => simp at eq; omega
        | succ b => omega
    exact ⟨a, b, ha, hb, eq.symm⟩
  · rintro ⟨hp, no⟩
    refine ⟨hp, ?_⟩
    rintro ⟨a, b, ha, hb, eq⟩
    have lt : a < p := by
      have t := Nat.mul_lt_mul_of_pos_left (show 1 < b by omega) (show 0 < a by omega)
      simpa [eq] using t
    exact no a ha lt ⟨b, eq.symm⟩

theorem prime_rows_cover (N j : Nat) (one : 1 ≤ j) (last : j ≤ N) :
    ∃ p : Nat, p.Prime ∧ p%4=3 ∧ p ≤ 4*N ∧ j%p=((p+1)/4)%p := by
  obtain ⟨p, hp, cls, le, row⟩ := richards_interval N j one last
  exact ⟨p, (primeFactor_iff_prime p).mp hp, cls, le, row⟩

#print axioms primeFactor_iff_prime
#print axioms prime_rows_cover

end WheelRichards
