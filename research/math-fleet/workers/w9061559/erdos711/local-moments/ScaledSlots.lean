prelude
import Init.Data.Nat.Dvd
import Init.Omega

namespace Erdos711.ScaledSlots

/-- Inside a scaled interval a hit in the residue A+y=0 (mod L)
has exactly the relative position L*k-A with 1 ≤ k ≤ H. -/
theorem position {A L y H : Nat} (hA : A < L)
    (hy : 0 < y) (top : y ≤ L*H) (phase : L ∣ A+y) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ H ∧ A+y = L*k := by
  obtain ⟨k, eq⟩ := phase
  refine ⟨k, ?_, ?_, eq⟩
  · cases k with
    | zero => simp at eq; omega
    | succ k => omega
  · apply Nat.le_of_not_gt
    intro greater
    have bound := Nat.mul_le_mul_left L (Nat.succ_le_of_lt greater)
    rw [Nat.mul_succ] at bound
    omega

/-- Conversely every original slot k occurs. -/
theorem lift {A L k H : Nat} (hA : A < L) (hk : 1 ≤ k) (hH : k ≤ H) :
    0 < L*k-A ∧ L*k-A ≤ L*H ∧ A+(L*k-A)=L*k := by
  have bound := Nat.mul_le_mul_left L hk
  rw [Nat.mul_one] at bound
  have last := Nat.mul_le_mul_left L hH
  omega

/-- Divisibility by scaled rows agrees exactly on corresponding slots.
The unscaled shift is u; only its residue modulo the row matters. -/
theorem rowIff {m A L u y k d : Nat} (hL : 0 < L)
    (hm : m=A+L*u) (hslot : A+y=L*k) :
    L*d ∣ m+y ↔ d ∣ u+k := by
  have eq : m+y=L*(u+k) := by
    rw [hm, Nat.mul_add, ← hslot]
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [eq]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left hL, Nat.mul_dvd_mul_left L⟩

#print axioms position
#print axioms lift
#print axioms rowIff
end Erdos711.ScaledSlots
