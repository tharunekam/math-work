prelude
import TwoOrbitSizes

namespace A154258.ThirdFactor

private theorem least_size_le_six (a b c : Nat) (hn : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : a*b*c ≤ 2*(a*b + a*c + b*c)) : a ≤ 6 := by
  have hp : 0 < b*c := Nat.mul_pos (by omega) (by omega)
  have h₁ : a*b ≤ b*c := calc
    a*b ≤ c*b := Nat.mul_le_mul_right b (by omega)
    _ = b*c := Nat.mul_comm c b
  have h₂ : a*c ≤ b*c := Nat.mul_le_mul_right c hab
  have h : a * (b*c) ≤ 6 * (b*c) := by
    rw [← Nat.mul_assoc a b c]
    omega
  exact Nat.le_of_mul_le_mul_right h hp

private theorem small_divisors {u v : Nat} (h : Allowed u v ∨ Allowed v u) :
    u ∣ 12 ∧ v ∣ 12 := by
  rcases h with h | h <;>
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

private theorem four_alternatives {u v : Nat} (h : Allowed u v ∨ Allowed v u) :
    (u ∣ 6 ∧ v ∣ 6) ∨ ((u = 2 ∨ u = 4) ∧ (v = 2 ∨ v = 4)) := by
  rcases h with h | h <;>
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

private theorem reconstruct {a n v : Nat} (h : n / Nat.gcd a n ∣ v) : n ∣ a*v := by
  have he : Nat.gcd a n * (n / Nat.gcd a n) = n :=
    (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_right a n))
  have hd := Nat.mul_dvd_mul (Nat.gcd_dvd_left a n) h
  simpa only [he] using hd

private theorem four_candidate (n : Nat)
    (hq : n / Nat.gcd 4 n = 2 ∨ n / Nat.gcd 4 n = 4) : n = 8 ∨ n = 16 := by
  have hn : n ≤ 16 := calc
    n = (n / Nat.gcd 4 n) * Nat.gcd 4 n := (Nat.div_mul_cancel (Nat.gcd_dvd_right 4 n)).symm
    _ ≤ 4*4 := Nat.mul_le_mul (by omega) (Nat.gcd_le_left n (by decide))
  have cert : ∀ i : Fin 17, let x := i.val
      x / Nat.gcd 4 x = 2 ∨ x / Nat.gcd 4 x = 4 → x = 8 ∨ x = 16 := by decide
  exact cert ⟨n,by omega⟩ hq

/-- Normalize three exceptional Fibonacci periods by the ordinary stride and
sort their orbit sizes. The union bound and the two-orbit constraint after
preserving the least period force all three normalized sizes to divide 360. -/
theorem three_orbit_sizes_dvd (a b c : Nat) (hn : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : a*b*c ≤ 2*(a*b+a*c+b*c))
    (hpair : Allowed (b / Nat.gcd a b) (c / Nat.gcd a c) ∨
      Allowed (c / Nat.gcd a c) (b / Nat.gcd a b)) :
    a ∣ 360 ∧ b ∣ 360 ∧ c ∣ 360 := by
  have h₁ := least_size_le_six a b c hn hab hbc hu
  by_cases ha : a = 4
  · subst a
    rcases four_alternatives hpair with ⟨hb,hc⟩ | ⟨hb,hc⟩
    · exact ⟨by decide, Nat.dvd_trans (reconstruct hb) (by decide : 4*6 ∣ 360),
        Nat.dvd_trans (reconstruct hc) (by decide : 4*6 ∣ 360)⟩
    · rcases four_candidate b hb with rfl | rfl <;>
        rcases four_candidate c hc with rfl | rfl <;> first | decide | (exfalso; omega)
  · have hm : a * 12 ∣ 360 := by
      have hv : a=1 ∨ a=2 ∨ a=3 ∨ a=5 ∨ a=6 := by omega
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
    have hq := small_divisors hpair
    exact ⟨Nat.dvd_trans (Nat.dvd_mul_right a 12) hm, Nat.dvd_trans (reconstruct hq.1) hm,
      Nat.dvd_trans (reconstruct hq.2) hm⟩

end A154258.ThirdFactor

#print axioms A154258.ThirdFactor.three_orbit_sizes_dvd
