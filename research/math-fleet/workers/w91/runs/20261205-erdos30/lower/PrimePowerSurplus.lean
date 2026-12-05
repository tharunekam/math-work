import CyclicWindowSurplus
import PrimePowerIntervals

/-! Trimming endpoint strips from a translated finite-field ruler improves the
nearest-prime-power window bound for actual integer Sidon sets. -/

namespace W38.PrimePowerIntervals

theorem field_strip_lower (F : Type*) [Field F] [Finite F] (p L r : ℕ)
    [Fact p.Prime] [CharP F p] (hr : r ≤ L)
    (hL : L+r ≤ (Nat.card F)^2 - 1) :
    Nat.card F * (L+r) ≤ ((Nat.card F)^2 - 1) *
      Finset.maxSidonSubsetCard (Finset.Icc 1 L) + r*r := by
  classical
  let : Fintype (FiniteField.Extension F p 2) := Fintype.ofFinite _
  obtain ⟨horder, S, _, hs, hcard⟩ := W38.BoseChowlaField.quadratic_ruler_data F p
  have hbound : L+r ≤ Nat.card (Additive (FiniteField.Extension F p 2)ˣ) := by
    rwa [horder]
  simpa only [horder, hcard] using
    W38.SingerWindows.cyclic_window_strip_lower S hs L r hr hbound

theorem prime_power_strip_lower (p e L r : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hr : r ≤ L) (hL : L+r ≤ (p^e)^2 - 1) :
    p^e * (L+r) ≤ ((p^e)^2 - 1) * Finset.maxSidonSubsetCard (Finset.Icc 1 L) + r*r := by
  let : Fact p.Prime := ⟨hp⟩
  have hbound : L+r ≤ (Nat.card (GaloisField p e))^2 - 1 := by
    simpa only [GaloisField.card p e he] using hL
  simpa only [GaloisField.card p e he] using
    field_strip_lower (GaloisField p e) p L r hr hbound

/-- At an integer length where averaging over every prime power gives only
a+1 for neighboring powers a and b, an actual translated ruler gives a+2.
The proof works for any integer a between 1 and b−2. -/
theorem extra_mark_inside_gap (p e a : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (ha : 1 ≤ a) (hab : a+2 ≤ p^e) :
    a+2 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((a+1) * p^e - 1)) := by
  let b := p^e
  let L := (a+1)*b-1
  let H := Finset.maxSidonSubsetCard (Finset.Icc 1 L)
  change a+2 ≤ H
  change a+2 ≤ b at hab
  have hb : 0 < b := by omega
  have hLpos : 2 ≤ (a+1)*b := by
    have h := Nat.mul_le_mul_right b (show 1 ≤ a+1 by omega)
    simp only [Nat.one_mul] at h
    omega
  have hlength : L+1 = (a+1)*b := Nat.sub_add_cancel (by omega)
  have hfit : L+1 ≤ b^2-1 := by
    have h := Nat.mul_lt_mul_of_pos_right (show a+1 < b by omega) hb
    rw [hlength, pow_two]
    omega
  have hstrip : b*(L+1) ≤ (b^2-1)*H + 1 := by
    simpa only [Nat.one_mul] using
      (prime_power_strip_lower p e L 1 hp he (by omega) hfit)
  have hpos : 1 ≤ b^2 := by
    have := pow_pos hb 2
    omega
  have htotal : (b^2-1)*(a+1) + (a+1) = b^2*(a+1) := by
    calc
      _ = ((b^2-1)+1)*(a+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hpos]
  have hs : b * ((a+1)*b) = b^2*(a+1) := by ring
  rw [hlength, hs] at hstrip
  by_contra! hbad
  have hsmall := Nat.mul_le_mul_left (b^2-1) (show H ≤ a+1 by omega)
  omega

end W38.PrimePowerIntervals
