import SimpleCore
import Windows

namespace OMA.W115.Windows

abbrev ordinaryNum (C : OMA.W115.SimplePart 65537) : ℕ := ∏ p ∈ C.primes, (p+1)
abbrev ordinaryDen (C : OMA.W115.SimplePart 65537) : ℕ := ∏ p ∈ C.primes, p

theorem balance65537 (C : OMA.W115.SimplePart 65537) :
    (2^C.a+1)*(65537^C.e+1)*ordinaryNum C = 2*2^C.a*65537^C.e*ordinaryDen C := by
  simpa only [ordinaryNum, ordinaryDen, pow_succ, Nat.add_comm 1 (65537^C.e),
    mul_comm (2^C.a) 2] using C.balance

theorem ordinaryDen_pos (C : OMA.W115.SimplePart 65537) : 0 < ordinaryDen C :=
  Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun p hp => (C.elementary p hp).1.ne_zero

theorem exceptional_constraint (C : OMA.W115.SimplePart 65537) : 16 ∣ C.e := by
  apply exponent_multiple_sixteen C.primes C.e
  · exact fun p hp hp2 hpz hd => C.close_kernel hp hp2 hpz hd
  · exact C.no_square (q := 3) (by decide) (by decide) (by decide)
  · exact fun p hp q hq hd hd' =>
      C.unique_parent (q := 3) (by decide) (by decide) (by decide) hp hq hd hd'

theorem exceptional_lower (C : OMA.W115.SimplePart 65537) : 16 ≤ C.e := by
  have x := exceptional_constraint C
  have y := C.exponent_ge
  omega

/-- At a=48 the 193,97 chain forces 7² into an ordinary successor. -/
theorem not_48 (C : OMA.W115.SimplePart 65537) : C.a ≠ 48 := by
  intro ha
  have h193 : 193 ∈ C.primes := by
    apply OMA.W115.S_mem (N := {65537}) C.elementary _ C.balance
      (by decide : Nat.Prime 193) (by decide) (by decide)
    · have h : 193 ∣ 2^C.a+1 := by rw [ha]; decide
      exact (h.mul_right _).mul_right _
    · intro q hq hd
      exact Finset.mem_singleton.mpr <|
        (Nat.prime_dvd_prime_iff_eq hq C.exceptional_prime).mp (hq.dvd_of_dvd_pow hd)
  have h97 := C.close_next (q := 97) (by decide) (by decide) (by decide) h193 (by decide)
  apply C.no_square (q := 7) (by decide) (by decide) (by decide)
  have hd : 7^2 ∣ 97+1 := by decide
  exact ((hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) h97)).mul_left _)

theorem two_cases (C : OMA.W115.SimplePart 65537) : C.a = 16 ∨ 80 ≤ C.a := by
  have h := residue_of_valuation C.valuation
  have h' := not_48 C
  omega

theorem window_small (C : OMA.W115.SimplePart 65537) (ha : C.a=16) :
    (2*2^16*65537^16)*ordinaryDen C ≤ ((2^16+1)*(65537^16+1))*ordinaryNum C ∧
    (2^16+1)*ordinaryNum C < (2*2^16)*ordinaryDen C := by
  have hZ : 65537^16 ≤ (65537:ℕ)^C.e :=
    Nat.pow_le_pow_right (by decide) (exceptional_lower C)
  have hA : (2:ℕ)^16 ≤ 2^C.a := by rw [ha]
  have cap : below (2^C.a) (some (2^16)) := by change (2:ℕ)^C.a ≤ 2^16; rw [ha]
  have low := (window (balance65537 C) hA hZ cap (show below (65537^C.e) none from trivial)).1
  have hi := strict_top (balance65537 C) (ordinaryDen_pos C) (by positivity) (by positivity)
    cap (show below (65537^C.e) none from trivial) (Or.inr rfl)
  exact ⟨low, by simpa only [capNum, capDen, mul_one] using hi⟩

theorem window_large (C : OMA.W115.SimplePart 65537) (ha : 80 ≤ C.a) :
    (2*2^80*65537^16)*ordinaryDen C ≤ ((2^80+1)*(65537^16+1))*ordinaryNum C ∧
    ordinaryNum C < 2*ordinaryDen C := by
  have hA : (2:ℕ)^80 ≤ 2^C.a := Nat.pow_le_pow_right (by decide) ha
  have hZ : 65537^16 ≤ (65537:ℕ)^C.e :=
    Nat.pow_le_pow_right (by decide) (exceptional_lower C)
  have capA : below (2^C.a) none := trivial
  have capZ : below (65537^C.e) none := trivial
  have low := (window (balance65537 C) hA hZ capA capZ).1
  have hi := strict_top (balance65537 C) (ordinaryDen_pos C) (by positivity) (by positivity)
    capA capZ (Or.inl rfl)
  exact ⟨low, by simpa only [capNum, capDen, mul_one, one_mul] using hi⟩

end OMA.W115.Windows
