import ModularPowerBits
import Mathlib.NumberTheory.LucasPrimality

/-! Base-six Lucas certificate for the prime attaining the sharp ratio
under all 25 registered masks. -/
namespace SierpinskiRatioPrime

abbrev P : ℕ := 2882403784261

private theorem power0 : ((6:ℕ):ZMod P)^(2882403784260:ℕ)=((1:ℕ):ZMod P) :=
  ModularPowerBits.certified (m:=P) (a:=6) (e:=2882403784260) (r:=1) [false,false,true,false,false,false,true,false,false,true,true,false,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true]
    (by decide +kernel) (by decide +kernel)

private theorem power1 : ((6:ℕ):ZMod P)^(1441201892130:ℕ)=((2882403784260:ℕ):ZMod P) :=
  ModularPowerBits.certified (m:=P) (a:=6) (e:=1441201892130) (r:=2882403784260) [false,true,false,false,false,true,false,false,true,true,false,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true]
    (by decide +kernel) (by decide +kernel)

private theorem power2 : ((6:ℕ):ZMod P)^(960801261420:ℕ)=((2749511899444:ℕ):ZMod P) :=
  ModularPowerBits.certified (m:=P) (a:=6) (e:=960801261420) (r:=2749511899444) [false,false,true,true,false,true,true,false,true,true,true,false,false,false,true,true,true,true,true,false,true,true,false,false,false,false,true,false,true,true,false,true,true,true,true,true,true,false,true,true]
    (by decide +kernel) (by decide +kernel)

private theorem power3 : ((6:ℕ):ZMod P)^(576480756852:ℕ)=((2831164890243:ℕ):ZMod P) :=
  ModularPowerBits.certified (m:=P) (a:=6) (e:=576480756852) (r:=2831164890243) [false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,false,false,true,true,true,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,false,false,false,false,true]
    (by decide +kernel) (by decide +kernel)

private theorem power4 : ((6:ℕ):ZMod P)^(411771969180:ℕ)=((180184257349:ℕ):ZMod P) :=
  ModularPowerBits.certified (m:=P) (a:=6) (e:=411771969180) (r:=180184257349) [false,false,true,true,true,false,false,true,false,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true]
    (by decide +kernel) (by decide +kernel)

private theorem power5 : ((6:ℕ):ZMod P)^(262036707660:ℕ)=((1682639160637:ℕ):ZMod P) :=
  ModularPowerBits.certified (m:=P) (a:=6) (e:=262036707660) (r:=1682639160637) [false,false,true,true,false,false,true,false,true,false,false,true,true,false,true,true,false,true,false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,false,true,true,true,true]
    (by decide +kernel) (by decide +kernel)

private theorem power6 : ((6:ℕ):ZMod P)^(221723368020:ℕ)=((1123658828702:ℕ):ZMod P) :=
  ModularPowerBits.certified (m:=P) (a:=6) (e:=221723368020) (r:=1123658828702) [false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,false,false,true,true,true,false,false,true,true]
    (by decide +kernel) (by decide +kernel)

private theorem power7 : ((6:ℕ):ZMod P)^(169553163780:ℕ)=((2346925174350:ℕ):ZMod P) :=
  ModularPowerBits.certified (m:=P) (a:=6) (e:=169553163780) (r:=2346925174350) [false,false,true,false,false,false,false,false,false,true,true,false,true,true,true,true,true,true,true,false,false,true,false,false,false,true,false,true,true,true,true,false,true,true,true,false,false,true]
    (by decide +kernel) (by decide +kernel)

private theorem power8 : ((6:ℕ):ZMod P)^(99393233940:ℕ)=((598341025386:ℕ):ZMod P) :=
  ModularPowerBits.certified (m:=P) (a:=6) (e:=99393233940) (r:=598341025386) [false,false,true,false,true,false,false,false,false,false,true,false,false,true,true,false,false,false,true,true,false,false,true,false,false,false,true,false,false,true,false,false,true,true,true,false,true]
    (by decide +kernel) (by decide +kernel)

private theorem power9 : ((6:ℕ):ZMod P)^(77902804980:ℕ)=((2128144405278:ℕ):ZMod P) :=
  ModularPowerBits.certified (m:=P) (a:=6) (e:=77902804980) (r:=2128144405278) [false,false,true,false,true,true,true,true,true,true,true,false,true,true,true,false,false,true,true,true,true,false,true,false,true,true,false,false,false,true,false,false,false,true,false,false,true]
    (by decide +kernel) (by decide +kernel)

private theorem power10 : ((6:ℕ):ZMod P)^(3286663380:ℕ)=((2513465850924:ℕ):ZMod P) :=
  ModularPowerBits.certified (m:=P) (a:=6) (e:=3286663380) (r:=2513465850924) [false,false,true,false,true,false,true,true,false,false,false,false,false,false,false,true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true]
    (by decide +kernel) (by decide +kernel)

theorem anchor_prime : P.Prime := by
  apply lucas_primality P ((6:ℕ):ZMod P)
  · simpa only [Nat.cast_one] using power0
  · intro q hq div
    have fac : P-1=2*(2*(3*(3*(5*(7*(11*(13*(17*(29*(37*(877))))))))))) := by decide
    rw [fac] at div
    simp only [hq.dvd_mul] at div
    rcases div with h|h|h|h|h|h|h|h|h|h|h|h
    · have e : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
      subst q
      change ((6:ℕ):ZMod P)^(1441201892130:ℕ) ≠ 1
      rw [power1]
      decide +kernel
    · have e : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
      subst q
      change ((6:ℕ):ZMod P)^(1441201892130:ℕ) ≠ 1
      rw [power1]
      decide +kernel
    · have e : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
      subst q
      change ((6:ℕ):ZMod P)^(960801261420:ℕ) ≠ 1
      rw [power2]
      decide +kernel
    · have e : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
      subst q
      change ((6:ℕ):ZMod P)^(960801261420:ℕ) ≠ 1
      rw [power2]
      decide +kernel
    · have e : q=5 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
      subst q
      change ((6:ℕ):ZMod P)^(576480756852:ℕ) ≠ 1
      rw [power3]
      decide +kernel
    · have e : q=7 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
      subst q
      change ((6:ℕ):ZMod P)^(411771969180:ℕ) ≠ 1
      rw [power4]
      decide +kernel
    · have e : q=11 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
      subst q
      change ((6:ℕ):ZMod P)^(262036707660:ℕ) ≠ 1
      rw [power5]
      decide +kernel
    · have e : q=13 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
      subst q
      change ((6:ℕ):ZMod P)^(221723368020:ℕ) ≠ 1
      rw [power6]
      decide +kernel
    · have e : q=17 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
      subst q
      change ((6:ℕ):ZMod P)^(169553163780:ℕ) ≠ 1
      rw [power7]
      decide +kernel
    · have e : q=29 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
      subst q
      change ((6:ℕ):ZMod P)^(99393233940:ℕ) ≠ 1
      rw [power8]
      decide +kernel
    · have e : q=37 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
      subst q
      change ((6:ℕ):ZMod P)^(77902804980:ℕ) ≠ 1
      rw [power9]
      decide +kernel
    · have e : q=877 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
      subst q
      change ((6:ℕ):ZMod P)^(3286663380:ℕ) ≠ 1
      rw [power10]
      decide +kernel

end SierpinskiRatioPrime
