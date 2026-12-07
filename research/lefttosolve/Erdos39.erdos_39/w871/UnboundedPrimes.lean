module
prelude
public import PrimeOrderKernel

public section

namespace Erdos39.UnboundedPrimes

open PrimeOrderKernel

private def factorial : Nat → Nat
  | 0 => 1
  | n+1 => factorial n*(n+1)

private theorem factorial_pos (n : Nat) : 0<factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos n)

private theorem dvd_factorial {d : Nat} (hd : 0<d) (n : Nat) (hn : d≤n) : d∣factorial n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : d=n+1
    · subst d; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

/-- A finite descent to a prime divisor using the divisor definition of primality. -/
theorem prime_factor {n : Nat} (hn : 1<n) : ∃ p, 1<p ∧ p∣n ∧ PrimeDivisors p := by
  have descent (b : Nat) : ∀ t : Nat, t≤b → 1<t → ∃ p, 1<p ∧ p∣t ∧ PrimeDivisors p := by
    induction b with
    | zero => intro t ht hpos; omega
    | succ b ih =>
      intro t ht hpos
      by_cases he : ∃ d, 1<d ∧ d<t ∧ d∣t
      · obtain ⟨d,hd,hdt,hdiv⟩ := he
        obtain ⟨p,hp,hpd,prime⟩ := ih d (by omega) hd
        exact ⟨p,hp,Nat.dvd_trans hpd hdiv,prime⟩
      · refine ⟨t,hpos,Nat.dvd_refl t,?_⟩
        intro d hd
        have dp := Nat.pos_of_dvd_of_pos hd (show 0<t by omega)
        have dl := Nat.le_of_dvd (show 0<t by omega) hd
        by_cases one : d=1
        · exact Or.inl one
        · by_cases eq : d=t
          · exact Or.inr eq
          · exact False.elim (he ⟨d,by omega,by omega,hd⟩)
  exact descent n n (Nat.le_refl n) hn

/-- For every bound a strictly larger prime exists, in the exact divisor
form required by the finite Sidon constructions. -/
theorem exists_prime_above (n : Nat) : ∃ p, n<p ∧ 1<p ∧ PrimeDivisors p := by
  have hpos := factorial_pos n
  obtain ⟨p,hp,hd,prime⟩ := prime_factor (n:=factorial n+1) (by omega)
  refine ⟨p,?_,hp,prime⟩
  by_cases h : n<p
  · exact h
  · have hdF := dvd_factorial (d:=p) (by omega) n (by omega)
    have hone : p∣1 := (Nat.dvd_add_iff_right hdF).mpr hd
    have bound := Nat.le_of_dvd (by decide : 0<1) hone
    omega

end Erdos39.UnboundedPrimes
