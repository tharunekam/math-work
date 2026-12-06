import CoreResidueCover
import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false
namespace A154258.ResidueCertificate
open Nat

/-- A common prime of two positive translated residuals is detected by a residue class
whose modulus divides the difference of their fixed shifts. -/
theorem factor_forces_condition {n a b p : ℕ} (aB : a≤b) (bN : b≤n)
    (pa : p ∣ n-a) (pb : p ∣ n-b) :
    p∣b-a ∧ holds n ⟨p,a%p⟩ := by
  constructor
  · have gap := Nat.dvd_sub pa pb
    rwa [show n-a-(n-b)=b-a by omega] at gap
  · change n%p=a%p
    calc
      n%p=(a+(n-a))%p := congrArg (fun x=>x%p) (by omega)
      _ = a%p := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd pa,Nat.add_zero,Nat.mod_mod]

theorem coprime_of_checked_factors {n a b : ℕ} (aB : a≤b) (bN : b≤n)
    (bad : List Condition)
    (complete : ∀ p, p.Prime → p∣b-a → holds n ⟨p,a%p⟩ → ∃ c∈bad, holds n c)
    (clear : ∀ c∈bad, ¬holds n c) : Coprime (n-a) (n-b) := by
  by_contra hit
  obtain ⟨p,hp,pa,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hit
  obtain ⟨gap,eq⟩ := factor_forces_condition aB bN pa pb
  obtain ⟨c,mem,holdsC⟩ := complete p hp gap eq
  exact clear c mem holdsC

#print axioms accepted_covers
#print axioms factor_forces_condition
#print axioms coprime_of_checked_factors
end A154258.ResidueCertificate
