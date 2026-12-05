import PrimeAPWindow
import SeedWindow
import ResidueData

open Filter
open scoped Topology

namespace A154258.Occupancy

def Occupied (q R s t : ℕ) (A B : ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ x : ℝ in atTop, ∃ ns : Finset ℕ,
    c*x ≤ ns.card*Real.log (B*x) ∧ ∀ n ∈ ns,
      A*x < (n:ℝ) ∧ (n:ℝ) ≤ B*x ∧ 300<n ∧ n%q=R ∧
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ 1<s ∧ 1<t ∧
        (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p+Nat.fib s+Nat.fib t^2=n

theorem occupied_of_fixed_seed {q a R s t : ℕ} (hq : 0<q)
    (hcop : a.Coprime q) (haq : a<q) (hs : 1<s) (ht : 1<t)
    (hpar : Odd (Nat.fib s) ∨ Odd (Nat.fib t))
    (hclass : (a+(Nat.fib s+Nat.fib t^2))%q=R)
    {A B : ℝ} (hA : 0<A) (hAB : A<B) : Occupied q R s t A B :=
  seed_occupancy hq haq hs ht hpar hclass
    (fun _u _v hu huv => exact_residue_prime_window hq hcop haq hu huv) A B hA hAB

/-- These are the even modulus and window of the 94.4 percent certificate
in the original joint-four packet. -/
theorem original_even_window_occupied :
    Occupied Data.modulus Data.evenResidue 6 8 (2228/1000) (2229/1000) := by
  obtain ⟨hq,ha,hcop,hclass⟩ := Data.original_even_seed
  apply occupied_of_fixed_seed hq (show Nat.Coprime Data.evenResidual Data.modulus from hcop) ha
    (by decide) (by decide) (Or.inr ⟨10,by decide⟩)
  · rw [show Nat.fib 6+Nat.fib 8^2=449 by decide]
    exact hclass
  · norm_num
  · norm_num

/-- These are the odd modulus and window of the 96.5 percent certificate
in the original joint-four packet. -/
theorem original_odd_window_occupied :
    Occupied Data.modulus Data.oddResidue 7 10 (1379/1000) (1380/1000) := by
  obtain ⟨hq,ha,hcop,hclass⟩ := Data.original_odd_seed
  apply occupied_of_fixed_seed hq (show Nat.Coprime Data.oddResidual Data.modulus from hcop) ha
    (by decide) (by decide) (Or.inl ⟨6,by decide⟩)
  · rw [show Nat.fib 7+Nat.fib 10^2=3038 by decide]
    exact hclass
  · norm_num
  · norm_num

end A154258.Occupancy

#print axioms A154258.Occupancy.occupied_of_fixed_seed
#print axioms A154258.Occupancy.original_even_window_occupied
#print axioms A154258.Occupancy.original_odd_window_occupied
