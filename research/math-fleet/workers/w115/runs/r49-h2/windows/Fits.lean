import StateModel
import Concrete

namespace W115Phantom

def smallWindow : Window where
  loN := 2*2^16*65537^16
  loD := (2^16+1)*(65537^16+1)
  hiN := 131072
  hiD := 65537
  capTwo := 16

def largeWindow : Window where
  loN := 2*2^80*65537^16
  loD := (2^80+1)*(65537^16+1)
  hiN := 2
  hiD := 1
  capTwo := 0

end W115Phantom

namespace OMA.W115.Windows

private theorem below_two (C : OMA.W115.SimplePart 65537) : ordinaryNum C < 2*ordinaryDen C := by
  have hi := strict_top (balance65537 C) (ordinaryDen_pos C) (by positivity) (by positivity)
    (show below (2^C.a) none from trivial) (show below (65537^C.e) none from trivial) (Or.inl rfl)
  simpa only [capNum, capDen, mul_one, one_mul] using hi

private theorem prime_not_dvd_den (C : OMA.W115.SimplePart 65537) {q : ℕ}
    (hp : q.Prime) (h : q ∉ C.primes) : ¬ q ∣ ordinaryDen C := by
  intro hd
  obtain ⟨p, hP, hdp⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (C.elementary p hP).1).mp hdp
  exact h hP

theorem prefix_limits (C : OMA.W115.SimplePart 65537) (P : Finset ℕ) (hP : P ⊆ C.primes) :
    padicValNat 2 (∏ p ∈ P, (p+1)) ≤ C.a ∧
    padicValNat 65537 (∏ p ∈ P, (p+1)) + 1 ≤ C.e := by
  have hn : (∏ p ∈ P, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have ht : 2 ∉ C.primes := fun h => (C.elementary 2 h).2 rfl
  apply prefix_exponents (residue_of_valuation C.valuation) C.balance hn (ordinaryDen_pos C).ne'
    (prime_not_dvd_den C Nat.prime_two ht) (prime_not_dvd_den C C.exceptional_prime C.disjoint)
  exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p+1) hP

theorem smallFits (C : OMA.W115.SimplePart 65537) (ha : C.a = 16) :
    OMA.W115.SimplePart.Fits C W115Phantom.smallWindow := by
  obtain ⟨lo,hi⟩ := window_small C ha
  refine ⟨lo, hi.le, below_two C, ?_⟩
  intro P hP _ hd
  have hn : (∏ p ∈ P, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  change (2:ℕ)^17 ∣ ∏ p ∈ P, (p+1) at hd
  have hb := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hd
  rw [Nat.factorization_def _ Nat.prime_two] at hb
  have hbound := (prefix_limits C P hP).1
  rw [ha] at hbound
  omega

theorem largeFits (C : OMA.W115.SimplePart 65537) (ha : 80 ≤ C.a) :
    OMA.W115.SimplePart.Fits C W115Phantom.largeWindow := by
  obtain ⟨lo,hi⟩ := window_large C ha
  refine ⟨lo, ?_, hi, ?_⟩
  · change 1*ordinaryNum C ≤ 2*ordinaryDen C
    simpa only [one_mul] using hi.le
  · intro _ _ h
    exact (Nat.lt_irrefl 0 h).elim

end OMA.W115.Windows
