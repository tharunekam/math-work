import DensityForbiddenPrime
import DensityFloorSum
import DensityResidueCount

namespace BinaryCofactorDensity

/-- The forbidden primes through 8M which do not divide M. Testing only
divisors through p makes this finite list computable. -/
def newPrimes (M : Nat) : List Nat :=
  (List.range (8*M+1)).filter fun p =>
    decide (2 ≤ p ∧ (∀ d : Fin (p+1), d.val ∣ p → d.val = 1 ∨ d.val = p) ∧
      (p%8 = 5 ∨ p%8 = 7) ∧ ¬ p ∣ M)

theorem mem_newPrimes {M p : Nat} :
    p ∈ newPrimes M ↔ p ≤ 8*M ∧ primeByDivisors p ∧ forbiddenResidue p ∧ ¬ p ∣ M := by
  simp only [newPrimes, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hmax, hmin, htest, hres, hM⟩
    refine ⟨hmax, ⟨hmin, ?_⟩, hres, hM⟩
    intro d hd
    have bound := Nat.le_of_dvd (by omega : 0 < p) hd
    exact htest ⟨d, by omega⟩ hd
  · rintro ⟨hmax, ⟨hmin, htest⟩, hres, hM⟩
    exact ⟨hmax, hmin, fun d hd => htest d.val hd, hres, hM⟩

theorem newPrimes_nodup (M : Nat) : (newPrimes M).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem newPrimes_gt_one {M p : Nat} (hp : p ∈ newPrimes M) : 1 < p :=
  (mem_newPrimes.mp hp).2.1.1

theorem newPrimes_pos {M p : Nat} (hp : p ∈ newPrimes M) : 0 < p :=
  Nat.lt_trans Nat.zero_lt_one (newPrimes_gt_one hp)

theorem newPrimes_odd {M p : Nat} (hp : p ∈ newPrimes M) : p % 2 = 1 := by
  rcases (mem_newPrimes.mp hp).2.2.1 with h | h <;> omega

private theorem coprime_of_prime_not_dvd {p n : Nat}
    (prime : primeByDivisors p) (absent : ¬ p ∣ n) : p.Coprime n := by
  rcases prime.2 (p.gcd n) (Nat.gcd_dvd_left p n) with h | h
  · exact h
  · have hd := Nat.gcd_dvd_right p n
    rw [h] at hd
    exact False.elim (absent hd)

theorem newPrimes_coprime {M p : Nat} (hp : p ∈ newPrimes M) : p.Coprime M :=
  coprime_of_prime_not_dvd (mem_newPrimes.mp hp).2.1 (mem_newPrimes.mp hp).2.2.2

theorem newPrimes_coprime_of_ne {M p q : Nat} (hp : p ∈ newPrimes M)
    (hq : q ∈ newPrimes M) (different : p ≠ q) : p.Coprime q := by
  apply coprime_of_prime_not_dvd (mem_newPrimes.mp hp).2.1
  intro hd
  rcases (mem_newPrimes.mp hq).2.1.2 p hd with h | h
  · have := newPrimes_gt_one hp
    omega
  · exact different h

theorem newPrimes_pairwise (M : Nat) : (newPrimes M).Pairwise Nat.Coprime :=
  List.Pairwise.imp_of_mem (fun hp hq hne => newPrimes_coprime_of_ne hp hq hne)
    (newPrimes_nodup M)

private theorem product_coprime_of_mem {M : Nat} (xs : List Nat)
    (each : ∀ p ∈ xs, p.Coprime M) : xs.prod.Coprime M := by
  induction xs with
  | nil => exact Nat.gcd_one_left M
  | cons a xs ih =>
    exact (each a (by simp)).mul_left (ih (fun p hp => each p (by simp [hp])))

theorem newPrimes_prod_coprime (M : Nat) : (newPrimes M).prod.Coprime M :=
  product_coprime_of_mem _ (fun _ hp => newPrimes_coprime hp)

theorem newPrimes_coprime_prod {M p : Nat} {xs : List Nat} (hp : p ∈ newPrimes M)
    (subset : ∀ q ∈ xs, q ∈ newPrimes M) (outside : p ∉ xs) : p.Coprime xs.prod := by
  apply Nat.Coprime.symm
  apply product_coprime_of_mem
  intro q hq
  apply newPrimes_coprime_of_ne (subset q hq) hp
  intro eq
  exact outside (eq ▸ hq)

private theorem forbidden_class_data {M x : Nat}
    (h : x ∈ (List.range (M*8)).filter (inClass true M)) :
    x < 8*M ∧ x.gcd M = 1 ∧ forbiddenResidue x := by
  obtain ⟨hr, hc⟩ := List.mem_filter.mp h
  obtain ⟨hcop, hclass⟩ := Bool.and_eq_true_iff.mp hc
  have hcx : M.gcd x = 1 := of_decide_eq_true hcop
  have hit : classHit true x = 1 := of_decide_eq_true hclass
  refine ⟨by simpa only [Nat.mul_comm M 8] using List.mem_range.mp hr, ?_, ?_⟩
  · simpa only [Nat.gcd_comm x M] using hcx
  · by_cases bad : x%8 = 5 ∨ x%8 = 7
    · exact bad
    · simp [classHit, bad] at hit

theorem newPrimes_cover (M : Nat) :
    ∀ x ∈ (List.range (M*8)).filter (inClass true M),
      ∃ p ∈ newPrimes M, 0 < p ∧ p ∣ x := by
  intro x hx
  obtain ⟨upper, cop, res⟩ := forbidden_class_data hx
  obtain ⟨p, prime, divides, forbidden, absent⟩ := forbidden_prime_outside x M res cop
  have pos : 0 < x := by rcases res with h | h <;> omega
  have bound := Nat.le_trans (Nat.le_of_dvd pos divides) (Nat.le_of_lt upper)
  exact ⟨p, mem_newPrimes.mpr ⟨bound, prime, forbidden, absent⟩,
    Nat.lt_of_lt_of_le (by decide : 0 < 2) prime.1, divides⟩

theorem newPrimes_floor_sum (M : Nat) (hodd : M % 2 = 1) :
    2 * coprimeCount M ≤ ((newPrimes M).map (fun p => (8*M) / p)).sum := by
  rw [← class_list_length true M hodd]
  apply count_le_floor_sum
  · exact List.Pairwise.filter _ List.nodup_range
  · intro x hx
    obtain ⟨upper, _, res⟩ := forbidden_class_data hx
    refine ⟨?_, Nat.le_of_lt upper⟩
    rcases res with h | h <;> omega
  · exact newPrimes_cover M

#print axioms mem_newPrimes
#print axioms newPrimes_pairwise
#print axioms newPrimes_coprime_prod
#print axioms newPrimes_cover
#print axioms newPrimes_floor_sum

end BinaryCofactorDensity
