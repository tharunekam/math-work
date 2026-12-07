import PrimeBandCover

namespace Fleet687.Rosser.HornerBound

/-- The physical reversed order used by the integer model supplies
the descending-charge hypothesis of the Rosser modulus argument. -/
theorem descending_charges (b x : ℕ) :
    (highPrimes b x).Pairwise (fun p q => primeCharge b x q ≤ primeCharge b x p) := by
  rw [high_rows,List.pairwise_flatMap]
  constructor
  · intro j _
    apply List.pairwise_of_forall_mem_list
    intro p hp q hq
    rw [primeCharge_of_mem (Finset.mem_toList.mp hp),primeCharge_of_mem (Finset.mem_toList.mp hq)]
  · have dec : indices.reverse.Pairwise (fun j k : ℕ => k<j) := by
      rw [List.pairwise_reverse]
      change ((List.range 509).map (fun i => 3+i)).Pairwise (fun j k => j<k)
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun {i k} h => by omega)
    apply dec.imp
    intro j k below p hp q hq
    rw [primeCharge_of_mem (Finset.mem_toList.mp hp),primeCharge_of_mem (Finset.mem_toList.mp hq)]
    omega

theorem physical_charge {b x p : ℕ} (member : p∈highPrimes b x) :
    primeCharge b x p≤512 ∧ p≤2^(primeCharge b x p*b) := by
  rw [high_rows,List.mem_flatMap] at member
  obtain ⟨j,jmem,pmem⟩ := member
  have bound := ((index_interval j).mp (List.mem_reverse.mp jmem)).2
  have site : p∈primeSet b x j := Finset.mem_toList.mp pmem
  rw [primeCharge_of_mem site]
  exact ⟨bound,(Finset.mem_Ioc.mp (Finset.mem_filter.mp site).1).2.trans (min_le_right _ _)⟩

private theorem product_level (charge : ℕ → ℕ) (b : ℕ) (xs : List ℕ)
    (small : ∀ p∈xs, p≤2^(charge p*b)) : xs.prod≤2^(totalCharge charge xs*b) := by
  induction xs with
  | nil => simp [totalCharge]
  | cons p ps ih =>
    have tail := ih (fun q hq => small q (List.mem_cons_of_mem _ hq))
    have front := small p (List.mem_cons_self ..)
    simpa only [List.prod_cons,totalCharge,Nat.add_mul,pow_add] using Nat.mul_le_mul front tail

/-- Each retained term of either alternating divisor polynomial is a physical
squarefree modulus whose size is bounded by the original 1229 grid charges. -/
theorem retained_modulus {b x : ℕ} (stop : Bool) {term : List ℕ}
    (mem : term∈retained stop (levelGate 1229) (primeCharge b x) (highPrimes b x) false 0) :
    term.prod ≤ 2^(1229*b) := by
  have room (_ : false=stop) (p : ℕ) (h : p∈highPrimes b x) : 0+primeCharge b x p≤1229 := by
    have hp := (physical_charge h).1
    omega
  have level := retained_charge_le stop (primeCharge b x) 1229 (highPrimes b x) false 0
    (descending_charges b x) (by decide) room mem
  have subset := (retained_sublist stop (levelGate 1229) (primeCharge b x) (highPrimes b x) false 0 mem).subset
  have size := product_level (primeCharge b x) b term (fun p hp => (physical_charge (subset hp)).2)
  exact size.trans (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.mul_le_mul_right b (by simpa using level)))

private theorem prime_dvd_product (p : ℕ) (prime : p.Prime) (xs : List ℕ)
    (primes : ∀ q∈xs, q.Prime) : p∣xs.prod ↔ p∈xs := by
  induction xs with
  | nil => simp [prime.ne_one]
  | cons q qs ih =>
    rw [List.prod_cons,prime.dvd_mul,Nat.prime_dvd_prime_iff_eq prime (primes q (List.mem_cons_self ..)),
      ih (fun t ht => primes t (List.mem_cons_of_mem _ ht)),List.mem_cons]

/-- Distinct retained terms give distinct actual squarefree divisors. This
is the injection required to count CRT errors by the maximum modulus. -/
theorem retained_products_nodup (b x : ℕ) (stop : Bool) :
    ((retained stop (levelGate 1229) (primeCharge b x) (highPrimes b x) false 0).map List.prod).Nodup := by
  let ps := highPrimes b x
  let charge := primeCharge b x
  have unique := highPrimes_nodup b x
  apply (retained_unique stop (levelGate 1229) charge ps unique false 0).map_on
  intro a ha d hd eq
  have left := retained_sublist stop (levelGate 1229) charge ps false 0 ha
  have right := retained_sublist stop (levelGate 1229) charge ps false 0 hd
  have prime (p : ℕ) (hp : p∈ps) := ((mem_highPrimes b x p).mp hp).1
  apply ordered_subset_ext unique left right
  intro p
  by_cases hp : p.Prime
  · rw [←prime_dvd_product p hp a (fun q h => prime q (left.subset h)),
        ←prime_dvd_product p hp d (fun q h => prime q (right.subset h)),eq]
  · exact ⟨fun h => (hp (prime p (left.subset h))).elim,
           fun h => (hp (prime p (right.subset h))).elim⟩

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.descending_charges
#print axioms Fleet687.Rosser.HornerBound.physical_charge
#print axioms Fleet687.Rosser.HornerBound.retained_modulus
#print axioms Fleet687.Rosser.HornerBound.retained_products_nodup
