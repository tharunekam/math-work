import ResidualOddChains6070

/-! Repeated supply of an odd prime forces it to be the distinguished prime.
Combining this with the modulus-three obstructions gives explicit forbidden
divisors of an odd exponent in the stripped equation of Erdős 1052. -/

namespace ResidualRepeatedSupply6070

/-- For any exponent, repeated odd supply can only be absorbed at q. -/
theorem repeated_prime {a q j b r : ℕ} (S : Finset ℕ) (hq : q.Prime)
    (pr : ∀ p ∈ S, p.Prime) (hr : r.Prime) (neTwo : r ≠ 2)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    (supply : r*r ∣ (2^a+1)*(∏ p ∈ S, (1+p))) : q = r := by
  by_contra neq
  have ct : r.Coprime 2 := (Nat.coprime_primes hr Nat.prime_two).mpr neTwo
  have cq : r.Coprime q := (Nat.coprime_primes hr hq).mpr (Ne.symm neq)
  have cop : (r*r).Coprime (2^b*q^j) :=
    (ct.pow_right b |>.mul_right (cq.pow_right j)).mul_left
      (ct.pow_right b |>.mul_right (cq.pow_right j))
  rw [bal] at supply
  have sq : Squarefree (∏ p ∈ S, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun x hx y hy hxy => ?_)
      fun x hx => (pr x hx).squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr x hx) (pr y hy)).mpr hxy)
  exact hr.ne_one (Nat.isUnit_iff.mp (sq r (cop.dvd_of_dvd_mul_left supply)))

/-- The prime p is forced at index d. Its successor has a repeated odd factor r
and a distinct prime factor t that is 2 modulo 3. Both would have to equal q. -/
structure Obstruction where
  index : ℕ
  seed : ℕ
  repeated : ℕ
  other : ℕ

def Obstruction.Valid (c : Obstruction) : Prop :=
  c.seed.Prime ∧ c.seed ∣ 2^c.index+1 ∧ c.repeated.Prime ∧ c.repeated ≠ 2 ∧
  c.repeated*c.repeated ∣ 1+c.seed ∧ c.other.Prime ∧ c.other ≠ 2 ∧
  c.other % 3 = 2 ∧ c.other ∣ 1+c.seed ∧ c.repeated ≠ c.other

instance (c : Obstruction) : Decidable c.Valid := by unfold Obstruction.Valid; infer_instance

theorem Obstruction.excludes (c : Obstruction) (valid : c.Valid)
    {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a) (hq : q.Prime)
    (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime) (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬c.index ∣ a := by
  intro div
  obtain ⟨hp, comp, hr, rtwo, square, ht, ttwo, tmod, factor, diff⟩ := valid
  have mem := ResidualOddChains6070.seed_mem S ha div pr supply hp comp
  have step := Finset.dvd_prod_of_mem (fun x : ℕ => 1+x) mem
  have rep := repeated_prime S hq pr hr rtwo bal
    (dvd_mul_of_dvd_right (square.trans step) (2^a+1))
  have other := ResidualOddChains6070.successor_forces S ha hq avoid pr bal mem ht ttwo tmod factor
  exact diff (rep.symm.trans other)

def certificates : List Obstruction :=
  [⟨283, 1699, 5, 17⟩,
   ⟨637, 225499, 5, 11⟩,
   ⟨2353, 155299, 5, 1553⟩,
   ⟨3121, 56179, 53, 5⟩,
   ⟨3283, 19699, 5, 197⟩,
   ⟨3307, 19843, 11, 41⟩,
   ⟨3691, 22147, 7, 113⟩,
   ⟨4699, 479299, 5, 4793⟩,
   ⟨5383, 32299, 5, 17⟩,
   ⟨6163, 36979, 43, 5⟩,
   ⟨6283, 37699, 5, 29⟩,
   ⟨6961, 125299, 5, 179⟩,
   ⟨7561, 136099, 5, 1361⟩,
   ⟨7819, 234571, 13, 347⟩,
   ⟨9769, 410299, 5, 11⟩,
   ⟨11683, 70099, 5, 701⟩]

set_option exponentiation.threshold 12000 in
theorem certificates_checked : certificates.all (fun c => decide c.Valid) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  apply decide_eq_true
  simp only [certificates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold Obstruction.Valid
    exact ⟨by norm_num1, by apply Nat.dvd_of_mod_eq_zero; decide,
      by norm_num1, by decide, by decide, by norm_num1, by decide, by decide, by decide, by decide⟩

/-- All sixteen listed indices are impossible divisors of an odd feasible exponent. -/
theorem excluded_indices {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a) (hq : q.Prime)
    (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime) (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ∀ d ∈ certificates.map Obstruction.index, ¬d ∣ a := by
  intro d hd
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  have good := List.all_eq_true.mp certificates_checked c hc
  exact c.excludes (of_decide_eq_true good) S ha hq avoid pr supply bal

end ResidualRepeatedSupply6070
