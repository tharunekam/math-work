import SeedSuccessorSieveRules53e6

/-! The successor sieve follows from four consequences of the physical product.
The binary component supplies 5. A single component and any two distinct
components divide the unitary product. Ordinary divisors have multiplicity one. -/

namespace Level18ProductLaws

open SeedSuccessorSieve53e6 (IsPrime Ordinary Laws)

structure Components (n : Nat) where
  component : Nat → Nat
  binaryFive : 5 ∣ component 2
  twoDivides : 2 ∣ n
  single : ∀ p, IsPrime p → p ∣ n → component p ∣ 2*n
  pair : ∀ p q, IsPrime p → p ∣ n → IsPrime q → q ∣ n → p ≠ q →
    component p * component q ∣ 2*n
  ordinary : ∀ p, IsPrime p → p ∣ n → p ≠ 2 → p ≠ 53 → component p = p+1
  simple : ∀ r, IsPrime r → r ≠ 2 → r ≠ 53 → ¬ r*r ∣ n

private theorem smallPrime {p : Nat} (hp : SeedSuccessorSieve53e6.trialPrime p = true) :
    IsPrime p := SeedSuccessorSieve53e6.isPrime_of_trialPrime hp

private theorem oddResidue {p : Nat} (hp : IsPrime p) (h2 : p ≠ 2) : p % 2 = 1 := by
  by_cases h0 : p % 2 = 0
  · obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero h0
    rcases hp.2 2 k hk with he | he
    · omega
    · rw [he, Nat.mul_one] at hk
      exact False.elim (h2 hk)
  · omega

private theorem coprimeTwo {a : Nat} (odd : a % 2 = 1) : Nat.Coprime a 2 := by
  change a.gcd 2 = 1
  rw [Nat.gcd_comm, Nat.gcd_rec, odd] <;> decide

/-- The recursive restrictions for actual divisors require only these component
identities from the registered product. -/
theorem laws {n : Nat} (c : Components n) : Laws (fun p => p ∣ n) := by
  have prime2 : IsPrime 2 := smallPrime (by decide +kernel)
  have prime3 : IsPrime 3 := smallPrime (by decide +kernel)
  have prime5 : IsPrime 5 := smallPrime (by decide +kernel)
  have fiveN : 5 ∣ n := (coprimeTwo (by decide : 5 % 2 = 1)).dvd_of_dvd_mul_left
    (Nat.dvd_trans c.binaryFive (c.single 2 prime2 c.twoDivides))
  have six := c.ordinary 5 prime5 fiveN (by decide) (by decide)
  have ordinary (p : Nat) (hp : Ordinary p) (pn : p ∣ n) : c.component p = p+1 :=
    c.ordinary p hp.2.2 pn (by have := hp.1; omega) hp.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro p q hp pn small d
    have pc := ordinary p hp pn
    have large := hp.1
    rcases small with rfl | rfl
    · have dp := c.pair 5 p prime5 fiveN hp.2.2 pn (by omega)
      rw [six, pc] at dp
      have sq := Nat.dvd_trans (Nat.mul_dvd_mul (by decide : 3 ∣ 5+1) d) dp
      exact c.simple 3 prime3 (by decide) (by decide)
        ((coprimeTwo (by decide : (3*3) % 2 = 1)).dvd_of_dvd_mul_left sq)
    · have dp := c.pair 2 p prime2 c.twoDivides hp.2.2 pn (by omega)
      rw [pc] at dp
      have sq := Nat.dvd_trans (Nat.mul_dvd_mul c.binaryFive d) dp
      exact c.simple 5 prime5 (by decide) (by decide)
        ((coprimeTwo (by decide : (5*5) % 2 = 1)).dvd_of_dvd_mul_left sq)
  · intro p q hp pn hq d
    have dp := c.single p hp.2.2 pn
    rw [ordinary p hp pn] at dp
    have large := hq.1
    exact (coprimeTwo (oddResidue hq.2.2 (by omega))).dvd_of_dvd_mul_left (Nat.dvd_trans d dp)
  · intro p r hp pn large other prime square
    have dp := c.single p hp.2.2 pn
    rw [ordinary p hp pn] at dp
    have odd := oddResidue prime (by omega)
    have sqodd : (r*r)%2 = 1 := by rw [Nat.mul_mod, odd]
    exact c.simple r prime (by omega) other
      ((coprimeTwo sqodd).dvd_of_dvd_mul_left (Nat.dvd_trans square dp))

/-- In a seed row the cofactor is squarefree, including at 2 and 53. -/
theorem cofactorFacts {n q d s : Nat} (c : Components n) (hq : Ordinary q) (qn : q ∣ n)
    (residue : q % 4 = 1) (row : q+1 = (2*d)*53^s) (exact53 : ¬ 53^(s+1) ∣ q+1) :
    (¬ 3 ∣ d) ∧ (¬ 5 ∣ d) ∧ (¬ 53 ∣ d) ∧
      (∀ r, IsPrime r → r ∣ d → r ∣ n) ∧ (∀ r, IsPrime r → ¬ r*r ∣ d) := by
  have big := hq.1
  have single := c.single q hq.2.2 qn
  rw [c.ordinary q hq.2.2 qn (by omega) hq.2.1] at single
  have evenPart : 2*d ∣ q+1 := ⟨53^s, row⟩
  have part : d ∣ q+1 := Nat.dvd_trans (Nat.dvd_mul_left d 2) evenPart
  have dn : d ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    (Nat.dvd_trans evenPart single)
  have noTwo : ¬ 2 ∣ d := by
    intro dvd
    have four := Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_refl 2) dvd) evenPart
    omega
  have no53 : ¬ 53 ∣ d := by
    rintro ⟨u,hu⟩
    apply exact53
    refine ⟨2*u, ?_⟩
    rw [row, hu, Nat.pow_succ]
    ac_rfl
  refine ⟨fun dvd => (laws c).noSmall hq qn (Or.inl rfl) (Nat.dvd_trans dvd part),
    fun dvd => (laws c).noSmall hq qn (Or.inr rfl) (Nat.dvd_trans dvd part),
    no53, fun _ _ dvd => Nat.dvd_trans dvd dn, ?_⟩
  intro r prime square
  have rd : r ∣ d := Nat.dvd_trans (Nat.dvd_mul_right r r) square
  have r2 : r ≠ 2 := fun eqn => noTwo (eqn ▸ rd)
  have r53 : r ≠ 53 := fun eqn => no53 (eqn ▸ rd)
  exact c.simple r prime r2 r53 (Nat.dvd_trans square dn)

end Level18ProductLaws
