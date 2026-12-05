import UnitarySecondaryBalance

/-! An ordinary supplier forced by the high secondary exponent.
The Fermat quotient at 2 is nonzero modulo the secondary prime. This controls
the binary component even when its exponent is arbitrarily large. -/
namespace UnitarySecondarySupplierBound

open scoped BigOperators

local notation "q₀" => (970157363036161 : ℕ)

private theorem residue_once {z : ℕ} (hz : z % q₀^2 = 172124909739619988396262886842) :
    (z-1).factorization q₀ = 1 := by
  have eq := Nat.div_add_mod z (q₀^2)
  rw [hz] at eq
  have form : z-1 = (q₀^2)*(z/q₀^2) + q₀*177419577789881 := by omega
  have div : q₀ ∣ z-1 := ⟨q₀*(z/q₀^2) + 177419577789881, by rw [form]; ring⟩
  have noSquare : ¬q₀^2 ∣ z-1 := by
    rintro ⟨w, hw⟩
    omega
  have prime := Unitary53Level23.seed_prime
  have nz : z-1 ≠ 0 := by omega
  have lower := (prime.dvd_iff_one_le_factorization nz).mp div
  have upper : ¬2 ≤ (z-1).factorization q₀ :=
    fun bigger => noSquare ((prime.pow_dvd_iff_le_factorization nz).mpr bigger)
  omega

private theorem divides_even_power {x : ℕ} (pos : 0 < x) :
    x+1 ∣ x^(q₀-1)-1 := by
  have initial : x+1 ∣ x^2-1 := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    refine ⟨y, ?_⟩
    have eq : (y+1)^2 = (y+1+1)*y + 1 := by ring
    omega
  have md := Nat.pow_sub_one_mod_pow_sub_one x 2 (q₀-1)
  rw [show (q₀-1)%2 = 0 by decide, pow_zero, Nat.sub_self] at md
  exact initial.trans (Nat.dvd_iff_mod_eq_zero.mpr md)

/-- The binary component supplies at most one more secondary prime than its exponent. -/
theorem binary_multiplicity {a : ℕ} (pos : 0 < a) :
    (2^a+1).factorization q₀ ≤ 1 + a.factorization q₀ := by
  have prime := Unitary53Level23.seed_prime
  letI : Fact (Nat.Prime q₀) := ⟨prime⟩
  let x : ℕ := 2^(q₀-1)
  have big : 1 < x := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by decide : q₀-1 ≠ 0)
  have res : x % (q₀^2) = 172124909739619988396262886842 := by
    change 2^(q₀-1) % (q₀^2) = _
    rw [← Repeated53Levels.powMod_eq (q₀^2) 2 13 (q₀-1) (by decide)]
    decide +kernel
  have once := residue_once res
  have dv : q₀ ∣ x-1 := (prime.dvd_iff_one_le_factorization (Nat.sub_ne_zero_of_lt big)).mpr
    (by rw [once])
  have avoid : ¬q₀ ∣ x := fun h => (by decide : ¬q₀ ∣ 2) (prime.dvd_of_dvd_pow h)
  have lift := padicValNat.pow_sub_pow (x := x) (y := 1)
    (prime.odd_of_ne_two (by decide)) big dv avoid pos.ne'
  simp only [one_pow] at lift
  have bigPower : 1 < x^a := one_lt_pow₀ big pos.ne'
  have sub : 2^a+1 ∣ x^a-1 := by
    change 2^a+1 ∣ (2^(q₀-1))^a-1
    rw [← pow_mul, Nat.mul_comm (q₀-1), pow_mul]
    exact divides_even_power (by positivity)
  have parts := (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) (Nat.sub_ne_zero_of_lt bigPower)).mpr sub
  have bound := parts q₀
  rw [Nat.factorization_def _ prime] at once
  rw [Nat.factorization_def _ prime, Nat.factorization_def _ prime, lift, once] at bound
  simpa only [Nat.factorization_def _ prime] using bound

private theorem least_supplier {p : ℕ} (prime : p.Prime) (odd : Odd p) (supply : q₀ ∣ p+1) :
    7761258904289287 ≤ p := by
  by_contra small
  obtain ⟨j, hj⟩ := odd
  obtain ⟨k, hk⟩ := supply
  have cases : k = 2 ∨ k = 4 ∨ k = 6 := by omega
  rcases cases with rfl | rfl | rfl
  · have eq : p = 1940314726072321 := by omega
    subst p
    rcases (Nat.dvd_prime prime).mp (by decide : 12289 ∣ 1940314726072321) with eq | eq <;> omega
  · have eq : p = 3880629452144643 := by omega
    subst p
    rcases (Nat.dvd_prime prime).mp (by decide : 3 ∣ 3880629452144643) with eq | eq <;> omega
  · have eq : p = 5820944178216965 := by omega
    subst p
    rcases (Nat.dvd_prime prime).mp (by decide : 5 ∣ 5820944178216965) with eq | eq <;> omega

/-- At level 23, unless q^126 divides the product of the two exponent multipliers, a simple odd
prime of n at least 7761258904289287 must supply q from its successor. -/
theorem large_supplier {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : n.factorization 53 = 8388608*t) (odd : Odd t)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = q₀)
    (small : ¬q₀^126 ∣ n.factorization 2*t) :
    ∃ p ∈ n.primeFactors, n.factorization p = 1 ∧ q₀ ∣ p+1 ∧ 7761258904289287 ≤ p := by
  classical
  let F (p : ℕ) := 1 + p^n.factorization p
  let S := (n.primeFactors.erase 53).erase 2
  let R := ∏ p ∈ S, F p
  have positive (p : ℕ) : 0 < F p := by dsimp [F]; positivity
  have rp : 0 < R := Finset.prod_pos (fun p _ => positive p)
  have apos : 0 < n.factorization 2 := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact small (by simp [zero])
  have tpos := odd.pos
  have limit : ¬126 ≤ (n.factorization 2*t).factorization q₀ :=
    fun ge => small ((Unitary53Level23.seed_prime.pow_dvd_iff_le_factorization
      (Nat.mul_ne_zero apos.ne' tpos.ne')).mpr ge)
  rw [Nat.factorization_mul apos.ne' tpos.ne', Finsupp.add_apply] at limit
  have inTwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr apos, h.2.ne'⟩
  have m : 2 ∈ n.primeFactors.erase 53 := Finset.mem_erase.mpr ⟨by decide, inTwo⟩
  have split : F 2 * R = UnitarySecondaryBalance.otherComponents n :=
    Finset.mul_prod_erase (n.primeFactors.erase 53) F m
  have res : n.factorization 53 % 16777216 = 8388608 := by
    obtain ⟨j, hj⟩ := odd
    omega
  obtain ⟨_, squareQ, multiple⟩ := Unitary53SecondExponent.second_exponent_multiple_128 h res cover
  have q := Unitary53Level23.seed_prime
  have repeated := (q.pow_dvd_iff_le_factorization h.2.ne').mp squareQ
  have budget := UnitarySecondaryBalance.balance h level odd
  rw [← split, Nat.factorization_mul (positive 2).ne' rp.ne', Finsupp.add_apply] at budget
  have upper := binary_multiplicity apos
  have same : F 2 = 2^n.factorization 2+1 := Nat.add_comm _ _
  rw [same] at budget
  have div : q₀ ∣ R := (q.dvd_iff_one_le_factorization rp.ne').mpr (by omega)
  have div' : q₀ ∣ ∏ p ∈ S, F p := div
  obtain ⟨p, ps, supplied⟩ := (Prime.dvd_finsetProd_iff q.prime _).mp div'
  obtain ⟨p2, p53s⟩ := Finset.mem_erase.mp ps
  obtain ⟨p53, pn⟩ := Finset.mem_erase.mp p53s
  have pp := Nat.prime_of_mem_primeFactors pn
  have present := (pp.dvd_iff_one_le_factorization h.2.ne').mp (Nat.dvd_of_mem_primeFactors pn)
  have neq : p ≠ q₀ := by
    rintro rfl
    have sq := Nat.dvd_sub supplied (dvd_pow_self q₀ (show n.factorization q₀ ≠ 0 by omega))
    exact q.not_dvd_one (by simpa [F, Nat.add_comm 1] using sq)
  have one : n.factorization p = 1 := by
    by_contra differ
    have square := (pp.pow_dvd_iff_le_factorization h.2.ne').mpr (show 2 ≤ n.factorization p by omega)
    exact (cover p pp p2 square).elim p53 neq
  have next : q₀ ∣ p+1 := by simpa [F, one, Nat.add_comm 1] using supplied
  exact ⟨p, pn, one, next, least_supplier pp (pp.odd_of_ne_two p2) next⟩

/-- Every feasible level-23 configuration satisfies the high-exponent alternative
or has an ordinary supplier above the explicit threshold. -/
theorem ordinary_or_high_exponents {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : n.factorization 53 = 8388608*t) (odd : Odd t)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = q₀) :
    q₀^126 ∣ n.factorization 2*t ∨
      ∃ p ∈ n.primeFactors, n.factorization p = 1 ∧ q₀ ∣ p+1 ∧ 7761258904289287 ≤ p := by
  by_cases high : q₀^126 ∣ n.factorization 2*t
  · exact Or.inl high
  · exact Or.inr (large_supplier h level odd cover high)

end UnitarySecondarySupplierBound
