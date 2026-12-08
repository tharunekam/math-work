import lemmas.PrimitiveInertGrowth

namespace PrimitiveSelector

/-- A prime that is three modulo four. -/
abbrev InertPrime := {p : Nat // PrimeByDivisors p ∧ p % 4 = 3}

private theorem primeOfFinite {p : Nat} (hp : 1 < p)
    (check : ∀ d : Fin p, d.val ∣ p → d.val = 1) : PrimeByDivisors p := by
  refine ⟨hp, fun d hd => ?_⟩
  by_cases eq : d = p
  · exact Or.inr eq
  · have le := Nat.le_of_dvd (by omega : 0 < p) hd
    exact Or.inl (check ⟨d, by omega⟩ hd)

def sevenSeed : InertPrime := ⟨7, primeOfFinite (by decide) (by decide), by decide⟩

def thirtyOneSeed : InertPrime := ⟨31, primeOfFinite (by decide) (by decide), by decide⟩

private noncomputable def nextInert (seed : InertPrime) : InertPrime :=
  let h := existsGrowingInertSuccessor seed.property.1 seed.property.2
  let e := Classical.choose_spec h
  ⟨Classical.choose h, e.prime, e.modFour⟩

/-- An infinite chain starting at the given prime. -/
noncomputable def inertChain (seed : InertPrime) : Nat → InertPrime
  | 0 => seed
  | i+1 => nextInert (inertChain seed i)

theorem chainEdge (seed : InertPrime) (i : Nat) :
    InertPrimeEdge (inertChain seed i).val (inertChain seed (i+1)).val :=
  Classical.choose_spec (existsGrowingInertSuccessor
    (inertChain seed i).property.1 (inertChain seed i).property.2)

theorem chainLowerBound (seed : InertPrime) (i : Nat) : seed.val ≤ (inertChain seed i).val := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have growth := (chainEdge seed i).growth
    omega

private theorem orderThree {q : Nat} (hq : 1 < q) (hit : 25^3 % q = 1)
    (noOne : 25 % q ≠ 1) (noTwo : 25^2 % q ≠ 1) :
    ∀ d : Nat, 25^d % q = 1 ↔ 3 ∣ d := by
  intro d
  have repeated : (25^3)^(d/3) % q = 1 := by
    rw [Nat.pow_mod, hit, Nat.one_pow, Nat.mod_eq_of_lt hq]
  have reduced : 25^d % q = 25^(d%3) % q := by
    calc
      _ = ((25^3)^(d/3) * 25^(d%3)) % q := by
        rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
      _ = _ := by rw [Nat.mul_mod, repeated, Nat.one_mul, Nat.mod_mod]
  rw [reduced]
  constructor
  · intro h
    by_cases zero : d % 3 = 0
    · exact Nat.dvd_of_mod_eq_zero zero
    · have cases : d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases cases with one | two
      · exact False.elim (noOne (by simpa [one] using h))
      · exact False.elim (noTwo (by simpa [two] using h))
  · intro h
    rw [Nat.mod_eq_zero_of_dvd h, Nat.pow_zero, Nat.mod_eq_of_lt hq]

theorem threeToSeven : InertPrimeEdge 3 7 :=
  ⟨sevenSeed.property.1, by decide, by decide, by decide,
   orderThree (by decide) (by decide) (by decide) (by decide),
   0, 2232, by decide, by decide, by decide⟩

theorem threeToThirtyOne : InertPrimeEdge 3 31 :=
  ⟨thirtyOneSeed.property.1, by decide, by decide, by decide,
   orderThree (by decide) (by decide) (by decide) (by decide),
   0, 504, by decide, by decide, by decide⟩

theorem uniqueInertParent {p r q : Nat} (first : InertPrimeEdge p q)
    (second : InertPrimeEdge r q) : p = r :=
  Nat.dvd_antisymm ((first.order r).mp ((second.order r).mpr (Nat.dvd_refl r)))
    ((second.order p).mp ((first.order p).mpr (Nat.dvd_refl p)))

theorem inertChainsDisjoint (i j : Nat) :
    (inertChain sevenSeed i).val ≠ (inertChain thirtyOneSeed j).val := by
  induction i generalizing j with
  | zero =>
    have lo := chainLowerBound thirtyOneSeed j
    change 31 ≤ _ at lo
    change 7 ≠ _
    omega
  | succ i ih =>
    cases j with
    | zero =>
      intro eq
      change _ = 31 at eq
      have edge := chainEdge sevenSeed i
      rw [eq] at edge
      have pa := uniqueInertParent edge threeToThirtyOne
      have lo := chainLowerBound sevenSeed i
      change 7 ≤ _ at lo
      omega
    | succ j =>
      intro eq
      have edge := chainEdge sevenSeed i
      rw [eq] at edge
      exact ih j (uniqueInertParent edge (chainEdge thirtyOneSeed j))

private theorem skipFromOrder (seed : InertPrime) {z r : Nat}
    (initial : seed.val ≠ z) (prime : PrimeByDivisors r) (ret : 25^r % z = 1)
    (avoid : ∀ i, (inertChain seed i).val ≠ r) :
    ∀ i, (inertChain seed i).val ≠ z := by
  intro i
  cases i with
  | zero => exact initial
  | succ i =>
    intro eq
    have div := ((chainEdge seed i).order r).mp (by rw [eq]; exact ret)
    rcases prime.2 _ div with one | same
    · have lower := (inertChain seed i).property.1.1
      omega
    · exact avoid i same

/-- Both chains avoid 5, 11, 23 and 47, using their return exponents in turn. -/
theorem chainAvoidsExceptional (seed : InertPrime) (hs : seed.val = 7 ∨ seed.val = 31) (i : Nat) :
    (inertChain seed i).val ≠ 5 ∧ (inertChain seed i).val ≠ 11 ∧
    (inertChain seed i).val ≠ 23 ∧ (inertChain seed i).val ≠ 47 := by
  have no5 (j : Nat) : (inertChain seed j).val ≠ 5 := by
    have lower := chainLowerBound seed j
    omega
  have no11 := skipFromOrder seed (z:=11) (r:=5) (by omega)
    (primeOfFinite (by decide) (by decide)) (by decide) no5
  have no23 := skipFromOrder seed (z:=23) (r:=11) (by omega)
    (primeOfFinite (by decide) (by decide)) (by decide) no11
  have no47 := skipFromOrder seed (z:=47) (r:=23) (by omega)
    (primeOfFinite (by decide) (by decide)) (by decide) no23
  exact ⟨no5 i, no11 i, no23 i, no47 i⟩

private theorem coprimeOfDistinctPrimes {q r : Nat} (hq : PrimeByDivisors q)
    (hr : PrimeByDivisors r) (different : q ≠ r) : q.Coprime r := by
  rcases hq.2 (q.gcd r) (Nat.gcd_dvd_left q r) with unit | eq
  · exact unit
  · have divides : q ∣ r := eq ▸ Nat.gcd_dvd_right q r
    rcases hr.2 q divides with one | same
    · have := hq.1
      omega
    · exact False.elim (different same)

/-- Local target for the channel with c=0 and shift 3. -/
theorem firstChannelUnit (i : Nat) :
    (inertChain sevenSeed i).val.Coprime (9*25^3-1) := by
  let q := (inertChain sevenSeed i).val
  have prime : PrimeByDivisors q := (inertChain sevenSeed i).property.1
  have four : q % 4 = 3 := (inertChain sevenSeed i).property.2
  obtain ⟨_, h11, _, h47⟩ := chainAvoidsExceptional sevenSeed (Or.inl rfl) i
  have c2 := coprimeOfDistinctPrimes (r:=2) prime (primeOfFinite (by decide) (by decide)) (by omega)
  have c11 := coprimeOfDistinctPrimes (r:=11) prime (primeOfFinite (by decide) (by decide)) h11
  have c17 := coprimeOfDistinctPrimes (r:=17) prime (primeOfFinite (by decide) (by decide)) (by omega)
  have c47 := coprimeOfDistinctPrimes (r:=47) prime (primeOfFinite (by decide) (by decide)) h47
  exact Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr ⟨c2.pow_right 4,c11⟩,c17⟩,c47⟩

/-- Local target for the channel with c=1 and shift 2. -/
theorem secondChannelUnit (i : Nat) :
    (inertChain thirtyOneSeed i).val.Coprime (9*25^2-4) := by
  let q := (inertChain thirtyOneSeed i).val
  have prime : PrimeByDivisors q := (inertChain thirtyOneSeed i).property.1
  have four : q % 4 = 3 := (inertChain thirtyOneSeed i).property.2
  have lower := chainLowerBound thirtyOneSeed i
  change 31 ≤ q at lower
  obtain ⟨_, h11, _, _⟩ := chainAvoidsExceptional thirtyOneSeed (Or.inr rfl) i
  have c7 := coprimeOfDistinctPrimes (r:=7) prime sevenSeed.property.1 (by omega)
  have c11 := coprimeOfDistinctPrimes (r:=11) prime (primeOfFinite (by decide) (by decide)) h11
  have c73 := coprimeOfDistinctPrimes (r:=73) prime (primeOfFinite (by decide) (by decide)) (by omega)
  exact Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr ⟨c7,c11⟩,c73⟩

theorem chainIndexLe (seed : InertPrime) {i j : Nat} (le : i ≤ j) :
    (inertChain seed i).val ≤ (inertChain seed j).val := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      exact Nat.le_refl _
    · have before := ih (by omega : i ≤ j)
      have step := (chainEdge seed j).growth
      omega

theorem chainIndexLt (seed : InertPrime) {i j : Nat} (lt : i < j) :
    (inertChain seed i).val < (inertChain seed j).val := by
  have le := chainIndexLe seed (i:=i+1) (j:=j) (by omega)
  have step := (chainEdge seed i).growth
  omega

theorem sameChainCoprime (seed : InertPrime) {i j : Nat} (different : i ≠ j) :
    (inertChain seed i).val.Coprime (inertChain seed j).val := by
  apply coprimeOfDistinctPrimes (inertChain seed i).property.1 (inertChain seed j).property.1
  by_cases lt : i < j
  · have := chainIndexLt seed lt
    omega
  · have := chainIndexLt seed (i:=j) (j:=i) (by omega)
    omega

theorem crossChainCoprime (i j : Nat) :
    (inertChain sevenSeed i).val.Coprime (inertChain thirtyOneSeed j).val :=
  coprimeOfDistinctPrimes (inertChain sevenSeed i).property.1
    (inertChain thirtyOneSeed j).property.1 (inertChainsDisjoint i j)

theorem chainBaseUnit (seed : InertPrime) (hs : 7 ≤ seed.val) (i : Nat) :
    (inertChain seed i).val.Coprime (8*9*5) := by
  let q := (inertChain seed i).val
  have prime : PrimeByDivisors q := (inertChain seed i).property.1
  have lower := chainLowerBound seed i
  change seed.val ≤ q at lower
  have two := coprimeOfDistinctPrimes (r:=2) prime (primeOfFinite (by decide) (by decide)) (by omega)
  have three := coprimeOfDistinctPrimes (r:=3) prime (primeOfFinite (by decide) (by decide)) (by omega)
  have five := coprimeOfDistinctPrimes (r:=5) prime (primeOfFinite (by decide) (by decide)) (by omega)
  exact Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
    ⟨two.pow_right 3, three.pow_right 2⟩,five⟩

end PrimitiveSelector
