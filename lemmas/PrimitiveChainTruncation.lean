import lemmas.PrimitiveInertFactor
import lemmas.PrimitiveSelectorChain

/-! Cut a growing prime sequence at the first strict product crossing. Prime
indices start at zero, and edge i has predecessor p i and successor p (i+1).
At cutoff t the final prime is p (t+1) and the penultimate prime is p t. -/

namespace PrimitiveSelector.Truncation

/-- Prime product through index i, including the initial prime. -/
def primeProduct (p : Nat → Nat) : Nat → Nat
  | 0 => p 0
  | i+1 => primeProduct p i * p (i+1)

/-- Product of the first n edge moduli (so edge zero is counted at n = 1). -/
def edgeProduct (w : Nat → Nat) : Nat → Nat
  | 0 => 1
  | i+1 => edgeProduct w i * w i

/-- The sequence used for each channel adjoins the common initial prime 3. -/
def fromThree (f : Nat → Nat) : Nat → Nat
  | 0 => 3
  | i+1 => f i

private theorem mono_of_steps {f : Nat → Nat} (h : ∀ i, f i ≤ f (i+1))
    {i j : Nat} (hij : i ≤ j) : f i ≤ f j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (ih (by omega)) (h (i+d))

theorem primeProduct_pos {p : Nat → Nat} (hp : ∀ i, 1 < p i) (i : Nat) :
    0 < primeProduct p i := by
  induction i with
  | zero => exact Nat.zero_lt_of_lt (hp 0)
  | succ i ih => exact Nat.mul_pos ih (Nat.zero_lt_of_lt (hp (i+1)))

theorem primeProduct_step {p : Nat → Nat} (hp : ∀ i, 1 < p i) (i : Nat) :
    primeProduct p i < primeProduct p (i+1) := by
  have h := Nat.mul_lt_mul_of_pos_left (hp (i+1)) (primeProduct_pos hp i)
  simpa only [primeProduct, Nat.mul_one] using h

/-- Return the first strict crossing and certify every earlier prefix. -/
theorem first_crossing {p : Nat → Nat} (hp : ∀ i, 1 < p i) (T : Nat)
    (hstart : p 0 ≤ T) :
    ∃ t, (∀ j, j ≤ t → primeProduct p j ≤ T) ∧ T < primeProduct p (t+1) := by
  let f := primeProduct p
  have inc : ∀ i, f i < f (i+1) := primeProduct_step hp
  have lower : ∀ i, i ≤ f i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := inc i; omega
  have seek : ∀ i, T < f i → ∃ t, f t ≤ T ∧ T < f (t+1) := by
    intro i
    induction i with
    | zero => change T < p 0 → _; omega
    | succ i ih =>
      intro hit
      by_cases old : T < f i
      · exact ih old
      · exact ⟨i, by omega, hit⟩
  obtain ⟨t, ht, hit⟩ := seek (T+1) (by have := lower (T+1); omega)
  exact ⟨t, fun j hj => Nat.le_trans (mono_of_steps (fun i => (Nat.le_of_lt (inc i))) hj) ht, hit⟩

/-- The initial pair accounts for the coefficient 3*s in the penultimate
bound. Even an immediate crossing after either of the two seeds is covered. -/
theorem penultimate_bound {p : Nat → Nat} {s T t : Nat}
    (hp : ∀ i, 1 < p i) (p₀ : p 0 = 3) (p₁ : p 1 = s)
    (hs : 3 ≤ s) (small : 3*s*s ≤ T) (before : primeProduct p t ≤ T) :
    3*s*p t ≤ T := by
  cases t with
  | zero => rw [p₀]; exact Nat.le_trans (Nat.mul_le_mul_left (3*s) hs) small
  | succ t =>
    cases t with
    | zero => simpa only [p₁] using small
    | succ j =>
      have first : primeProduct p 1 = 3*s := by simp [primeProduct, p₀, p₁]
      have prod : primeProduct p 1 ≤ primeProduct p (j+1) :=
        mono_of_steps (fun i => (Nat.le_of_lt (primeProduct_step hp i))) (by omega)
      rw [first] at prod
      exact Nat.le_trans (Nat.mul_le_mul_right (p (j+2)) prod) before

/-- The accumulated edge moduli are at most 5^(4*p_t), including the last edge. -/
theorem edgeProduct_bound {p w : Nat → Nat}
    (growth : ∀ i, 2*p i ≤ p (i+1)) (weight : ∀ i, w i ≤ 5^(2*p i)) (t : Nat) :
    edgeProduct w (t+1) ≤ 5^(4*p t) := by
  induction t with
  | zero =>
    simpa only [edgeProduct, Nat.one_mul] using
      Nat.le_trans (weight 0) (Nat.pow_le_pow_right (n:=5) (by decide) (by omega : 2*p 0 ≤ 4*p 0))
  | succ t ih =>
    calc
      edgeProduct w (t+2) ≤ 5^(4*p t) * 5^(2*p (t+1)) :=
        Nat.mul_le_mul ih (weight (t+1))
      _ = 5^(4*p t + 2*p (t+1)) := (Nat.pow_add ..).symm
      _ ≤ 5^(4*p (t+1)) := Nat.pow_le_pow_right (by decide) (by have := growth t; omega)

/-- The two channels together meet the product hypothesis of crt_budget. -/
theorem combined_modulus {M₀ M₁ P₀ P₁ : Nat} (k : Nat)
    (h₀ : M₀ ≤ 5^(4*P₀)) (h₁ : M₁ ≤ 5^(4*P₁)) :
    72*5^(2*k+1)*M₀*M₁ ≤ 72*5^(2*k+1+4*(P₀+P₁)) := by
  calc
    _ ≤ (72*5^(2*k+1)*5^(4*P₀))*5^(4*P₁) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h₀) h₁
    _ = 72*5^(2*k+1+4*(P₀+P₁)) := by
      rw [Nat.mul_assoc 72, Nat.mul_assoc 72, ← Nat.pow_add, ← Nat.pow_add]
      congr 2
      omega

private theorem increasing {p : Nat → Nat} (growth : ∀ i, 2*p i+1 ≤ p (i+1))
    {i j : Nat} (h : i < j) : p i < p j := by
  have step : ∀ n, p n < p (n+1) := fun n => by have := growth n; omega
  exact Nat.lt_of_lt_of_le (step i) (mono_of_steps (fun n => (Nat.le_of_lt (step n))) h)

theorem distinct_coprime {p : Nat → Nat} (hp : ∀ i, PrimeByDivisors (p i))
    (growth : ∀ i, 2*p i+1 ≤ p (i+1)) {i j : Nat} (lt : i < j) :
    (p j).Coprime (p i) := by
  rcases (hp j).2 ((p j).gcd (p i)) (Nat.gcd_dvd_left ..) with one | self
  · exact one
  · have hdiv : p j ∣ p i := self ▸ Nat.gcd_dvd_right (p j) (p i)
    have tooBig := increasing growth lt
    have small := Nat.le_of_dvd (Nat.zero_lt_of_lt (hp i).1) hdiv
    omega

theorem coprime_prefix {p : Nat → Nat} (hp : ∀ i, PrimeByDivisors (p i))
    (growth : ∀ i, 2*p i+1 ≤ p (i+1)) {n j : Nat} (lt : n < j) :
    (p j).Coprime (primeProduct p n) := by
  induction n with
  | zero => exact distinct_coprime hp growth lt
  | succ n ih =>
    exact Nat.coprime_mul_iff_right.mpr ⟨ih (by omega), distinct_coprime hp growth lt⟩

/-- Fold pairwise coprimality against the product of a prefix of edge
moduli, including powers of arbitrary positive or zero degree. -/
theorem coprime_edge_powers {a : Nat} {q e : Nat → Nat} {n : Nat}
    (units : ∀ i, i < n → a.Coprime (q i)) :
    a.Coprime (edgeProduct (fun i => q i ^ e i) n) := by
  induction n with
  | zero => exact Nat.coprime_one_right _
  | succ n ih =>
    exact Nat.coprime_mul_iff_right.mpr
      ⟨ih (fun i hi => units i (by omega)), (units n (Nat.lt_succ_self n)).pow_right _⟩

/-- The next prime power is coprime to all earlier edge powers in its path.
This supplies the natural gcd test used by the coordinate CRT. -/
theorem next_power_coprime {p e : Nat → Nat} (hp : ∀ i, PrimeByDivisors (p i))
    (growth : ∀ i, 2*p i+1 ≤ p (i+1)) (n : Nat) :
    (edgeProduct (fun i => p (i+1) ^ e i) n).Coprime (p (n+1) ^ e n) := by
  apply Nat.Coprime.symm
  apply Nat.Coprime.pow_left
  apply coprime_edge_powers
  intro i hi
  exact distinct_coprime hp growth (by omega)

/-- If all primes in the prefix divide m, their full product divides m. -/
theorem primeProduct_dvd {p : Nat → Nat} (hp : ∀ i, PrimeByDivisors (p i))
    (growth : ∀ i, 2*p i+1 ≤ p (i+1)) {n m : Nat} (all : ∀ i, i ≤ n → p i ∣ m) :
    primeProduct p n ∣ m := by
  induction n with
  | zero => exact all 0 (by decide)
  | succ n ih =>
    exact (coprime_prefix hp growth (Nat.lt_succ_self n)).symm.mul_dvd_of_dvd_of_dvd
      (ih (fun i hi => all i (by omega))) (all (n+1) (Nat.le_refl _))

/-- The tail passed to the already verified chainLcm and edgesForce functions. -/
def segment (p : Nat → Nat) (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => p i :: segment p (i+1) n

private theorem member_dvd_lcm (p : Nat → Nat) (i n j : Nat) (lo : i ≤ j) (hi : j ≤ i+n) :
    p j ∣ Sun.PrimitiveSelector.chainLcm (p i) (segment p (i+1) n) := by
  induction n generalizing i with
  | zero =>
    have eq : i = j := by omega
    subst j
    exact Nat.dvd_refl _
  | succ n ih =>
    change p j ∣ (p i).lcm (Sun.PrimitiveSelector.chainLcm (p (i+1)) (segment p (i+2) n))
    by_cases eq : i = j
    · subst j; exact Nat.dvd_lcm_left ..
    · exact Nat.dvd_trans (ih (i+1) (by omega) (by omega)) (Nat.dvd_lcm_right ..)

private theorem lcm_positive (p : Nat → Nat) (hp : ∀ i, 1 < p i) (i n : Nat) :
    0 < Sun.PrimitiveSelector.chainLcm (p i) (segment p (i+1) n) := by
  induction n generalizing i with
  | zero => exact Nat.zero_lt_of_lt (hp i)
  | succ n ih =>
    exact Nat.lcm_pos (Nat.zero_lt_of_lt (hp i)) (ih (i+1))

theorem product_le_chainLcm {p : Nat → Nat} (hp : ∀ i, PrimeByDivisors (p i))
    (growth : ∀ i, 2*p i+1 ≤ p (i+1)) (n : Nat) :
    primeProduct p n ≤ Sun.PrimitiveSelector.chainLcm (p 0) (segment p 1 n) := by
  exact Nat.le_of_dvd (lcm_positive p (fun i => (hp i).1) 0 n) (primeProduct_dvd hp growth
    (fun i hi => member_dvd_lcm p 0 n i (Nat.zero_le _) (by omega)))

/-- For a chain starting in 3,7 or 3,31, a single cutoff serves all three
purposes: exponent exclusion, the penultimate estimate, and the CRT bound. -/
theorem channel_cutoff {p w : Nat → Nat} {s E : Nat}
    (hp : ∀ i, PrimeByDivisors (p i)) (growth : ∀ i, 2*p i+1 ≤ p (i+1))
    (weight : ∀ i, w i ≤ 5^(2*p i))
    (p₀ : p 0 = 3) (p₁ : p 1 = s) (seed : s = 7 ∨ s = 31) (depth : 6250 ≤ E) :
    ∃ t, (∀ j, j ≤ t → primeProduct p j ≤ E+3) ∧ E+3 < primeProduct p (t+1) ∧
      E+3 < Sun.PrimitiveSelector.chainLcm 3 (segment p 1 (t+1)) ∧
      3*s*p t ≤ E+3 ∧ edgeProduct w (t+1) ≤ 5^(4*p t) := by
  obtain ⟨t, earlier, hit⟩ := first_crossing (fun i => (hp i).1) (E+3) (by omega)
  have sml : 3*s*s ≤ E+3 := by rcases seed with rfl | rfl <;> omega
  have lb : 3 ≤ s := by rcases seed with rfl | rfl <;> decide
  have lc := product_le_chainLcm hp growth (t+1)
  rw [p₀] at lc
  exact ⟨t, earlier, hit, Nat.lt_of_lt_of_le hit lc,
    penultimate_bound (fun i => (hp i).1) p₀ p₁ lb sml (earlier t (Nat.le_refl _)),
    edgeProduct_bound (fun i => by have := growth i; omega) weight t⟩

#print axioms first_crossing
#print axioms penultimate_bound
#print axioms edgeProduct_bound
#print axioms combined_modulus
#print axioms distinct_coprime
#print axioms coprime_prefix
#print axioms coprime_edge_powers
#print axioms next_power_coprime
#print axioms primeProduct_dvd
#print axioms product_le_chainLcm
#print axioms channel_cutoff

end PrimitiveSelector.Truncation
