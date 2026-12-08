import Init

/-! Finite prime chains on the completely doubled trajectory.

For an odd prime p = 2m + 1, doubling the residues 1,…,2m produces the
even residues followed by the odd residues. Their product modulo p is
unchanged. Cancelling (2m)! gives Fermat's congruence for base two. -/

namespace PrimePathExamples

private def prod (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => prod f n * f (n+1)

private theorem split (f : Nat → Nat) (a b : Nat) :
    prod f (a + b) = prod f a * prod (fun j => f (a + j)) b := by
  induction b with
  | zero => simp [prod]
  | succ b ih =>
    change prod f (a+b) * f (a+(b+1)) =
      prod f a * (prod (fun j => f (a+j)) b * f (a+(b+1)))
    rw [ih, Nat.mul_assoc]

private theorem scale (f : Nat → Nat) (c n : Nat) :
    prod (fun j => c * f j) n = c ^ n * prod f n := by
  induction n with
  | zero => simp [prod]
  | succ n ih =>
    simp only [prod, ih, Nat.pow_succ]
    ac_rfl

private theorem pairs (n : Nat) :
    prod id (2*n) = prod (fun j => 2*j) n * prod (fun j => 2*j-1) n := by
  induction n with
  | zero => simp [prod]
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    simp only [prod, id_eq, ih]
    rw [show 2*(n+1)-1=2*n+1 by omega, show 2*(n+1)=2*n+1+1 by omega]
    ac_rfl

private theorem congr_prod {p : Nat} (f g : Nat → Nat) (n : Nat)
    (h : ∀ j, 0 < j → j ≤ n → f j % p = g j % p) :
    prod f n % p = prod g n % p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prod]
    rw [Nat.mul_mod, Nat.mul_mod (prod g n), ih (fun j hj h' => h j hj (by omega)),
      h (n+1) (by omega) (by omega)]

private theorem factorial_return (m : Nat) :
    (2^(2*m) * prod id (2*m)) % (2*m+1) = prod id (2*m) % (2*m+1) := by
  let p := 2*m+1
  let even := fun j : Nat => 2*j
  let odd := fun j : Nat => 2*j-1
  have split' : prod even (2*m) = prod even m * prod (fun j => even (m+j)) m := by
    rw [show 2*m = m+m by omega]
    exact split even m m
  have congr' : prod (fun j => even (m+j)) m % p = prod odd m % p := by
    apply congr_prod
    intro j hj _
    have step : even (m+j) = odd j + p := by dsimp [p, even, odd]; omega
    rw [step, Nat.add_mod_right]
  have multiplied : prod even (2*m) % p = prod id (2*m) % p := by
    rw [split', pairs, Nat.mul_mod, congr', Nat.mul_mod (prod (fun j => 2*j) m)]
  have scaled := scale id 2 (2*m)
  exact scaled ▸ multiplied

private theorem coprime_prod {p : Nat} (prime : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (n : Nat) (hn : n < p) : p.Coprime (prod id n) := by
  induction n with
  | zero => simp [prod]
  | succ n ih =>
    have hg := prime (p.gcd (n+1)) (Nat.gcd_dvd_left _ _)
    have hl : p.gcd (n+1) ≤ n+1 := Nat.gcd_le_right p (Nat.succ_pos n)
    have hc : p.Coprime (n+1) := Nat.coprime_iff_gcd_eq_one.mpr (by omega)
    exact (ih (by omega)).mul_right hc

/-- Doubling the nonzero residues of the odd prime permutes them. Cancelling
their product gives the base-two Fermat congruence. -/
theorem fermat_dvd {p : Nat} (hp : 2 < p)
    (prime : ∀ d, d ∣ p → d = 1 ∨ d = p) : p ∣ 2^(p-1) - 1 := by
  have hpodd : p % 2 = 1 := by
    by_cases h : p % 2 = 1
    · exact h
    have hzero : p % 2 = 0 := by omega
    have hs := prime 2 (Nat.dvd_of_mod_eq_zero hzero)
    omega
  let m := p/2
  have halfeq : 2*m = p-1 := by dsimp [m]; omega
  have restore : 2*m+1 = p := by omega
  have hc := coprime_prod prime (2*m) (by omega)
  have congr' := factorial_return m
  rw [restore] at congr'
  have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq congr')
  have rearr : 2^(2*m) * prod id (2*m) - prod id (2*m) = (2^(2*m)-1) * prod id (2*m) := by
    rw [Nat.sub_mul, Nat.one_mul]
  rw [rearr] at hd
  have h := hc.dvd_of_dvd_mul_right hd
  rwa [halfeq] at h

/-- The standard prime-divisor criterion on the positive trajectory. -/
def PrimeVertex (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- A return of two to one modulo p makes p a divisor of this trajectory value. -/
theorem dvd_of_return {p k : Nat} (hp : 1 < p) (h : 2^k % p = 1 % p) :
    p ∣ 2^k * (p-1) + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  calc
    _ = (1 * (p-1) + 1) % p := by
      rw [Nat.add_mod, Nat.add_mod (1 * _), Nat.mul_mod, Nat.mul_mod 1, h]
    _ = 0 := by rw [Nat.one_mul, Nat.sub_add_cancel (by omega), Nat.mod_self]

private theorem pow_return {a p : Nat} (h : a % p = 1 % p) (t : Nat) :
    a^t % p = 1 % p := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih, h, ← Nat.mul_mod, Nat.one_mul]

/-- At every positive multiple of p−1, the original odd prime is a proper
divisor of the doubled trajectory. -/
theorem fermat_return {p : Nat} (prime : PrimeVertex p) (hp : 2 < p) {t : Nat} (ht : 0 < t) :
    p ∣ 2^((p-1)*t)*(p-1)+1 ∧ p < 2^((p-1)*t)*(p-1)+1 ∧
    ¬ PrimeVertex (2^((p-1)*t)*(p-1)+1) := by
  have hf := fermat_dvd hp prime.2
  have hpow : 1 ≤ 2^(p-1) := Nat.two_pow_pos _
  have hmod : 2^(p-1) % p = 1 % p := by
    calc
      _ = (2^(p-1)-1+1) % p := by rw [Nat.sub_add_cancel hpow]
      _ = 1 % p := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hf, Nat.zero_add, Nat.mod_mod]
  have hm : 2^((p-1)*t) % p = 1 % p := by
    rw [Nat.pow_mul]
    exact pow_return hmod t
  have hdvd := dvd_of_return (by omega : 1 < p) hm
  have he : 0 < (p-1)*t := Nat.mul_pos (by omega) ht
  have htwo : (2 : Nat)^1 ≤ 2^((p-1)*t) := Nat.pow_le_pow_right (by decide) he
  have hmul := Nat.mul_le_mul_right (p-1) htwo
  have hlt : p < 2^((p-1)*t)*(p-1)+1 := by
    simp only [Nat.pow_one, Nat.two_mul] at hmul
    omega
  refine ⟨hdvd, hlt, ?_⟩
  intro h
  have disj := h.2 p hdvd
  omega

private theorem least_le (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ k, k ≤ n ∧ P k ∧ ∀ i, i < k → ¬ P i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ex : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hP⟩ := ex
      obtain ⟨k, hk, hPk, hmin⟩ := ih j hj hP
      exact ⟨k, by omega, hPk, hmin⟩
    · exact ⟨n, Nat.le_refl _, h, fun i hi hPi => ex ⟨i, hi, hPi⟩⟩

/-- The first composite occurs after the prime seed and at or before p−1. -/
theorem first_composite {p : Nat} (prime : PrimeVertex p) (hp : 2 < p) :
    ∃ k, 0 < k ∧ k ≤ p-1 ∧ ¬ PrimeVertex (2^k*(p-1)+1) ∧
      ∀ i, i < k → PrimeVertex (2^i*(p-1)+1) := by
  have top : ¬ PrimeVertex (2^(p-1)*(p-1)+1) := by
    simpa only [Nat.mul_one] using (fermat_return prime hp (t := 1) (by decide)).2.2
  obtain ⟨k, hk, hbad, hmin⟩ := least_le (fun i => ¬ PrimeVertex (2^i*(p-1)+1)) (p-1) top
  have hpos : 0 < k := by
    by_cases hz : k = 0
    · have heq : 2^k*(p-1)+1 = p := by rw [hz, Nat.pow_zero, Nat.one_mul]; omega
      exact False.elim (hbad (heq.symm ▸ prime))
    · omega
  exact ⟨k, hpos, hk, hbad, fun i hi => Classical.byContradiction (hmin i hi)⟩

private theorem prime_of_test {p : Nat} (hp : 2 ≤ p)
    (test : ∀ d : Fin p, d.val ∣ p → d.val = 1) : PrimeVertex p := by
  refine ⟨hp, ?_⟩
  intro d hd
  have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
  by_cases he : d = p
  · exact Or.inr he
  · exact Or.inl (test ⟨d, by omega⟩ hd)

/-- The first three vertices from 19 are prime, and the fourth is 145 = 5 · 29. -/
theorem seed19 : PrimeVertex 19 ∧ PrimeVertex (2^1*(19-1)+1) ∧
    PrimeVertex (2^2*(19-1)+1) ∧ ¬ PrimeVertex (2^3*(19-1)+1) := by
  refine ⟨prime_of_test (by decide) (by decide), prime_of_test (by decide) (by decide),
    prime_of_test (by decide) (by decide), ?_⟩
  intro h
  have hf : 5 = 1 ∨ 5 = 145 := h.2 5 (by decide)
  omega

end PrimePathExamples
