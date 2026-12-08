import Mathlib
set_option warningAsError true


namespace ResidualEffectiveBound

/-- Denominator and numerator of the Euler product on a list. -/
def denominator : List Nat → Nat
  | [] => 1
  | p :: ps => p * denominator ps

def numerator : List Nat → Nat
  | [] => 1
  | p :: ps => (p+1) * numerator ps

theorem numerator_pos (ps : List Nat) : 0 < numerator ps := by
  induction ps with
  | nil => decide
  | cons p ps ih => exact Nat.mul_pos (by omega) ih

theorem denominator_le (ps : List Nat) : denominator ps ≤ numerator ps := by
  induction ps with
  | nil => exact Nat.le_refl 1
  | cons p ps ih => exact Nat.mul_le_mul (Nat.le_succ p) ih

/-- Integer form of the bound on one minus a product of factors p/(p+1). -/
theorem product_loss (L : Nat) (ps : List Nat) (h : ∀ p ∈ ps, L ≤ p+1) :
    L * numerator ps ≤ L * denominator ps + ps.length * numerator ps := by
  induction ps with
  | nil => simp [numerator, denominator]
  | cons p ps ih =>
    have hp := h p (by simp)
    have hh := ih (fun x hx => h x (by simp [hx]))
    simp only [numerator, denominator, List.length_cons]
    calc
      L * ((p+1)*numerator ps) = p*(L*numerator ps) + L*numerator ps := by
        simp [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm]
      _ ≤ p*(L*denominator ps+ps.length*numerator ps)+(p+1)*numerator ps :=
        Nat.add_le_add (Nat.mul_le_mul_left p hh) (Nat.mul_le_mul_right _ hp)
      _ ≤ L*(p*denominator ps)+(ps.length+1)*((p+1)*numerator ps) := by
        simp [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm]
        omega

private theorem numerator_parameter_gt (D N b : Nat) (ps : List Nat) (hD : 0 < D)
    (bal : D*(b+1)*numerator ps = N*b*denominator ps) : D < N := by
  apply Nat.lt_of_not_ge
  intro hh
  have hle := Nat.mul_le_mul (Nat.mul_le_mul_right b hh) (denominator_le ps)
  have hlt : D*b*numerator ps < D*(b+1)*numerator ps :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self b) hD) (numerator_pos ps)
  omega

/-- A large parameter forces at least one small factor, even allowing repeats. -/
theorem exists_small_factor (D N b : Nat) (ps : List Nat) (hD : 0 < D)
    (hb : 2*N < b+1) (hk : 0 < ps.length)
    (bal : D*(b+1)*numerator ps = N*b*denominator ps) :
    ∃ p ∈ ps, p+1 < 2*N*ps.length := by
  classical
  apply Classical.byContradiction
  intro hn
  have hl : ∀ p ∈ ps, 2*N*ps.length ≤ p+1 := by
    intro p hp
    exact Nat.le_of_not_gt (fun h => hn ⟨p,hp,h⟩)
  have hp := product_loss (2*N*ps.length) ps hl
  have scaled : ps.length*((2*N)*numerator ps) ≤
      ps.length*((2*N)*denominator ps + numerator ps) := by
    simpa only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hp
  have sm := Nat.le_of_mul_le_mul_left scaled hk
  have scaled' : (2*N*b)*numerator ps ≤ (2*(D*(b+1)) + b)*numerator ps := by
    calc
      _ = b*((2*N)*numerator ps) := by ac_rfl
      _ ≤ b*((2*N)*denominator ps + numerator ps) := Nat.mul_le_mul_left b sm
      _ = 2*(N*b*denominator ps) + b*numerator ps := by rw [Nat.mul_add]; ac_rfl
      _ = _ := by rw [← bal, Nat.add_mul]; ac_rfl
  have hineq := Nat.le_of_mul_le_mul_right scaled' (numerator_pos ps)
  have dn := numerator_parameter_gt D N b ps hD bal
  have lhs := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 (show D+1 ≤ N by omega))
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at hineq lhs
  omega

end ResidualEffectiveBound


namespace ResidualEffectiveBound

/-- An explicit uniform bound for the successor parameter with at most `k` factors. -/
def cap : Nat → Nat → Nat
  | 0, N => 2*N
  | k+1, N => 2*N + cap k (2*(k+1)*N*N)

theorem cap_mono (k N M : Nat) (h : N ≤ M) : cap k N ≤ cap k M := by
  induction k generalizing N M with
  | zero => exact Nat.mul_le_mul_left 2 h
  | succ k ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h)
      (ih _ _ (Nat.mul_le_mul (Nat.mul_le_mul_left (2*(k+1)) h) h))

theorem twice_le_cap (k N : Nat) : 2*N ≤ cap k N := by
  cases k with
  | zero => exact Nat.le_refl _
  | succ k => simp only [cap]; omega

/-- Remove one specified occurrence while preserving both product identities. -/
theorem strip_factor {p : Nat} {ps : List Nat} (hp : p ∈ ps) :
    ∃ rest : List Nat, rest.length + 1 = ps.length ∧
      numerator ps = (p+1)*numerator rest ∧ denominator ps = p*denominator rest := by
  induction ps with
  | nil => cases hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with h | h
    · subst x
      exact ⟨xs, rfl, rfl, rfl⟩
    · obtain ⟨rest, hl, hn, hd⟩ := ih h
      refine ⟨x :: rest, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [numerator, hn]; ac_rfl
      · simp only [denominator, hd]; ac_rfl

/-- With zero factors, divisibility forces the stronger bound by `N` itself. -/
theorem empty_parameter_bound (D N b : Nat) (hD : 0 < D)
    (bal : D*(b+1) = N*b) : b+1 ≤ N := by
  rw [Nat.mul_add, Nat.mul_one] at bal
  have dn : D < N := by
    apply Nat.lt_of_not_ge
    intro h
    have le := Nat.mul_le_mul_right b h
    omega
  have le := Nat.mul_le_mul_right b (show D+1 ≤ N by omega)
  rw [Nat.add_mul, Nat.one_mul] at le
  omega

/-- Every exact integer balance with at most `k` residual factors bounds `b+1`. -/
theorem parameter_bound (k D N b : Nat) (ps : List Nat) (hD : 0 < D)
    (hk : ps.length ≤ k)
    (bal : D*(b+1)*numerator ps = N*b*denominator ps) : b+1 ≤ cap k N := by
  induction k generalizing D N b ps with
  | zero =>
    cases ps with
    | nil =>
      simp only [numerator, denominator, Nat.mul_one] at bal
      have hb := empty_parameter_bound D N b hD bal
      simp only [cap]; omega
    | cons x xs => simp only [List.length_cons] at hk; omega
  | succ k ih =>
    by_cases small : b+1 ≤ 2*N
    · exact Nat.le_trans small (twice_le_cap _ _)
    have big : 2*N < b+1 := by omega
    have nonempty : 0 < ps.length := by
      cases ps with
      | nil =>
        simp only [numerator, denominator, Nat.mul_one] at bal
        have hb := empty_parameter_bound D N b hD bal
        omega
      | cons x xs => exact Nat.zero_lt_succ _
    obtain ⟨p, hp, hsmall⟩ := exists_small_factor D N b ps hD big nonempty bal
    obtain ⟨rest, hlen, hn, hd⟩ := strip_factor hp
    have bnext : (D*(p+1))*(b+1)*numerator rest = (N*p)*b*denominator rest := by
      rw [hn, hd] at bal
      calc
        _ = D*(b+1)*((p+1)*numerator rest) := by ac_rfl
        _ = N*b*(p*denominator rest) := bal
        _ = _ := by ac_rfl
    have tailBound := ih (D*(p+1)) (N*p) b rest (Nat.mul_pos hD (Nat.zero_lt_succ p))
      (by omega) bnext
    have hscale := Nat.mul_le_mul_left (2*N) hk
    have hpbound : p ≤ 2*N*(k+1) := by omega
    have hnext : N*p ≤ 2*(k+1)*N*N := by
      calc
        _ ≤ N*(2*N*(k+1)) := Nat.mul_le_mul_left N hpbound
        _ = _ := by ac_rfl
    have lifted := Nat.le_trans tailBound (cap_mono k _ _ hnext)
    simp only [cap]; omega

/-- The stripped dyadic equation in natural numbers bounds the power directly. -/
theorem dyadic_bound (a q j k₀ k : Nat) (ps : List Nat) (hk₀ : 1 ≤ k₀)
    (ha : k₀ ≤ a+1) (hk : ps.length ≤ k)
    (bal : (2^a+1)*numerator ps = 2^(a+1-k₀)*q^j*denominator ps) :
    2^a+1 ≤ cap k (q^j) := by
  have e : (a+1-k₀) + (k₀-1) = a := by omega
  apply parameter_bound k (2^(k₀-1)) (q^j) (2^a) ps (Nat.pow_pos (by decide)) hk
  calc
    _ = 2^(k₀-1)*((2^a+1)*numerator ps) := by ac_rfl
    _ = 2^(k₀-1)*(2^(a+1-k₀)*q^j*denominator ps) := by rw [bal]
    _ = q^j*(2^(a+1-k₀)*2^(k₀-1))*denominator ps := by ac_rfl
    _ = _ := by rw [← Nat.pow_add, e]

end ResidualEffectiveBound


namespace ResidualEffectiveBound

/-- After each removal the numerator bound U is replaced by 2 M U². -/
def envelope (M : Nat) : Nat → Nat → Nat
  | 0, U => U
  | k+1, U => envelope M k (2*M*U*U)

theorem le_envelope (M k U : Nat) (hm : 0 < M) : U ≤ envelope M k U := by
  induction k generalizing U with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    apply Nat.le_trans _ (ih (2*M*U*U))
    cases U with
    | zero => exact Nat.zero_le _
    | succ u =>
      have one : 1 ≤ 2*M := by omega
      have grow := Nat.mul_le_mul (Nat.mul_le_mul_right (u+1) one) (show 1 ≤ u+1 by omega)
      simpa only [Nat.one_mul, Nat.mul_one] using grow

/-- Uniform effective cutoff, with the same recurrence used in the exact search. -/
theorem sharp_parameter_bound (M k U D N b : Nat) (ps : List Nat) (hD : 0 < D)
    (hlen : ps.length ≤ k) (hk : k ≤ M) (hN : N ≤ U)
    (bal : D*(b+1)*numerator ps = N*b*denominator ps) :
    b+1 ≤ 2*envelope M k U := by
  induction k generalizing U D N b ps with
  | zero =>
    exact Nat.le_trans (parameter_bound 0 D N b ps hD hlen bal) (Nat.mul_le_mul_left 2 hN)
  | succ k ih =>
    have hm : 0 < M := by omega
    by_cases small : b+1 ≤ 2*U
    · exact Nat.le_trans small (Nat.mul_le_mul_left 2 (le_envelope M (k+1) U hm))
    have big : 2*N < b+1 := by omega
    have ne : 0 < ps.length := by
      cases ps with
      | nil =>
        simp only [numerator, denominator, Nat.mul_one] at bal
        have cut := empty_parameter_bound D N b hD bal
        omega
      | cons x xs => exact Nat.zero_lt_succ _
    obtain ⟨p, hp, hpbound⟩ := exists_small_factor D N b ps hD big ne bal
    obtain ⟨rs, hl, hnum, hden⟩ := strip_factor hp
    have fac := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN) (Nat.le_trans hlen hk)
    have hle : p ≤ 2*U*M := by omega
    have numerator_bound : N*p ≤ 2*M*U*U := by
      calc
        _ ≤ U*(2*U*M) := Nat.mul_le_mul hN hle
        _ = _ := by ac_rfl
    apply ih (2*M*U*U) (D*(p+1)) (N*p) b rs (Nat.mul_pos hD (by omega))
      (by omega) (by omega) numerator_bound
    rw [hnum, hden] at bal
    calc
      _ = D*(b+1)*((p+1)*numerator rs) := by ac_rfl
      _ = N*b*(p*denominator rs) := bal
      _ = _ := by ac_rfl

end ResidualEffectiveBound


namespace ResidualEffectiveBound

/-- Cross-multiplied endpoints for the least remaining factor in the exact Euler balance. -/
theorem least_factor_interval {G H p : Nat} {ps : List Nat} (hp : p ∈ ps)
    (least : ∀ v ∈ ps, p ≤ v) (bal : G*numerator ps = H*denominator ps) :
    G ≤ (H-G)*p ∧ (H-G)*(p+1) ≤ ps.length*H := by
  have compare : G*numerator ps ≤ H*numerator ps := by
    rw [bal]
    exact Nat.mul_le_mul_left H (denominator_le ps)
  have g_le_h := Nat.le_of_mul_le_mul_right compare (numerator_pos ps)
  have split : (H-G) + G = H := by omega
  constructor
  · obtain ⟨rest, _, hn, hd⟩ := strip_factor hp
    have scaled : (G*(p+1))*numerator rest ≤ (H*p)*numerator rest := by
      calc
        _ = G*numerator ps := by rw [hn]; ac_rfl
        _ = H*denominator ps := bal
        _ = (H*p)*denominator rest := by rw [hd]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left (H*p) (denominator_le rest)
    have cancel := Nat.le_of_mul_le_mul_right scaled (numerator_pos rest)
    have eqn : H*p = (H-G)*p + G*p := by rw [← Nat.add_mul, split]
    rw [Nat.mul_add, Nat.mul_one, eqn] at cancel
    omega
  · have loss := product_loss (p+1) ps (fun v hv => Nat.succ_le_succ (least v hv))
    have scaled : (H*(p+1))*numerator ps ≤ (G*(p+1) + ps.length*H)*numerator ps := by
      calc
        _ = H*((p+1)*numerator ps) := by ac_rfl
        _ ≤ H*((p+1)*denominator ps + ps.length*numerator ps) := Nat.mul_le_mul_left H loss
        _ = (p+1)*(H*denominator ps) + (ps.length*H)*numerator ps := by rw [Nat.mul_add]; ac_rfl
        _ = _ := by rw [← bal, Nat.add_mul (G*(p+1)) (ps.length*H) (numerator ps)]; ac_rfl
    have cancel := Nat.le_of_mul_le_mul_right scaled (numerator_pos ps)
    have eqn : H*(p+1) = (H-G)*(p+1) + G*(p+1) := by rw [← Nat.add_mul, split]
    rw [eqn] at cancel
    omega

/-- Integer ceiling and floor used to enumerate the next least factor. -/
theorem least_factor_division_interval {G H p : Nat} {ps : List Nat} (gap : 0 < H-G)
    (hp : p ∈ ps) (least : ∀ v ∈ ps, p ≤ v) (bal : G*numerator ps = H*denominator ps) :
    (G + (H-G) - 1) / (H-G) ≤ p ∧ p ≤ ps.length*H / (H-G) - 1 := by
  obtain ⟨lo, hi⟩ := least_factor_interval hp least bal
  constructor
  · apply (Nat.div_le_iff_le_mul_add_pred gap).2
    omega
  · have next : p+1 ≤ ps.length*H / (H-G) :=
      (Nat.le_div_iff_mul_le gap).2 (by simpa only [Nat.mul_comm (p+1)] using hi)
    omega

end ResidualEffectiveBound

namespace ResidualCardinality

open ResidualEffectiveBound

/-- List representation preserving the cardinality and both Euler products. -/
theorem list_realization (S : Finset ℕ) : ∃ ps : List ℕ,
    ps.length = S.card ∧ denominator ps = ∏ p ∈ S, p ∧
    numerator ps = ∏ p ∈ S, (1+p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp [denominator], by simp [numerator]⟩
  | @insert p S hp ih =>
    obtain ⟨ps,hlen,hden,hnum⟩ := ih
    refine ⟨p :: ps, ?_, ?_, ?_⟩
    · simp [hp, hlen]
    · simp [hp, denominator, hden]
    · simp [hp, numerator, hnum, Nat.add_comm]

/-- Uniform effective cutoff for the exact residual equation in R4.H1 and R4.H2. -/
theorem effective_finset_bound (a q j k₀ M : ℕ) (S : Finset ℕ)
    (hk : 1 ≤ k₀) (ha : k₀ ≤ a+1) (hcard : S.card ≤ M)
    (bal : (2^a+1) * (∏ p ∈ S, (1+p)) = 2^(a+1-k₀)*q^j*∏ p ∈ S, p) :
    2^a+1 ≤ cap M (q^j) := by
  obtain ⟨ps, hlen, hd, hn⟩ := list_realization S
  apply dyadic_bound a q j k₀ M ps hk ha (hlen.trans_le hcard)
  simpa only [hn, hd] using bal

/-- For a fixed cap M on the residual cardinality, the uniform bound is twice
the Mth iterate of U ↦ 2 M U², starting at q^j. -/
theorem sharp_finset_bound (a q j k₀ M : ℕ) (S : Finset ℕ)
    (hk : 1 ≤ k₀) (ha : k₀ ≤ a+1) (hcard : S.card ≤ M)
    (bal : (2^a+1) * (∏ p ∈ S, (1+p)) = 2^(a+1-k₀)*q^j*∏ p ∈ S, p) :
    2^a+1 ≤ 2*envelope M M (q^j) := by
  obtain ⟨ps, hlen, hd, hn⟩ := list_realization S
  apply sharp_parameter_bound M M (q^j) (2^(k₀-1)) (q^j) (2^a) ps (Nat.pow_pos (by decide))
    (hlen.trans_le hcard) (Nat.le_refl _) (Nat.le_refl _)
  have he : k₀-1 + (a+1-k₀) = a := by omega
  rw [hd, hn, Nat.mul_assoc, bal]
  calc
    _ = (2^(k₀-1)*2^(a+1-k₀))*q^j*(∏ p ∈ S, p) := by ac_rfl
    _ = _ := by rw [← Nat.pow_add, he]; ac_rfl

end ResidualCardinality



namespace ResidualEffectiveBound

/-- Closed form avoiding natural-number subtraction in the power of 2 M. -/
theorem scaled_envelope (M k U : Nat) :
    2*M*envelope M k U = (2*M*U)^(2^k) := by
  induction k generalizing U with
  | zero => simp [envelope]
  | succ k ih =>
    rw [envelope, ih]
    have step : 2*M*(2*M*U*U) = (2*M*U)^2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
    rw [step, ← Nat.pow_mul, Nat.pow_succ]
    congr 1
    omega

/-- Division-free closed upper bound in terms of the fixed numerator and slot count. -/
theorem closed_parameter_bound (M D N b : Nat) (ps : List Nat) (hD : 0 < D)
    (hlen : ps.length ≤ M) (bal : D*(b+1)*numerator ps = N*b*denominator ps) :
    M*(b+1) ≤ (2*M*N)^(2^M) := by
  have hb := sharp_parameter_bound M M N D N b ps hD hlen (Nat.le_refl _) (Nat.le_refl _) bal
  calc
    _ ≤ M*(2*envelope M M N) := Nat.mul_le_mul_left M hb
    _ = 2*M*envelope M M N := by ac_rfl
    _ = _ := scaled_envelope M M N

end ResidualEffectiveBound


namespace ResidualOddCore

open ResidualEffectiveBound

/-- Binary multiplicativity used in @bennybuoy's earlier qualitative proof,
PR #96889. Its arithmetic hypotheses and conclusion are preserved here. -/
private lemma splitCore (a c : ℕ) (ha : a ≠ 0) (hc : Odd c) :
    (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) =
      (1+2^a)*(∏ q ∈ c.primeFactors, (1+q^c.factorization q)) := by
  have hn : c ≠ 0 := by obtain ⟨d, hd⟩ := hc; omega
  have hd : ¬ 2 ∣ c := by obtain ⟨d, hd⟩ := hc; omega
  have hm : 2 ∉ c.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul (by positivity) hn, Nat.primeFactors_prime_pow ha Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert hm]
  simp only [Nat.factorization_mul (by positivity : (2:ℕ)^a ≠ 0) hn,
    Finsupp.add_apply, Nat.prime_two.factorization_pow,
    Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hd, add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hq2 : 2 ≠ q := fun e => hm (e ▸ hq)
  simp [Finsupp.single_eq_of_ne hq2.symm]

/-- Effective cutoff in the original unitary divisor equation for any fixed odd
core. This includes the separate exponent-zero and empty-support cases. -/
theorem odd_core_cutoff (a c M : ℕ) (hc : Odd c) (S : Finset ℕ) (hlen : S.card ≤ M)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    2^a+1 ≤ 2*envelope M M (2*c) := by
  have hcpos : 0 < c := by obtain ⟨d, hd⟩ := hc; omega
  by_cases hzero : a = 0
  · subst a
    simp only [pow_zero, one_add_one_eq_two]
    cases M with
    | zero => simp only [envelope]; omega
    | succ k =>
      have hu := le_envelope (k+1) (k+1) (2*c) (by omega)
      omega
  obtain ⟨ps, hl, hd, hn⟩ := ResidualCardinality.list_realization S
  let D := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hD : 0 < D := Finset.prod_pos fun q _ => by omega
  apply sharp_parameter_bound M M (2*c) D (2*c) (2^a) ps hD
    (hl.trans_le hlen) (Nat.le_refl _) (Nat.le_refl _)
  rw [hd, hn]
  rw [splitCore a c hzero hc] at bal
  change (1+2^a)*D*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p) at bal
  calc
    _ = (1+2^a)*D*(∏ p ∈ S, (1+p)) := by rw [Nat.add_comm 1 (2^a)]; ac_rfl
    _ = _ := by rw [bal]; ac_rfl

/-- For positive M this is a division-free closed cutoff on the binary exponent. -/
theorem odd_core_closed (a c M : ℕ) (hc : Odd c) (S : Finset ℕ) (hlen : S.card ≤ M)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    M*(2^a+1) ≤ (4*M*c)^(2^M) := by
  have hb := odd_core_cutoff a c M hc S hlen bal
  calc
    _ ≤ M*(2*envelope M M (2*c)) := Nat.mul_le_mul_left M hb
    _ = 2*M*envelope M M (2*c) := by ac_rfl
    _ = _ := by
      have hbase : 2*M*(2*c) = 4*M*c := by
        change 2*M*(2*c) = (2*2)*M*c
        ac_rfl
      rw [scaled_envelope, hbase]

end ResidualOddCore

#print axioms ResidualEffectiveBound.scaled_envelope
#print axioms ResidualEffectiveBound.closed_parameter_bound
#print axioms ResidualOddCore.odd_core_cutoff
#print axioms ResidualOddCore.odd_core_closed
