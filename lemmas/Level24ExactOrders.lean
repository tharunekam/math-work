import Level24SeedArithmetic

namespace Level24ExactOrders

private theorem pow_reduce {a q m : Nat} (hq : 1 < q)
    (period : a ^ m % q = 1) (e : Nat) :
    a ^ e % q = a ^ (e % m) % q := by
  have power : a ^ (m * (e / m)) % q = 1 := by
    rw [Nat.pow_mul, Nat.pow_mod, period, Nat.one_pow, Nat.mod_eq_of_lt hq]
  calc
    a ^ e % q = a ^ (m * (e / m) + e % m) % q :=
      congrArg (fun t => a ^ t % q) (Nat.div_add_mod e m).symm
    _ = _ := by rw [Nat.pow_add, Nat.mul_mod, power, Nat.one_mul, Nat.mod_mod]

private theorem period_multiple {a q m n : Nat} (hq : 1 < q) (divides : m ∣ n)
    (period : a ^ m % q = 1) : a ^ n % q = 1 := by
  rw [pow_reduce hq period, Nat.mod_eq_zero_of_dvd divides, Nat.pow_zero, Nat.mod_eq_of_lt hq]

private theorem period_gcd {a q : Nat} (hq : 1 < q) (m n : Nat)
    (hm : a ^ m % q = 1) (hn : a ^ n % q = 1) : a ^ Nat.gcd m n % q = 1 := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simpa only [Nat.gcd_zero_left] using hn
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    exact ih ((pow_reduce hq hm n).symm.trans hn) hm

private theorem half_congruence {m e : Nat} (pos : 0 < m) (h : 2 * m ∣ e + m) :
    e % (2 * m) = m := by
  obtain ⟨u, hu⟩ := h
  have hu_pos : 0 < u := by
    cases u with
    | zero => simp only [Nat.mul_zero] at hu; omega
    | succ => omega
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu_pos)
  rw [Nat.mul_succ] at hu
  have he : e = m + 2 * m * v := by omega
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem plus_one_iff_residue {x q : Nat} (hq : 1 < q) :
    q ∣ x + 1 ↔ x % q + 1 = q := by
  have bound := Nat.mod_lt x (Nat.zero_lt_of_lt hq)
  have hmod := Nat.mod_add_mod x q 1
  constructor
  · intro h
    have hh : (x % q + 1) % q = 0 := hmod.trans (Nat.mod_eq_zero_of_dvd h)
    by_cases small : x % q + 1 < q
    · rw [Nat.mod_eq_of_lt small] at hh
      omega
    · omega
  · intro h
    exact Nat.dvd_of_mod_eq_zero (hmod.symm.trans (by rw [h, Nat.mod_self]))

private def scaled (q k u : Nat) : Nat :=
  (Level24SeedArithmetic.squareResidue 53 q k) ^ u % q

private theorem scaled_eq (q k u : Nat) : scaled q k u = 53 ^ (2 ^ k * u) % q := by
  unfold scaled
  rw [Level24SeedArithmetic.squareResidue_eq, ← Nat.pow_mod, ← Nat.pow_mul]

private def orderCheck (p : Nat × Nat) : Bool :=
  decide (0 < p.1 ∧ 2 < p.2) &&
    (scaled p.2 25 p.1 == 1) &&
    (List.range p.1).all (fun v => !(decide (v ∣ p.1)) || scaled p.2 25 v != 1)

set_option maxRecDepth 4096 in
private theorem checkedOrders : Level24SeedArithmetic.seeds.all orderCheck = true := by decide

private theorem order_data {d q : Nat} (mem : (d, q) ∈ Level24SeedArithmetic.seeds) :
    (0 < d ∧ 2 < q) ∧ 53 ^ (2 ^ 25 * d) % q = 1 ∧
    ∀ v, v ∣ d → v < d → 53 ^ (2 ^ 25 * v) % q ≠ 1 := by
  have h := List.all_eq_true.mp checkedOrders (d, q) mem
  simp only [orderCheck, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1.1, (scaled_eq q 25 d).symm.trans h.1.2, ?_⟩
  intro v dv lt
  have hv := List.all_eq_true.mp h.2 v (List.mem_range.mpr lt)
  simpa [dv, scaled_eq] using hv


private theorem divisor_of_two {n : Nat} (h : n ∣ 2) : n = 1 ∨ n = 2 := by
  have bound : n ≤ 2 := Nat.le_of_dvd (by decide) h
  have nz : n ≠ 0 := by
    intro eq
    subst n
    simp at h
  omega

/-- A divisor missing the full binary factor already divides the preceding power. -/
theorem divisor_two_pow_succ (k x : Nat) (hx : x ∣ 2 ^ (k + 1)) :
    x = 2 ^ (k + 1) ∨ x ∣ 2 ^ k := by
  induction k generalizing x with
  | zero =>
    change x ∣ 2 at hx
    rcases divisor_of_two hx with one | two
    · subst x
      exact Or.inr (Nat.one_dvd _)
    · exact Or.inl two
  | succ k ih =>
    rw [Nat.pow_succ] at hx
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hx
    rcases divisor_of_two hb with one | two
    · subst b
      exact Or.inr (by simpa using ha)
    · subst b
      rcases ih a ha with full | small
      · left
        rw [full, Nat.pow_succ 2 (k + 1)]
      · right
        rw [Nat.pow_succ 2 k]
        exact Nat.mul_dvd_mul_right small 2

/-- If a period and its gcd with the candidate order are periods, testing the
half order and every proper divisor carrying its full binary factor forces the
whole candidate order to divide the period. -/
theorem full_dvd_of_periods {P : Nat → Prop} {k d e : Nat} (hd : 0 < d)
    (multiple : ∀ {a b : Nat}, a ∣ b → P a → P b)
    (gcd_period : P e → P (2 ^ (k + 1) * d) → P (Nat.gcd (2 ^ (k + 1) * d) e))
    (he : P e) (hN : P (2 ^ (k + 1) * d))
    (half : ¬ P (2 ^ k * d))
    (proper : ∀ v : Nat, v ∣ d → v < d → ¬ P (2 ^ (k + 1) * v)) :
    2 ^ (k + 1) * d ∣ e := by
  obtain ⟨u, v, hu, hv, fac⟩ :=
    Nat.dvd_mul.mp (Nat.gcd_dvd_left (2 ^ (k + 1) * d) e)
  have pg := gcd_period he hN
  rw [← fac] at pg
  rcases divisor_two_pow_succ k u hu with full | small
  · subst u
    by_cases eq : v = d
    · subst v
      rw [fac]
      exact Nat.gcd_dvd_right _ _
    · have bound := Nat.le_of_dvd hd hv
      exact (proper v hv (by omega) pg).elim
  · exact (half (multiple (Nat.mul_dvd_mul small hv) pg)).elim

/-- These moduli return to the residue one precisely at multiples of the full order. -/
theorem full_order {d q : Nat} (mem : (d, q) ∈ Level24SeedArithmetic.seeds) (e : Nat) :
    53 ^ e % q = 1 ↔ 2 ^ 25 * d ∣ e := by
  obtain ⟨⟨hd, hq⟩, period, proper⟩ := order_data mem
  have hq' : 1 < q := by omega
  refine ⟨fun he => full_dvd_of_periods (P := fun t => 53 ^ t % q = 1) (k := 24) hd
    (fun dv p => period_multiple hq' dv p)
    (fun hp hN => period_gcd hq' _ _ hN hp) he period ?_ proper,
    fun dv => period_multiple hq' dv period⟩
  have half := Level24SeedArithmetic.seed_residue_succ_eq mem
  omega

/-- Each seed divides a unitary numerator at exactly one residue class of exponents. -/
theorem seed_iff_exponent {d q : Nat} (mem : (d, q) ∈ Level24SeedArithmetic.seeds)
    (e : Nat) : q ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * d) = 2 ^ 24 * d := by
  let m := 2 ^ 24 * d
  let N := 2 ^ 25 * d
  obtain ⟨⟨hd, hq⟩, period, _⟩ := order_data mem
  have hq' : 1 < q := by omega
  have hm : 0 < m := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  have hN : N = 2 * m := by
    change 2 ^ 25 * d = 2 * (2 ^ 24 * d)
    rw [← Nat.mul_assoc]
  have half : 53 ^ m % q + 1 = q := Level24SeedArithmetic.seed_residue_succ_eq mem
  change q ∣ 53 ^ e + 1 ↔ e % N = m
  rw [plus_one_iff_residue hq']
  constructor
  · intro h
    have same : 53 ^ e % q = 53 ^ m % q := Nat.add_right_cancel (h.trans half.symm)
    have sum : 53 ^ (e + m) % q = 1 := by
      calc
        53 ^ (e + m) % q = (53 ^ e % q * (53 ^ m % q)) % q := by
          rw [Nat.pow_add, ← Nat.mul_mod]
        _ = (53 ^ m % q * (53 ^ m % q)) % q := by rw [same]
        _ = 53 ^ (m + m) % q := by
          rw [Nat.pow_add]
          exact (Nat.mul_mod _ _ _).symm
        _ = 1 := by
          have twice : m + m = N := by omega
          rw [twice]
          exact period
    have div : N ∣ e + m := (full_order mem (e + m)).mp sum
    rw [hN] at div ⊢
    exact half_congruence hm div
  · intro congr
    change e % (2 ^ 25 * d) = m at congr
    rw [pow_reduce hq' period e, congr]
    exact half

end Level24ExactOrders
