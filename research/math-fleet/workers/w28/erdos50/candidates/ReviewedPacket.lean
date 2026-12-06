import Mathlib

namespace MathFleet.W28.PrimeWindows

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

/-- Check a balanced block of possible divisors. The recursive depth is logarithmic
    in the number of tested divisors, including during kernel reduction. -/
def window (p : ℕ) : ℕ → ℕ → Bool
  | 0, lo => decide (p % lo ≠ 0)
  | depth + 1, lo =>
      window p depth lo && window p depth (lo + 2^depth)

private theorem window_sound (p depth : ℕ) :
    ∀ lo, window p depth lo = true →
      ∀ d, lo ≤ d → d < lo + 2^depth → p % d ≠ 0 := by
  induction depth with
  | zero =>
    intro lo ok d lower upper
    have eq : d = lo := by
      simp only [pow_zero] at upper
      omega
    subst d
    simpa only [window, decide_eq_true_eq] using ok
  | succ depth ih =>
    intro lo ok d lower upper
    have both : window p depth lo = true ∧
        window p depth (lo + 2^depth) = true := by
      simpa only [window, Bool.and_eq_true] using ok
    by_cases left : d < lo + 2^depth
    · exact ih lo both.1 d lower left
    · apply ih (lo + 2^depth) both.2 d (Nat.le_of_not_gt left)
      rw [pow_succ, Nat.mul_two] at upper
      omega

theorem prime_of_window (p depth : ℕ) (hp : 2 ≤ p)
    (cover : Nat.sqrt p < 2 + 2^depth) (ok : window p depth 2 = true) :
    p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp, ?_⟩
  intro d hd small divides
  exact window_sound p depth 2 ok d hd (lt_of_le_of_lt small cover)
    (Nat.mod_eq_zero_of_dvd divides)

theorem prime1148387 : Nat.Prime 1148387 := by
  apply prime_of_window 1148387 11 <;> decide +kernel

theorem prime15790321 : Nat.Prime 15790321 := by
  apply prime_of_window 15790321 12 <;> decide +kernel

theorem prime83623937 : Nat.Prime 83623937 := by
  apply prime_of_window 83623937 14 <;> decide +kernel

end MathFleet.W28.PrimeWindows

namespace MathFleet.W28.RankTwoArithmetic

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def chosenProduct (a b c d : Bool) : ℕ :=
  (if a then 5 else 1) * (if b then 17 else 1) *
  (if c then 257 else 1) * (if d then 65537 else 1)

def chosenTotient (a b c d : Bool) : ℕ :=
  (if a then 4 else 1) * (if b then 16 else 1) *
  (if c then 256 else 1) * (if d then 65536 else 1)

def parityLoss (q : ℕ) : ℚ :=
  if q % 3 = 1 then 1 / (3*((q:ℚ)-1))
  else (2*(q:ℚ)+1) / (3*((q:ℚ)^2-1))

def hasMargin (D H q : ℕ) : Prop :=
  (3*(D:ℚ)+1)/(4*(D:ℚ)) + 15808/50135805 ≤
    (H:ℚ)/(D:ℚ) * (1 - parityLoss q)

private instance (D H q : ℕ) : Decidable (hasMargin D H q) := by
  unfold hasMargin
  infer_instance

private def factors : Bool → Bool → Bool → Bool → List ℕ
  | false, false, false, false => List.replicate 2 2
  | false, false, false, true => List.replicate 2 2 ++ [13, 19, 199]
  | false, false, true, false => List.replicate 2 2 ++ [193]
  | false, false, true, true => List.replicate 2 2 ++ [11, 1148387]
  | false, true, false, false => List.replicate 2 2 ++ [13]
  | false, true, false, true => List.replicate 2 2 ++ [7, 7, 17053]
  | false, true, true, false => List.replicate 2 2 ++ [29, 113]
  | false, true, true, true => List.replicate 2 2 ++ [5, 13, 41, 61, 1321]
  | true, false, false, false => List.replicate 4 2
  | true, false, false, true => List.replicate 4 2 ++ [61441]
  | true, false, true, false => List.replicate 4 2 ++ [241]
  | true, false, true, true => List.replicate 4 2 ++ [15790321]
  | true, true, false, false => List.replicate 8 2
  | true, true, false, true => List.replicate 8 2 ++ [97, 673]
  | true, true, true, false => List.replicate 16 2
  | true, true, true, true => List.replicate 32 2

/-- The two large factors have a short-depth kernel certificate. Testing their
    names first leaves the ordinary primality decision to the small factors. -/
private def certifiedPrime (p : ℕ) : Prop := p = 1148387 ∨ p = 15790321 ∨ p.Prime

private instance (p : ℕ) : Decidable (certifiedPrime p) := by
  unfold certifiedPrime
  infer_instance

private theorem certifiedPrime_sound {p : ℕ} (h : certifiedPrime p) : p.Prime := by
  rcases h with h | h | h
  · subst p
    exact PrimeWindows.prime1148387
  · subst p
    exact PrimeWindows.prime15790321
  · exact h

private def checkFactors (D H : ℕ) : List ℕ → Bool
  | [] => true
  | p :: tail =>
    if certifiedPrime p ∧ (p = 2 ∨ hasMargin D H p) then checkFactors D H tail else false

private theorem table_ok (a b c d : Bool) :
    (factors a b c d).prod = 3*chosenProduct a b c d+1 ∧
    checkFactors (chosenProduct a b c d) (chosenTotient a b c d) (factors a b c d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem transfer (D H q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (xs : List ℕ) :
    checkFactors D H xs = true → q ∣ xs.prod → hasMargin D H q := by
  induction xs with
  | nil =>
    intro _ h
    have h1 : q ∣ 1 := by simpa using h
    have hle := Nat.le_of_dvd (by decide : 0 < 1) h1
    have hge := hq.two_le
    omega
  | cons p tail ih =>
    intro hc hd
    by_cases hp : certifiedPrime p ∧ (p = 2 ∨ hasMargin D H p)
    · have ht : checkFactors D H tail = true := by simpa [checkFactors, hp] using hc
      have hprod : q ∣ p * tail.prod := by simpa using hd
      rcases hq.dvd_mul.mp hprod with h | h
      · have heq : q = p := (Nat.dvd_prime_two_le (certifiedPrime_sound hp.1) hq.two_le).1 h
        subst p
        exact hp.2.resolve_left hq2
      · exact ih ht h
    · simp [checkFactors, hp] at hc

/-- Covers every odd prime divisor of every one of the 16 products, with the
    smallest rational margin attained by (D,q)=(5570645,97). -/
theorem all_margins (a b c d : Bool) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 3*chosenProduct a b c d+1) :
    hasMargin (chosenProduct a b c d) (chosenTotient a b c d) q := by
  obtain ⟨he,hcheck⟩ := table_ok a b c d
  apply transfer _ _ q hq hq2 _ hcheck
  rw [he]
  exact hd

/-- Repeated squaring works modulo the small witness at each of j steps. -/
private def residue (d : ℕ) : ℕ → ℕ
  | 0 => 2 % d
  | j+1 => (residue d j * residue d j) % d

private theorem residue_correct (d j : ℕ) :
    (2^(2^j) : ℕ) % d = residue d j := by
  induction j with
  | zero => simp [residue]
  | succ j ih =>
    rw [pow_succ (2:ℕ) j, pow_mul, pow_two, Nat.mul_mod, ih] <;> rfl

private def witness : ℕ → ℕ
  | 5 => 641
  | 6 => 274177
  | 7 => 59649589127497217
  | 8 => 1238926361552897
  | 9 => 2424833
  | 10 => 45592577
  | 11 => 319489
  | 12 => 114689
  | 13 => 2710954639361
  | _ => 1

private theorem witnesses_checked (j : ℕ) (hl : 5 ≤ j) (hu : j ≤ 13) :
    1 < witness j ∧ witness j ≤ 2^(min 64 (2^j)) ∧
      (residue (witness j) j + 1) % witness j = 0 := by
  rw [← residue_correct]
  interval_cases j <;> decide +kernel

theorem proper_fermat_divisors (j : ℕ) (hl : 5 ≤ j) (hu : j ≤ 13) :
    ∃ d : ℕ, 1 < d ∧ d < 2^(2^j)+1 ∧ d ∣ 2^(2^j)+1 := by
  obtain ⟨h1,hsmall,hzero⟩ := witnesses_checked j hl hu
  have hpow : (2:ℕ)^(min 64 (2^j)) ≤ 2^(2^j) :=
    Nat.pow_le_pow_right (by decide) (min_le_right _ _)
  refine ⟨witness j, h1, by omega, Nat.dvd_of_mod_eq_zero ?_⟩
  rw [Nat.add_mod, residue_correct, Nat.mod_eq_of_lt h1]
  exact hzero

theorem rank_two_arithmetic :
    (∀ (a b c d : Bool) (q : ℕ), q.Prime → q ≠ 2 →
      q ∣ 3*chosenProduct a b c d+1 →
      hasMargin (chosenProduct a b c d) (chosenTotient a b c d) q) ∧
    (∀ j : ℕ, 5 ≤ j → j ≤ 13 → ∃ d : ℕ,
      1 < d ∧ d < 2^(2^j)+1 ∧ d ∣ 2^(2^j)+1) :=
  ⟨all_margins, proper_fermat_divisors⟩

end MathFleet.W28.RankTwoArithmetic

namespace MathFleet.W28.OrdinaryWitnesses

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

private theorem append_prime (d p : ℕ) (hc : d.Coprime p) (hp : p.Prime) :
    (d * p).totient = d.totient * (p - 1) := by
  rw [Nat.totient_mul hc, Nat.totient_prime hp]

private theorem first_totient : Nat.totient 27874645 = 20905984 := by
  change Nat.totient (5 * 17 * 353 * 929) = _
  rw [append_prime (5 * 17 * 353) 929 (by decide) (by decide +kernel),
    append_prime (5 * 17) 353 (by decide) (by decide +kernel),
    append_prime 5 17 (by decide) (by decide +kernel),
    Nat.totient_prime (show Nat.Prime 5 by decide)] <;> norm_num

private theorem second_totient : Nat.totient 2330987557377365 = 1748240668033024 := by
  change Nat.totient (27874645 * 83623937) = _
  rw [append_prime 27874645 83623937 (by decide) PrimeWindows.prime83623937,
    first_totient] <;> norm_num

/-- For two fresh prime factors, the unit-defect equation becomes a divisor
    equation over the integers. The coprimality assumptions enforce freshness. -/
theorem two_prime_extension (d p q : ℕ) (A : ℤ)
    (hA : A = 4 * (d.totient : ℤ)) (hd : A = 3 * (d : ℤ) + 1)
    (hp : p.Prime) (hq : q.Prime) (hcp : d.Coprime p) (hcq : (d*p).Coprime q) :
    4 * ((d*p*q).totient : ℤ) = 3 * (d : ℤ) * p * q + 1 ↔
      ((p : ℤ) - A) * ((q : ℤ) - A) = A^2 - A + 1 := by
  rw [append_prime (d*p) q hcq hq, append_prime d p hcp hp]
  simp only [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_sub hq.one_lt.le, Nat.cast_one]
  have hd' : 3 * (d : ℤ) = 4 * (d.totient : ℤ) - 1 := by omega
  rw [hA, hd']
  constructor <;> intro h <;> linarith only [h]

/-- The two explicit solutions and the full prime-power factorizations of
    their common values. -/
theorem witness_packet :
    (4 * Nat.totient 27874645 = 3 * 27874645 + 1) ∧
    (4 * Nat.totient 27874645 = 2^18 * 11 * 29) ∧
    (4 * Nat.totient 2330987557377365 = 3 * 2330987557377365 + 1) ∧
    (4 * Nat.totient 2330987557377365 = 2^36 * 11^2 * 29^2) := by
  rw [first_totient, second_totient] <;> decide

end MathFleet.W28.OrdinaryWitnesses

namespace MathFleet.W28.PrefixContraction

/-- A density recurrence at scale h only uses density values at scales at least 2h.
    B supplies the bound above the starting radius. The theorem retains the
    explicit constant max B (C / (1 - k)). -/
theorem dyadic_density_bootstrap (D : ℝ → ℝ) (r B C k : ℝ)
    (hr : 0 < r) (hk : 0 ≤ k) (hk' : k < 1)
    (hlarge : ∀ t : ℝ, r ≤ t → D t ≤ B)
    (hstep : ∀ h : ℝ, 0 < h → h < r →
      D h ≤ C + k * sSup {v : ℝ | ∃ t : ℝ, 2*h ≤ t ∧ v = D t}) :
    ∀ h : ℝ, 0 < h → D h ≤ max B (C / (1-k)) := by
  let K := max B (C / (1-k))
  have hBK : B ≤ K := le_max_left _ _
  have hCK : C / (1-k) ≤ K := le_max_right _ _
  have hfix : C + k*K ≤ K := by
    have h := (div_le_iff₀ (sub_pos.mpr hk')).1 hCK
    nlinarith only [h]
  have hband : ∀ (n : ℕ) (h : ℝ), 0 < h → r ≤ (2:ℝ)^n * h → D h ≤ K := by
    intro n
    induction n with
    | zero =>
      intro h _ hh
      exact (hlarge h (by simpa using hh)).trans hBK
    | succ n ih =>
      intro h hh hscale
      by_cases hb : r ≤ h
      · exact (hlarge h hb).trans hBK
      · have hne : ({v : ℝ | ∃ t : ℝ, 2*h ≤ t ∧ v = D t} : Set ℝ).Nonempty :=
          ⟨D (2*h), 2*h, le_rfl, rfl⟩
        have hsup : sSup {v : ℝ | ∃ t : ℝ, 2*h ≤ t ∧ v = D t} ≤ K := by
          apply csSup_le hne
          intro v hv
          obtain ⟨t,ht,rfl⟩ := hv
          apply ih t (by linarith)
          calc
            r ≤ (2:ℝ)^(n+1)*h := hscale
            _ = (2:ℝ)^n*(2*h) := by rw [pow_succ]; ring
            _ ≤ (2:ℝ)^n*t := mul_le_mul_of_nonneg_left ht (by positivity)
        calc
          D h ≤ C+k*sSup {v : ℝ | ∃ t : ℝ, 2*h ≤ t ∧ v = D t} :=
            hstep h hh (lt_of_not_ge hb)
          _ ≤ C+k*K := add_le_add_left (mul_le_mul_of_nonneg_left hsup hk) C
          _ ≤ K := hfix
  have hpowers (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have hn : 0 ≤ (n:ℝ) := by positivity
      linarith
  intro h hh
  obtain ⟨n,hn⟩ := exists_nat_gt (r / h)
  apply hband n h hh
  apply (div_le_iff₀ hh).1
  have hp := hpowers n
  linarith

/-- The Bonferroni bound may be available only up to arbitrarily small positive
    errors. The left-half density error then vanishes, and the same bound forces
    the error in any other fixed window to vanish. -/
theorem avoidance_error_zero (α H E : ℝ) (hα : (1:ℝ)/2 < α)
    (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hleft : ∀ ε : ℝ, 0 < ε → H ≤ (1/α-1)*H+ε)
    (hwindow : ∀ ε : ℝ, 0 < ε → E ≤ (1/α-1)*H+ε) :
    H = 0 ∧ E = 0 := by
  have remove_error (x y : ℝ) (hyp : ∀ ε : ℝ, 0 < ε → x ≤ y+ε) : x ≤ y := by
    by_contra! h
    have hh := hyp ((x-y)/2) (by linarith)
    linarith
  have hc : 1/α-1 < 1 := by
    have hpos : 0 < α := by linarith
    have hfrac : (1:ℝ)/α < 2 := (div_lt_iff₀ hpos).2 (by linarith)
    linarith
  have hself := remove_error _ _ hleft
  have hzero : H = 0 := by
    by_contra h
    have hp : 0 < H := lt_of_le_of_ne hH (Ne.symm h)
    have hlt := mul_lt_mul_of_pos_right hc hp
    exact (not_lt_of_ge hself) (by simpa only [one_mul] using hlt)
  have he := remove_error _ _ hwindow
  rw [hzero, mul_zero] at he
  exact ⟨hzero, le_antisymm he hE⟩

theorem prefix_contraction :
    (∀ (D : ℝ → ℝ) (r B C k : ℝ), 0 < r → 0 ≤ k → k < 1 →
      (∀ t : ℝ, r ≤ t → D t ≤ B) →
      (∀ h : ℝ, 0 < h → h < r →
        D h ≤ C + k * sSup {v : ℝ | ∃ t : ℝ, 2*h ≤ t ∧ v = D t}) →
      ∀ h : ℝ, 0 < h → D h ≤ max B (C/(1-k))) ∧
    (∀ α H E : ℝ, (1:ℝ)/2 < α → 0 ≤ H → 0 ≤ E →
      (∀ ε : ℝ, 0 < ε → H ≤ (1/α-1)*H+ε) →
      (∀ ε : ℝ, 0 < ε → E ≤ (1/α-1)*H+ε) → H = 0 ∧ E = 0) :=
  ⟨dyadic_density_bootstrap, avoidance_error_zero⟩

end MathFleet.W28.PrefixContraction

namespace MathFleet.W28

theorem reviewed_packet : (type_of% @MathFleet.W28.RankTwoArithmetic.rank_two_arithmetic) ∧ (type_of% @MathFleet.W28.OrdinaryWitnesses.witness_packet) ∧ (type_of% @MathFleet.W28.PrefixContraction.prefix_contraction) :=
  ⟨MathFleet.W28.RankTwoArithmetic.rank_two_arithmetic, MathFleet.W28.OrdinaryWitnesses.witness_packet, MathFleet.W28.PrefixContraction.prefix_contraction⟩

end MathFleet.W28
