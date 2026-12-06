import Mathlib
import W28Goal

namespace W28.QuantitativeRankGap

/-- Numerator and denominator of the product of the first n Euler factors,
    without reducing the fraction. -/
def numerator (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => numerator p n * (p n - 1)

def denominator (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => denominator p n * p n

noncomputable def ratio (p : ℕ → ℕ) (n : ℕ) : ℝ :=
  (numerator p n : ℝ) / (denominator p n : ℝ)

private theorem den_pos {p : ℕ → ℕ} (hp : ∀ i, 2 ≤ p i) (n : ℕ) :
    0 < denominator p n := by
  induction n with
  | zero => simp [denominator]
  | succ i ih =>
    exact Nat.mul_pos ih (lt_of_lt_of_le (by decide : 0 < 2) (hp i))

private theorem ratio_le_one {p : ℕ → ℕ} (hp : ∀ i, 2 ≤ p i) (n : ℕ) :
    ratio p n ≤ 1 := by
  have h : numerator p n ≤ denominator p n := by
    induction n with
    | zero => simp [numerator, denominator]
    | succ i ih => exact Nat.mul_le_mul ih (Nat.sub_le _ _)
  exact (div_le_one (by exact_mod_cast den_pos hp n :
    (0 : ℝ) < denominator p n)).2 (by exact_mod_cast h)

private theorem ratio_step {p : ℕ → ℕ} (hp : ∀ i, 2 ≤ p i) (n : ℕ) :
    ratio p (n+1) = ratio p n - ratio p n / (p n : ℝ) := by
  have hp0 : (0 : ℝ) < p n := by exact_mod_cast (show 0 < p n by have := hp n; omega)
  have hd0 : (0 : ℝ) < denominator p n := by exact_mod_cast den_pos hp n
  have hp1 : 1 ≤ p n := le_trans (by decide : 1 ≤ 2) (hp n)
  simp only [ratio, numerator, denominator, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
  field_simp [ne_of_gt hp0, ne_of_gt hd0] <;> ring

private theorem tail_distance {p : ℕ → ℕ} (hp : ∀ i, 2 ≤ p i)
    (hs : Monotone p) (j k : ℕ) :
    |ratio p j - ratio p (j+k)| ≤ (k : ℝ) / (p j : ℝ) := by
  have pj : (0 : ℝ) < p j := by exact_mod_cast (show 0 < p j by have := hp j; omega)
  induction k with
  | zero => simp
  | succ k ih =>
    have pt : (p j : ℝ) ≤ p (j+k) := by exact_mod_cast hs (show j ≤ j+k by omega)
    have hg : 0 ≤ ratio p (j+k) := by unfold ratio; positivity
    have step : |ratio p (j+k) / (p (j+k) : ℝ)| ≤ 1 / (p j : ℝ) := by
      rw [abs_of_nonneg (div_nonneg hg (le_trans pj.le pt))]
      exact (div_le_div_of_nonneg_right (ratio_le_one hp _) (le_trans pj.le pt)).trans
        (one_div_le_one_div_of_le pj pt)
    calc
      |ratio p j - ratio p (j + (k+1))| =
         |(ratio p j - ratio p (j+k)) + ratio p (j+k) / (p (j+k) : ℝ)| := by
           rw [Nat.add_succ, ratio_step hp]; congr 1 <;> ring
      _ ≤ |ratio p j - ratio p (j+k)| + |ratio p (j+k) / (p (j+k) : ℝ)| :=
        abs_add_le _ _
      _ ≤ (k : ℝ) / (p j : ℝ) + 1 / (p j : ℝ) := add_le_add ih step
      _ = ((k+1 : ℕ) : ℝ) / (p j : ℝ) := by push_cast; ring

private theorem prefix_gap {p : ℕ → ℕ} (hp : ∀ i, 2 ≤ p i) {a : ℤ} {b : ℕ}
    (hb : 0 < b) (i : ℕ)
    (hn : (b : ℤ) * numerator p i ≠ a * denominator p i) :
    1 ≤ |ratio p i - (a : ℝ) / b| * ((b : ℝ) * denominator p i) := by
  have hi : (1 : ℤ) ≤ |(b : ℤ)*numerator p i - a*denominator p i| := by
    have hz := sub_ne_zero.mpr hn
    rcases lt_or_gt_of_ne hz with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  have hreal : (1 : ℝ) ≤ |(b : ℝ)*numerator p i - (a : ℝ)*denominator p i| := by
    exact_mod_cast hi
  have db : (0 : ℝ) < denominator p i := by exact_mod_cast den_pos hp i
  have bp : (0 : ℝ) < b := by exact_mod_cast hb
  have eqn : (b : ℝ)*numerator p i - (a : ℝ)*denominator p i =
      (ratio p i - (a : ℝ)/b) * ((b : ℝ)*denominator p i) := by
    unfold ratio
    field_simp [ne_of_gt bp, ne_of_gt db] <;> ring
  rwa [eqn, abs_mul, abs_of_pos (mul_pos bp db)] at hreal

private def bound (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => c * bound c n * bound c n

private theorem bound_closed (c n : ℕ) : bound c n = c^(2^n-1) := by
  induction n with
  | zero => simp [bound]
  | succ n ih =>
    have hpos : 0 < 2^n := by positivity
    have he : 2^(n+1)-1 = (1+(2^n-1))+(2^n-1) := by rw [pow_succ]; omega
    change c * bound c n * bound c n = c ^ (2 ^ (n + 1) - 1)
    rw [ih, he, pow_add, pow_add, pow_one]

/-- Every sorted finite list of prime bases is covered: extend it constantly
    after the final entry. The proof in fact allows all integer bases ≥ 2,
    including repetitions. The numerator test includes the empty prefix. -/
theorem gap_of_nonzero_prefixes (p : ℕ → ℕ) (hp : ∀ i, 2 ≤ p i) (hs : Monotone p)
    (a : ℤ) (b r : ℕ) (hb : 0 < b) (hr : 0 < r)
    (hne : ∀ i ≤ r, (b : ℤ)*numerator p i ≠ a*denominator p i) :
    1 ≤ |ratio p r - (a : ℝ)/b| * ((2*b : ℕ) : ℝ) *
      (((2*b*r)^(2^r-1) : ℕ) : ℝ) := by
  let c := 2*b*r
  let delta := |ratio p r - (a : ℝ)/b|
  have hdelta : 0 ≤ delta := abs_nonneg _
  have bpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hc : 0 < c := by dsimp [c]; positivity
  have hB : Monotone (bound c) := by
    apply monotone_nat_of_le_succ
    intro n
    have z : 0 < bound c n := by rw [bound_closed]; positivity
    change bound c n ≤ c * bound c n * bound c n
    calc
      _ = 1 * bound c n * 1 := by simp
      _ ≤ c * bound c n * bound c n := Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) z
  suffices final : 1 ≤ delta * ((2*(b : ℝ))*bound c r) by
    simpa [delta, bound_closed, c, mul_assoc] using final
  by_contra! small
  have denominator_le_bound : ∀ i, i ≤ r → denominator p i ≤ bound c i := by
    intro i
    induction i with
    | zero => simp [denominator, bound]
    | succ i ih =>
      intro hir
      have hir' : i ≤ r := by omega
      have hd := ih hir'
      have dr : denominator p i ≤ bound c r := hd.trans (hB hir')
      have dr' : (denominator p i : ℝ) ≤ bound c r := by exact_mod_cast dr
      let z := (b : ℝ) * denominator p i
      have hz : 0 ≤ z := by dsimp [z]; positivity
      have sm : delta * (2*z) < 1 := by
        apply lt_of_le_of_lt _ small
        apply mul_le_mul_of_nonneg_left _ hdelta
        dsimp [z]; nlinarith only [mul_le_mul_of_nonneg_left dr' bpos.le]
      have pn : p i ≤ c * denominator p i := by
        by_contra! too
        have big : ((2*(b : ℝ))*r)*denominator p i < (p i : ℝ) := by
          exact_mod_cast (show 2*b*r*denominator p i < p i from too)
        have pi0 : (0 : ℝ) < p i := by exact_mod_cast (show 0 < p i by have := hp i; omega)
        have tail := tail_distance hp hs i (r-i)
        rw [show i+(r-i)=r by omega] at tail
        have kr : ((r-i : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r i
        have tail' : |ratio p i-ratio p r| ≤ (r : ℝ)/(p i : ℝ) :=
          tail.trans (div_le_div_of_nonneg_right kr pi0.le)
        have short : |ratio p i-ratio p r| * (2*z)<1 := by
          apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right tail' (by positivity)) _
          rw [div_mul_eq_mul_div, div_lt_iff₀ pi0]
          dsimp [z]; nlinarith only [big]
        have triangle : |ratio p i-(a : ℝ)/b| ≤ |ratio p i-ratio p r| + delta := by
          simpa [delta] using (abs_sub_le (ratio p i) (ratio p r) ((a : ℝ)/b))
        have pg := prefix_gap hp hb i (hne i hir')
        change 1 ≤ |ratio p i-(a : ℝ)/b| * z at pg
        nlinarith only [pg, mul_le_mul_of_nonneg_right triangle hz, short, sm]
      change denominator p i * p i ≤ c * bound c i * bound c i
      calc
        _ ≤ denominator p i * (c*denominator p i) := Nat.mul_le_mul_left _ pn
        _ = c*denominator p i*denominator p i := by ring
        _ ≤ c*bound c i*bound c i := Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hd
  have dr : (denominator p r : ℝ) ≤ bound c r := by exact_mod_cast denominator_le_bound r le_rfl
  have pg := prefix_gap hp hb r (hne r le_rfl)
  change 1 ≤ delta*((b : ℝ)*denominator p r) at pg
  have end_le : (b : ℝ)*denominator p r ≤ (2*(b : ℝ))*bound c r := by
    nlinarith only [mul_le_mul_of_nonneg_left dr bpos.le,
      mul_nonneg bpos.le (Nat.cast_nonneg (bound c r) : (0 : ℝ) ≤ bound c r)]
  exact (not_lt_of_ge (pg.trans (mul_le_mul_of_nonneg_left end_le hdelta))) small

end W28.QuantitativeRankGap

namespace MathFleet.W28.CompanionQuotient

/-- All common divisors of n and φ(n) divide the unit difference. -/
private theorem coprime_of_companion (n : ℕ) (hc : n.totient ∣ n + 1) :
    n.Coprime n.totient := by
  change n.gcd n.totient = 1
  have hleft := Nat.gcd_dvd_left n n.totient
  have hright := (Nat.gcd_dvd_right n n.totient).trans hc
  have hunit : n.gcd n.totient ∣ 1 := (Nat.dvd_add_right hleft).mp hright
  simpa using hunit

private theorem squarefree_of_companion (n : ℕ) (hc : n.totient ∣ n + 1) :
    Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hs
  have hp2 : (p*p).totient = p*(p-1) := by
    simpa [pow_two] using Nat.totient_prime_pow_succ hp 1
  have hphi : p ∣ (p*p).totient := ⟨p-1, hp2⟩
  have hn : p ∣ n := (show p ∣ p*p from ⟨p, rfl⟩).trans hs
  have hsucc := (hphi.trans (Nat.totient_dvd_of_dvd hs)).trans hc
  have hunit : p ∣ 1 := (Nat.dvd_add_right hn).mp hsucc
  exact (not_le_of_gt hp.one_lt) (Nat.le_of_dvd (by decide : 0 < 1) hunit)

private theorem odd_of_companion (n : ℕ) (hn : 2 < n) (hc : n.totient ∣ n+1) :
    n % 2 = 1 := by
  obtain ⟨t, ht⟩ := Nat.totient_even hn
  have ht2 : 2 ∣ n.totient := ⟨t, by omega⟩
  have hsucc := ht2.trans hc
  omega

private theorem predecessor_dvd (n p : ℕ) (hc : n.totient ∣ n+1)
    (hp : p.Prime) (hn : p ∣ n) : p-1 ∣ n+1 := by
  simpa only [Nat.totient_prime hp] using (Nat.totient_dvd_of_dvd hn).trans hc

/-- Includes zero as well as the even exceptional solution 2. -/
private theorem small_companion (n : ℕ) (hsmall : n < 25) :
    n.totient ∣ n+1 ↔ n=1 ∨ n=2 ∨ n=3 ∨ n=15 := by
  interval_cases n <;> decide +kernel

/-- Integer form of the 25/72 Euler-ratio criterion. -/
private theorem quotient_two (n : ℕ) (hn : 2 < n) (hc : n.totient ∣ n+1)
    (hratio : 25*n ≤ 72*n.totient) : 2*n.totient = n+1 := by
  by_cases hsmall : n < 25
  · rcases (small_companion n hsmall).mp hc with h | h | h | h
    all_goals subst n
    all_goals first | omega | decide +kernel
  have hupper : n + 1 < 3 * n.totient := by omega
  obtain ⟨k,hk⟩ := hc
  have hle := Nat.totient_le n
  have hkmin : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp at hk <;> omega
  have hkmax : k ≤ 2 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left n.totient (show 3 ≤ k by omega)
    omega
  have hk2 : k = 2 := by omega
  subst k
  simpa [Nat.mul_comm] using hk.symm

private theorem totient_three : (3 : ℕ).totient = 2 := by decide +kernel

/-- Both unit-defect equations force the coprimality needed for multiplication by 3. -/
private theorem triple_transfer (m : ℕ) :
    2*(3*m).totient = 3*m+1 ↔ 4*m.totient = 3*m+1 := by
  constructor
  · intro h
    have hc : (3*m).totient ∣ 3*m+1 := ⟨2, by simpa [Nat.mul_comm] using h.symm⟩
    have hcop : Nat.Coprime 3 m :=
      Nat.coprime_of_squarefree_mul (squarefree_of_companion (3*m) hc)
    rw [Nat.totient_mul hcop, totient_three] at h
    omega
  · intro h
    have hprime : Nat.Prime 3 := by decide
    have hnot : ¬ 3 ∣ m := by
      rintro ⟨t, rfl⟩
      by_cases ht : 3 ∣ t
      · obtain ⟨u, hu⟩ := ht
        have h9 : 9 ∣ 3*t := ⟨u, by omega⟩
        have h6 := Nat.totient_dvd_of_dvd h9
        rw [show (9 : ℕ).totient = 6 by decide +kernel] at h6
        omega
      · have hcop : Nat.Coprime 3 t := hprime.coprime_iff_not_dvd.mpr ht
        rw [Nat.totient_mul hcop, totient_three] at h
        have hu := Nat.totient_le t
        omega
    have hcop : Nat.Coprime 3 m := hprime.coprime_iff_not_dvd.mpr hnot
    rw [Nat.totient_mul hcop, totient_three]
    omega

private theorem unique_triple_preimage (n : ℕ) :
    (3 ∣ n ∧ 2*n.totient = n+1) ↔
      ∃! m : ℕ, n=3*m ∧ 4*m.totient = 3*m+1 := by
  constructor
  · rintro ⟨⟨m,rfl⟩,h⟩
    refine ⟨m, ⟨rfl, (triple_transfer m).mp h⟩, ?_⟩
    intro y hy
    have he : 3*m = 3*y := hy.1
    omega
  · rintro ⟨m, ⟨hm,h⟩, _⟩
    subst n
    exact ⟨⟨m,rfl⟩, (triple_transfer m).mpr h⟩

theorem companion_quotient_packet :
    (∀ n : ℕ, n.totient ∣ n+1 → n.Coprime n.totient ∧ Squarefree n) ∧
    (∀ n : ℕ, 2 < n → n.totient ∣ n+1 → n % 2 = 1) ∧
    (∀ n p : ℕ, n.totient ∣ n+1 → p.Prime → p ∣ n → p-1 ∣ n+1) ∧
    (∀ n : ℕ, n < 25 → (n.totient ∣ n+1 ↔ n=1 ∨ n=2 ∨ n=3 ∨ n=15)) ∧
    (∀ n : ℕ, 2 < n → n.totient ∣ n+1 → 25*n ≤ 72*n.totient →
      2*n.totient = n+1) ∧
    (∀ m : ℕ, 2*(3*m).totient = 3*m+1 ↔ 4*m.totient = 3*m+1) ∧
    (∀ n : ℕ, (3 ∣ n ∧ 2*n.totient = n+1) ↔
      ∃! m : ℕ, n=3*m ∧ 4*m.totient = 3*m+1) :=
  ⟨fun n hc => ⟨coprime_of_companion n hc, squarefree_of_companion n hc⟩,
   odd_of_companion, predecessor_dvd, small_companion, quotient_two, triple_transfer, unique_triple_preimage⟩

end MathFleet.W28.CompanionQuotient

namespace MathFleet.W28

theorem rank_gap_and_companion :
    (type_of% @W28.QuantitativeRankGap.gap_of_nonzero_prefixes) ∧
    (type_of% @MathFleet.W28.CompanionQuotient.companion_quotient_packet) :=
  ⟨W28.QuantitativeRankGap.gap_of_nonzero_prefixes,
    MathFleet.W28.CompanionQuotient.companion_quotient_packet⟩

end MathFleet.W28

namespace MathFleet.W28.LocalizedRecurrence

/-- A bounded nonnegative function vanishes at zero if its values there are
controlled by a vanishing error and a strict contraction of its supremum over
a nonempty interval of positive radii whose upper endpoint tends to zero. -/
theorem localized_sup_vanishes
    (D R e : ℝ → ℝ) (B k r : ℝ)
    (hr : 0 < r) (hk : 0 ≤ k) (hk' : k < 1)
    (hbounded : ∀ h : ℝ, 0 < h → 0 ≤ D h ∧ D h ≤ B)
    (hR : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ h : ℝ, 0 < h → h < η → |R h| < ε)
    (he : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ h : ℝ, 0 < h → h < η → |e h| < ε)
    (hstep : ∀ h : ℝ, 0 < h → h < r →
      2 * h ≤ R h ∧ D h ≤ e h + k * sSup
        {v : ℝ | ∃ t : ℝ, 2 * h ≤ t ∧ t ≤ R h ∧ v = D t}) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ h : ℝ, 0 < h → h < η → D h ≤ ε := by
  let U : Set ℝ := {c | ∃ η : ℝ, 0 < η ∧
    ∀ h : ℝ, 0 < h → h < η → D h ≤ c}
  have hU : U.Nonempty :=
    ⟨B, 1, zero_lt_one, fun h hh _ => (hbounded h hh).2⟩
  have hnonneg (c : ℝ) (hc : c ∈ U) : 0 ≤ c := by
    obtain ⟨η, hη, hbound⟩ := hc
    have hp : 0 < η / 2 := by linarith
    exact (hbounded _ hp).1.trans (hbound _ hp (by linarith))
  have hbdd : BddBelow U := by
    refine ⟨0, ?_⟩
    intro c hc
    exact hnonneg c hc
  let L : ℝ := sInf U
  have hL : 0 ≤ L := by
    apply le_csInf hU
    intro c hc
    exact hnonneg c hc

  -- Any eventual upper bound can be contracted, with arbitrarily small error.
  have improve (c δ : ℝ) (hc : c ∈ U) (hδ : 0 < δ) : δ + k * c ∈ U := by
    obtain ⟨η, hη, hbound⟩ := hc
    obtain ⟨u, hu, hRu⟩ := hR η hη
    obtain ⟨v, hv, hev⟩ := he δ hδ
    refine ⟨min r (min u v), lt_min_iff.mpr ⟨hr, lt_min_iff.mpr ⟨hu, hv⟩⟩, ?_⟩
    intro h hh hsmall
    have hprefix : h < r := hsmall.trans_le (min_le_left _ _)
    have hboth : h < min u v := hsmall.trans_le (min_le_right _ _)
    obtain ⟨hwindow, hrec⟩ := hstep h hh hprefix
    have hright : R h < η :=
      (le_abs_self _).trans_lt (hRu h hh (hboth.trans_le (min_le_left _ _)))
    have herr : e h ≤ δ :=
      ((le_abs_self _).trans_lt (hev h hh (hboth.trans_le (min_le_right _ _)))).le
    have hsup : sSup {a : ℝ | ∃ t : ℝ,
        2 * h ≤ t ∧ t ≤ R h ∧ a = D t} ≤ c := by
      apply csSup_le
      · exact ⟨D (2 * h), 2 * h, le_rfl, hwindow, rfl⟩
      · rintro a ⟨t, hleft, ht, rfl⟩
        exact hbound t (by linarith) (ht.trans_lt hright)
    exact hrec.trans (add_le_add herr (mul_le_mul_of_nonneg_left hsup hk))

  have approximate (δ : ℝ) (hδ : 0 < δ) : ∃ c ∈ U, c < L + δ := by
    by_contra hnone
    have hlower (c : ℝ) (hc : c ∈ U) : L + δ ≤ c :=
      le_of_not_gt (fun hlt => hnone ⟨c, hc, hlt⟩)
    have himpossible : L + δ ≤ L := by
      apply le_csInf hU
      intro c hc
      exact hlower c hc
    linarith
  have hzero : L = 0 := by
    by_contra hne
    have hpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hne)
    let δ := (1 - k) * L / 4
    have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hk') hpos) (by norm_num)
    obtain ⟨c, hc, hclose⟩ := approximate δ hδ
    have hlow : L ≤ δ + k * c := csInf_le hbdd (improve c δ hc hδ)
    have hmul := mul_le_mul_of_nonneg_left hclose.le hk
    have hkd := mul_nonneg (sub_nonneg.mpr hk'.le) hδ.le
    have hbalance : 4 * δ = (1 - k) * L := by dsimp [δ]; ring
    nlinarith only [hlow, hmul, hkd, hbalance, hδ]
  intro ε hε
  obtain ⟨c, hc, hclose⟩ := approximate ε hε
  obtain ⟨η, hη, hbound⟩ := hc
  rw [hzero, zero_add] at hclose
  exact ⟨η, hη, fun h hh hsmall => (hbound h hh hsmall).trans hclose.le⟩

end MathFleet.W28.LocalizedRecurrence

namespace MathFleet.W28

theorem rank_gap_companion_and_localized_limit :
    (type_of% @MathFleet.W28.rank_gap_and_companion) ∧
    (type_of% @MathFleet.W28.LocalizedRecurrence.localized_sup_vanishes) :=
  ⟨MathFleet.W28.rank_gap_and_companion,
   MathFleet.W28.LocalizedRecurrence.localized_sup_vanishes⟩

end MathFleet.W28

open scoped BigOperators

namespace MathFleet.W28

private theorem single_factor_likelihood (p : ℕ) (s : ℝ) (marked : Prop)
    [Decidable marked] (hp : 2 ≤ p) (hs : 0 < s) :
    (if marked then s / ((p : ℝ) - 1 + s) else 1 - s / ((p : ℝ) - 1 + s)) *
      (1 + (s - 1) / (p : ℝ)) =
    (if marked then s else 1) *
      (if marked then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)) := by
  have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hden : (p : ℝ) - 1 + s ≠ 0 := by linarith
  by_cases h : marked
  · simp only [if_pos h]
    field_simp [hp0, hden] <;> ring
  · simp only [if_neg h]
    field_simp [hp0, hden] <;> ring

private theorem selected_factor_count (P D : Finset ℕ) (hD : D ⊆ P) (s : ℝ) :
    (∏ p ∈ P, if p ∈ D then s else 1) = s ^ D.card := by
  calc
    (∏ p ∈ P, if p ∈ D then s else 1) =
        ∏ p ∈ D, if p ∈ D then s else 1 := by
      symm
      apply Finset.prod_subset hD
      intro p _ h
      simp [h]
    _ = ∏ _p ∈ D, s := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [hp]
    _ = s ^ D.card := by simp

/-- The finite pattern selecting exactly D when coordinate p has odds s/(p-1).
The algebra applies to every set of indices at least two, including sets of primes. -/
theorem prime_odds_tilt :
    ∀ (P D : Finset ℕ), D ⊆ P → (∀ p ∈ P, 2 ≤ p) → ∀ s : ℝ, 0 < s →
      (∏ p ∈ P, if p ∈ D then s / ((p : ℝ) - 1 + s)
        else 1 - s / ((p : ℝ) - 1 + s)) *
        (∏ p ∈ P, (1 + (s - 1) / (p : ℝ))) =
      s ^ D.card * (∏ p ∈ P, if p ∈ D then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)) := by
  intro P D hD hP s hs
  let tilted (p : ℕ) : ℝ :=
    if p ∈ D then s / ((p : ℝ) - 1 + s) else 1 - s / ((p : ℝ) - 1 + s)
  let normalizer (p : ℕ) : ℝ := 1 + (s - 1) / (p : ℝ)
  let original (p : ℕ) : ℝ := if p ∈ D then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)
  change (∏ p ∈ P, tilted p) * (∏ p ∈ P, normalizer p) =
    s ^ D.card * (∏ p ∈ P, original p)
  calc
    _ = ∏ p ∈ P, tilted p * normalizer p := by rw [Finset.prod_mul_distrib]
    _ = ∏ p ∈ P, (if p ∈ D then s else 1) * original p := by
      apply Finset.prod_congr rfl
      intro p hp
      exact single_factor_likelihood p s (p ∈ D) (hP p hp) hs
    _ = (∏ p ∈ P, if p ∈ D then s else 1) * (∏ p ∈ P, original p) :=
      Finset.prod_mul_distrib
    _ = _ := by rw [selected_factor_count P D hD s]

/-- Summing a pointwise likelihood lower bound over any finite event. -/
theorem sum_event_likelihood_lower {ι : Type*} (event : Finset ι)
    (original tilted : ι → ℝ) (c z : ℝ)
    (h : ∀ i ∈ event, c * original i ≤ tilted i * z) :
    c * (∑ i ∈ event, original i) ≤ (∑ i ∈ event, tilted i) * z := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum h

end MathFleet.W28

namespace MathFleet.W28

private theorem rank_numerator_agrees (p : ℕ → ℕ) (i : ℕ) :
    _root_.W28.QuantitativeRankGap.numerator p i = _root_.W28ReferenceGap.factorsMinusOne p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change _root_.W28.QuantitativeRankGap.numerator p i * (p i - 1) =
      _root_.W28ReferenceGap.factorsMinusOne p i * (p i - 1)
    exact congrArg (fun t : ℕ => t * (p i - 1)) ih

private theorem rank_denominator_agrees (p : ℕ → ℕ) (i : ℕ) :
    _root_.W28.QuantitativeRankGap.denominator p i = _root_.W28ReferenceGap.bases p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change _root_.W28.QuantitativeRankGap.denominator p i * p i =
      _root_.W28ReferenceGap.bases p i * p i
    exact congrArg (fun t : ℕ => t * p i) ih

/-- Export the four statements in the independent specification, using the
specified rank products in both the prefix hypothesis and the real conclusion. -/
theorem rank_gap_companion_limit_and_tilt : _root_.W28Expected := by
  refine ⟨⟨⟨?_, MathFleet.W28.CompanionQuotient.companion_quotient_packet⟩,
    MathFleet.W28.LocalizedRecurrence.localized_sup_vanishes⟩,
    MathFleet.W28.prime_odds_tilt⟩
  intro p hp hs a b r hb hr hne
  have hprefix : ∀ i ≤ r, (b : ℤ) * _root_.W28.QuantitativeRankGap.numerator p i ≠
      a * _root_.W28.QuantitativeRankGap.denominator p i := by
    intro i hi
    simpa only [rank_numerator_agrees, rank_denominator_agrees] using hne i hi
  have h := _root_.W28.QuantitativeRankGap.gap_of_nonzero_prefixes p hp hs a b r hb hr hprefix
  simpa only [_root_.W28.QuantitativeRankGap.ratio, rank_numerator_agrees, rank_denominator_agrees] using h

end MathFleet.W28
