import Mathlib

/-!
End-to-end obstruction under the exact reduced-factorial alignment.

The dependency bodies below derive from independently reviewed frozen files.
Their leading Mathlib imports are consolidated; two proof blocks have explicit
compiler repairs recorded in the accompanying provenance.
The final theorem composes them for the actual factorial modulus and binary
depth conditions. Reused dependency declarations are not separate new results.
No existence claim or full-window divisibility claim is made here.
-/

-- Preserved dependency: crt-analysis/continuation-0407/MersenneAlignmentDepth.lean

/-!
Exact deep R4 alignment supplies prime-power depth for every prime p ≤ L.

The three private factorial helpers below are adapted from the existing
same-repository reduction
reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean,
Git blob dc5d6dd8b3463f8d5600dea352d6ee35bd440c63 at snapshot
3b6b263ff8e2e361638a5e5ba920cb7989d174dc.
They retain the existing R4 proof; its odd-prime alignment follows R2 and
@futurum-dev's checked small-prime argument.
This file packages the depth interface; it is not a new catalog solution.
-/

open Finset
open scoped BigOperators

namespace Research.Erdos396.MersenneAlignmentDepth

private lemma two_rows_dvd_factorial {x y L : ℕ} (hx : 1 ≤ x) (hxL : x ≤ L)
    (hy : 1 ≤ y) (hyL : y ≤ L) (hxy : x ≠ y) : x * y ∣ L.factorial := by
  have hprod : x * y = ∏ z ∈ ({x - 1, y - 1} : Finset ℕ), (z + 1) := by
    rw [prod_pair (by omega)]
    congr 1 <;> omega
  rw [← prod_range_add_one_eq_factorial, hprod]
  apply prod_dvd_prod_of_subset
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  exact mem_range.mpr (by omega)

private theorem factorial_split {L s : ℕ}
    (hv : s - 1 ≤ L.factorial.factorization 2) :
    2 ^ (s - 1) * (L.factorial / 2 ^ (s - 1)) = L.factorial :=
  Nat.mul_div_cancel'
    ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero L)).mpr hv)

private lemma small_pow_odd {p L s : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hv : s - 1 ≤ L.factorial.factorization 2) (hpL : p ≤ L) :
    p ^ (max (L.factorial.factorization p) (Nat.log p L + 1)) ∣
      (L.factorial / 2 ^ (s - 1) *
        ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) := by
  let m := Nat.log p L
  let P := ∏ q ∈ (Ioc (L / 2) L).filter Nat.Prime, q
  have hf := factorial_split hv
  have hLn : L ≠ 0 := (hp.pos.trans_le hpL).ne'
  have hm : 1 ≤ m :=
    (Nat.le_log_iff_pow_le hp.one_lt hLn).mpr (by simpa using hpL)
  have hpm := Nat.pow_log_le_self p hLn
  have hF : p ^ L.factorial.factorization p ∣ L.factorial * P :=
    ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero L)).mpr le_rfl).mul_right P
  have hF' : p ^ (m + 1) ∣ L.factorial * P := by
    by_cases htwo : 2 * p ≤ L
    · apply Dvd.dvd.mul_right
      by_cases hme : m = 1
      · have hprod := two_rows_dvd_factorial (x := p) (y := 2 * p) hp.pos hpL
          (by have := hp.pos; omega) htwo (by have := hp.pos; omega)
        have haux : p ^ 2 ∣ p * (2 * p) := ⟨2, by ring⟩
        rw [hme]
        exact haux.trans hprod
      · have hne : p ^ m ≠ p := by
          have hpp : p < p ^ 2 := by nlinarith [hp.two_le]
          exact ne_of_gt (hpp.trans_le (Nat.pow_le_pow_right hp.pos (by omega)))
        rw [pow_succ]
        exact two_rows_dvd_factorial (pow_pos hp.pos _) hpm hp.pos hpL hne
    · have hlt : L < p ^ 2 := by nlinarith [hp.two_le]
      have he : m = 1 := by
        have ht := Nat.log_lt_of_lt_pow (by omega : L ≠ 0) hlt
        change m < 2 at ht
        omega
      have hprod : p ∣ P := dvd_prod_of_mem _ (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨by omega, hpL⟩, hp⟩)
      simpa [he, pow_two] using mul_dvd_mul (Nat.dvd_factorial hp.pos hpL) hprod
  have hfull : p ^ max (L.factorial.factorization p) (m + 1) ∣
      2 ^ (s - 1) * (L.factorial / 2 ^ (s - 1) *
        ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) := by
    rw [← mul_assoc, hf]
    rcases max_choice (L.factorial.factorization p) (m + 1) with e | e
    · simpa only [e] using hF
    · simpa only [e] using hF'
  have hcp : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun h => hp₂
    (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le))
  exact ((hcp.pow_right _).pow_left _).dvd_of_dvd_mul_left hfull

/-- The reduced factorial alignment gives a power exceeding L at every small prime.
The additional Mersenne-divisor hypothesis used for full R4 payment is not needed
for this depth consequence. -/
theorem prime_power_depth (N L s : ℕ)
    (hbudget : s - 1 ≤ L.factorial.factorization 2)
    (hbinary : L < 2 ^ (L.factorial.factorization 2 - (s - 1)))
    (halign : (L.factorial / 2 ^ (s - 1) *
      ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) ∣ N + 1) :
    ∀ p : ℕ, p.Prime → p ≤ L →
      ∃ a : ℕ, p ^ a ∣ N + 1 ∧ L < p ^ a := by
  intro p hp hpL
  by_cases hp₂ : p = 2
  · subst p
    have hf := factorial_split hbudget
    have hquot : L.factorial / 2 ^ (s - 1) ≠ 0 := by
      intro hz
      exact Nat.factorial_ne_zero L (by simpa [hz] using hf.symm)
    have hval : s - 1 + (L.factorial / 2 ^ (s - 1)).factorization 2 =
        L.factorial.factorization 2 := by
      have h := congrArg (fun x : ℕ => x.factorization 2) hf
      rwa [Nat.factorization_mul (pow_ne_zero _ (by decide)) hquot,
        Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two] at h
    have hpow : 2 ^ (L.factorial.factorization 2 - (s - 1)) ∣
        L.factorial / 2 ^ (s - 1) :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hquot).mpr (by omega)
    exact ⟨_, (hpow.mul_right _).trans halign, hbinary⟩
  · let a := max (L.factorial.factorization p) (Nat.log p L + 1)
    have hpow : p ^ a ∣ (L.factorial / 2 ^ (s - 1) *
        ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) :=
      small_pow_odd hp hp₂ hbudget hpL
    have hlarge : L < p ^ a :=
      (Nat.lt_pow_succ_log_self hp.one_lt L).trans_le
        (Nat.pow_le_pow_right hp.pos (le_max_right _ _))
    exact ⟨a, hpow.trans halign, hlarge⟩

end Research.Erdos396.MersenneAlignmentDepth


-- Dependency with recorded v2 compiler repair: target-analysis/AlignedWindowDepth.lean

/-!
Prime-power depth supplies the explicit normalized-alignment interface.

For each small prime p, it suffices that some power p^a dividing N + 1
exceeds the entire window width L. The exponent may depend on p. This is the
depth condition available from the deep Mersenne alignment, and does not
replace it with the different uniform-exponent condition p^L ∣ N + 1.
-/

namespace Research.Erdos396.AlignedWindowDepth

/-- Sufficient prime-power depth gives the exact quotient factorization and
all the prime-times-index divisibilities used by the aligned-window obstruction. -/
theorem normalized_alignment (N L : ℕ) (hL : 3 ≤ L)
    (hdepth : ∀ p : ℕ, p.Prime → p ≤ L →
      ∃ a : ℕ, p ^ a ∣ N + 1 ∧ L < p ^ a) :
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      N + 1 = c * ((N + 1) / c - 1 + 1)) ∧
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      ∀ p : ℕ, p.Prime → p ≤ L → p * c ∣ N + 1) := by
  have halign (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L)
      (p : ℕ) (hp : p.Prime) (hpL : p ≤ L) : p * c ∣ N + 1 := by
    apply (Nat.factorization_prime_le_iff_dvd
      (mul_ne_zero hp.ne_zero (by omega : c ≠ 0)) (by omega : N + 1 ≠ 0)).mp
    intro q hq
    rw [Nat.factorization_mul hp.ne_zero (by omega : c ≠ 0), Finsupp.add_apply]
    by_cases hqL : q ≤ L
    · obtain ⟨a, hqa, hLa⟩ := hdepth q hq hqL
      have hcval : c.factorization q < a := by
        by_contra hnot
        have hdiv : q ^ a ∣ c :=
          (hq.pow_dvd_iff_le_factorization (by omega : c ≠ 0)).mpr (by omega)
        have hle : q ^ a ≤ c := Nat.le_of_dvd (by omega) hdiv
        omega
      have hpval : p.factorization q ≤ 1 := by
        rw [hp.factorization]
        simp only [Finsupp.single_apply]
        split_ifs <;> omega
      have hNval : a ≤ (N + 1).factorization q :=
        (hq.pow_dvd_iff_le_factorization (by omega : N + 1 ≠ 0)).mp hqa
      omega
    · have hqnp : ¬ q ∣ p := by
        intro hdiv
        have hle : q ≤ p := Nat.le_of_dvd hp.pos hdiv
        omega
      have hqnc : ¬ q ∣ c := by
        intro hdiv
        have hle : q ≤ c := Nat.le_of_dvd (by omega) hdiv
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hqnp,
        Nat.factorization_eq_zero_of_not_dvd hqnc]
      exact Nat.zero_le _
  refine ⟨?_, halign⟩
  intro c hc1 hcL
  have hcdiv : c ∣ N + 1 :=
    (Nat.dvd_mul_left c 2).trans (halign c hc1 hcL 2 Nat.prime_two (by omega))
  have hmul : c * ((N + 1) / c) = N + 1 := Nat.mul_div_cancel' hcdiv
  have hquot : 1 ≤ (N + 1) / c := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < c)).mpr
    simpa only [one_mul] using (Nat.le_of_dvd (by omega : 0 < N + 1) hcdiv)
  have hpred : (N + 1) / c - 1 + 1 = (N + 1) / c := by omega
  rw [hpred]
  exact hmul.symm

end Research.Erdos396.AlignedWindowDepth

-- Dependency with recorded v2 compiler repair: target-analysis/AlignedWindowObstruction.lean

/-!
Structural consequences of exact small-prime alignment for a descending window.

The interface uses explicit equations and divisibility hypotheses: for every
1 ≤ c ≤ L, N + 1 = c * (r c + 1), and p * c divides N + 1 for every prime
p ≤ L. These are the common arithmetic consequences of the deep Mersenne R4
alignment. The theorem does not assume any central-binomial divisibility.
-/

namespace Research.Erdos396.AlignedWindow

/-- The normalized factors are rough and pairwise coprime, and every original
window term is nonsquare. The modulus-three conclusion is retained explicitly. -/
theorem obstruction (N L : ℕ) (r : ℕ → ℕ) (hL : 3 ≤ L)
    (hfactor : ∀ c : ℕ, 1 ≤ c → c ≤ L → N + 1 = c * (r c + 1))
    (halign : ∀ c : ℕ, 1 ≤ c → c ≤ L →
      ∀ p : ℕ, p.Prime → p ≤ L → p * c ∣ N + 1) :
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      (∀ p : ℕ, p.Prime → p ≤ L → ¬ p ∣ r c) ∧
      r c % 3 = 2 ∧ c.Coprime (r c) ∧ ¬ IsSquare (N + 1 - c)) ∧
    (Set.Icc 1 L).Pairwise (fun c d => (r c).Coprime (r d)) := by
  have hplus (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L)
      (p : ℕ) (hp : p.Prime) (hpL : p ≤ L) : p ∣ r c + 1 := by
    have hmul : c * p ∣ c * (r c + 1) := by
      rw [Nat.mul_comm c p, ← hfactor c hc1 hcL]
      exact halign c hc1 hcL p hp hpL
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < c) hmul
  have hsmall (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L)
      (p : ℕ) (hp : p.Prime) (hpL : p ≤ L) : ¬ p ∣ r c := by
    intro hpr
    have hone : p ∣ 1 :=
      (Nat.dvd_add_iff_right hpr).mpr (hplus c hc1 hcL p hp hpL)
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hone
    have hge := hp.two_le
    omega
  have hmod (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L) : r c % 3 = 2 := by
    have hz := Nat.mod_eq_zero_of_dvd (hplus c hc1 hcL 3 (by norm_num) hL)
    omega
  have hcoprime (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L) : c.Coprime (r c) := by
    by_contra hnot
    obtain ⟨p, hp, hpc, hpr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    exact hsmall c hc1 hcL p hp
      ((Nat.le_of_dvd (by omega : 0 < c) hpc).trans hcL) hpr
  have hnonsquare (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L) :
      ¬ IsSquare (N + 1 - c) := by
    intro hsq
    have hterm : N + 1 - c = c * r c := by
      rw [hfactor c hc1 hcL, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    have hprod : IsSquare (c * r c) := by simpa only [hterm] using hsq
    have hrsq : IsSquare (r c) := by
      obtain ⟨a, ha⟩ := hprod
      have hg : Nat.gcd (r c) c = 1 := (hcoprime c hc1 hcL).symm
      have hunit : IsUnit (gcd (r c) c) := by
        change IsUnit (Nat.gcd (r c) c)
        rw [hg]
        exact isUnit_one
      have hpow : r c * c = a ^ 2 := by
        calc
          r c * c = c * r c := Nat.mul_comm _ _
          _ = a * a := ha
          _ = a ^ 2 := (pow_two a).symm
      obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hunit hpow
      exact ⟨b, by simpa only [pow_two] using hb⟩
    obtain ⟨a, ha⟩ := hrsq
    have hrem := hmod c hc1 hcL
    rw [ha, Nat.mul_mod] at hrem
    have hab : a % 3 < 3 := Nat.mod_lt a (by decide)
    have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hcases with h | h | h <;> norm_num [h] at hrem
  refine ⟨fun c hc1 hcL =>
    ⟨hsmall c hc1 hcL, hmod c hc1 hcL, hcoprime c hc1 hcL,
      hnonsquare c hc1 hcL⟩, ?_⟩
  intro c hc d hd hcd
  by_contra hnot
  obtain ⟨p, hp, hpc, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hLp : L < p := by
    by_contra hle
    exact hsmall c hc.1 hc.2 p hp (by omega) hpc
  have hcmod : (N + 1) % p = c := by
    calc
      (N + 1) % p = (c * r c + c) % p := by
        rw [hfactor c hc.1 hc.2, Nat.mul_add, Nat.mul_one]
      _ = c := by
        simp only [Nat.add_mod,
          Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hpc c),
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hc.2.trans_lt hLp)]
  have hdmod : (N + 1) % p = d := by
    calc
      (N + 1) % p = (d * r d + d) % p := by
        rw [hfactor d hd.1 hd.2, Nat.mul_add, Nat.mul_one]
      _ = d := by
        simp only [Nat.add_mod,
          Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hpd d),
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hd.2.trans_lt hLp)]
  exact hcd (hcmod.symm.trans hdmod)

/-- Moving the endpoint cannot put a term `4 * x^4` anywhere inside an aligned
window. This excludes every translation retaining that square central term. -/
theorem not_translated_fourth_power (N L : ℕ) (r : ℕ → ℕ) (hL : 3 ≤ L)
    (hfactor : ∀ c : ℕ, 1 ≤ c → c ≤ L → N + 1 = c * (r c + 1))
    (halign : ∀ c : ℕ, 1 ≤ c → c ≤ L →
      ∀ p : ℕ, p.Prime → p ≤ L → p * c ∣ N + 1) :
    ∀ j : ℕ, j < L → ∀ x : ℕ, N ≠ 4 * x ^ 4 + j := by
  intro j hj x heq
  have hns := ((obstruction N L r hL hfactor halign).1
    (j + 1) (by omega) (by omega)).2.2.2
  apply hns
  refine ⟨2 * x ^ 2, ?_⟩
  have hterm : N + 1 - (j + 1) = 4 * x ^ 4 := by omega
  rw [hterm]
  ring

end Research.Erdos396.AlignedWindow

namespace Research.Erdos396.MersenneAlignedWindow

/-- Exact factorial-modulus alignment forces rough, pairwise-coprime normalized
factors and excludes every square term, including every translated `4 * x^4`. -/
theorem exact_route_obstruction (N L s : ℕ) (hL : 3 ≤ L)
    (hbudget : s - 1 ≤ L.factorial.factorization 2)
    (hbinary : L < 2 ^ (L.factorial.factorization 2 - (s - 1)))
    (halign : (L.factorial / 2 ^ (s - 1) *
      ∏ p ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, p) ∣ N + 1) :
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      (∀ p : ℕ, p.Prime → p ≤ L → ¬ p ∣ ((N + 1) / c - 1)) ∧
      ((N + 1) / c - 1) % 3 = 2 ∧
      c.Coprime ((N + 1) / c - 1) ∧ ¬ IsSquare (N + 1 - c)) ∧
    (Set.Icc 1 L).Pairwise
      (fun c d => ((N + 1) / c - 1).Coprime ((N + 1) / d - 1)) ∧
    (∀ j : ℕ, j < L → ∀ x : ℕ, N ≠ 4 * x ^ 4 + j) := by
  have hdepth :=
    _root_.Research.Erdos396.MersenneAlignmentDepth.prime_power_depth
      N L s hbudget hbinary halign
  obtain ⟨hfactor, hsmall⟩ :=
    _root_.Research.Erdos396.AlignedWindowDepth.normalized_alignment N L hL hdepth
  have hobs := _root_.Research.Erdos396.AlignedWindow.obstruction
    N L (fun c => (N + 1) / c - 1) hL hfactor hsmall
  exact ⟨hobs.1, hobs.2,
    _root_.Research.Erdos396.AlignedWindow.not_translated_fourth_power
      N L (fun c => (N + 1) / c - 1) hL hfactor hsmall⟩

end Research.Erdos396.MersenneAlignedWindow


open scoped BigOperators

namespace Research.Erdos396.MersenneAlignedWindow.Guards

theorem exact_route_obstruction : ∀ (N L s : ℕ), 3 ≤ L →
    s - 1 ≤ L.factorial.factorization 2 →
    L < 2 ^ (L.factorial.factorization 2 - (s - 1)) →
    (L.factorial / 2 ^ (s - 1) *
      ∏ p ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, p) ∣ N + 1 →
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      (∀ p : ℕ, p.Prime → p ≤ L → ¬ p ∣ ((N + 1) / c - 1)) ∧
      ((N + 1) / c - 1) % 3 = 2 ∧
      c.Coprime ((N + 1) / c - 1) ∧ ¬ IsSquare (N + 1 - c)) ∧
    (Set.Icc 1 L).Pairwise
      (fun c d => ((N + 1) / c - 1).Coprime ((N + 1) / d - 1)) ∧
    (∀ j : ℕ, j < L → ∀ x : ℕ, N ≠ 4 * x ^ 4 + j) :=
  _root_.Research.Erdos396.MersenneAlignedWindow.exact_route_obstruction

end Research.Erdos396.MersenneAlignedWindow.Guards


#print axioms _root_.Research.Erdos396.MersenneAlignedWindow.exact_route_obstruction
#print axioms _root_.Research.Erdos396.MersenneAlignedWindow.Guards.exact_route_obstruction
