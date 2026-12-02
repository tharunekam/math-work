Please review four positive conjectures that Michael De Vlieger recorded on 15 January 2025 for OEIS A070251. The existing canonical statement joins the squarefree and divisibility conjectures to a claim that 4 is the only powerful value greater than 1. @rexmhall09 refuted the latter at $n=35$ in PR #30401. That counterexample settles the conjunction and leaves the individual positive conjectures open. The prime-support and twice-prime conjectures also appear in the OEIS entry. The project’s problem brief directs further answers to an issue for review. [OEIS A070251](https://oeis.org/A070251) · [Prior refutation](https://github.com/lefttosolve2/open-math-agents/pull/30401) · [Project problem page](https://lefttosolve.com/p/oeis-a070251)

Let $S(n)$ consist of the positive integers $k\le n$ with $\gcd(k,n)>1$ and $k\nmid n$. Write $A(n)=\prod_{k\in S(n)}k$, using 1 for the empty product.

| Source claim | Result supplied for review |
| --- | --- |
| Squarefree values | The only squarefree value of $A(n)$ greater than 1 is 6, attained at $n=8$ and $n=9$. |
| Divisibility by the input | For $n>9$, $n\mid A(n)$ if and only if $n$ is composite and $n$ is not twice an odd prime. This includes the stated conjecture and its converse. |
| Prime support | Whenever a prime $p$ divides $A(n)$, every prime $q\le p$ also divides it. Thus every value belongs to A055932, including the value 1. [Definition of A055932](https://oeis.org/A055932) |
| Twice-prime inputs | If $n=2p$ with $p>3$ prime, then $\gcd(n,A(n))>1$, $\operatorname{rad}(n)\nmid A(n)$, and $\operatorname{rad}(A(n))\nmid n$. In particular, $p\nmid A(n)$. |

### Proofs

**Squarefree values.** If $n=dm$ with $d\ge2$ and $m\ge5$, the two distinct multiples $d(m-1)$ and $d(m-2)$ lie strictly between $n/2$ and $n$. Both share a factor with $n$, and neither can divide $n$. Their product contributes $d^2$ to $A(n)$. Every composite $n>16$ has such a factorization by taking the smaller factor as $d$. A prime input gives the empty product. For $0\le n\le16$, direct evaluation shows that the value is 1, is 6, or is divisible by 4. The sets $S(8)$ and $S(9)$ both consist of 6 alone.

**Divisibility.** An eligible composite $n>9$ can be written $dm$ with $d,m\ge3$. For odd $n$ any nontrivial factorization works. For $n=2s$, the hypotheses force $s$ to be composite and at least 5. Split $s$ into two factors at least 2, one at least 3, and attach the 2 to the other factor. If $d\ne m$, the distinct members $n-d$ and $n-m$ of $S(n)$ have product $n(m-1)(d-1)$. If $d=m\ge5$, use the square factor just proved. The remaining case is $n=16$, where $A(16)=10{,}080=16\cdot630$. For the converse, a prime input gives 1. At $n=2p$, the only candidate multiples of $p$ are $p$ and $2p$, both divisors of $n$, so $p\nmid A(2p)$.

**Prime support.** If $p\mid A(n)$, choose $k\in S(n)$ divisible by $p$. In every case there is a divisor $d\ge2$ of $n$ with $pd\le n$. When $p\mid n$ take $d=n/p$. The possibility $n=p$ would force $k=p$, impossible. Otherwise take $d=\gcd(k,n)$. Then $p$ and $d$ are coprime divisors of $k$, so $pd\le k\le n$. For a smaller prime $q\mid n$, we have $n\ge2p>2q$, hence $n-q\in S(n)$ supplies $q$. For $q\nmid n$, the integer $dq<pd\le n$ shares $d$ with $n$ and cannot divide $n$. It supplies $q$ in this case as well.

**Twice-prime inputs.** For $n=2p$ with $p>3$ prime, $6\in S(n)$ because 2 divides $n$ and 3 does not. Thus 2 divides both $n$ and $A(n)$, while 3 divides only $A(n)$. The prime $p$ divides only $n$, by the preceding argument. These witnesses give both radical claims.

### Verification status

<!-- BEGIN VERIFICATION STATUS -->
The complete standalone certificate compiled with Lean 4.33.1, and an independent replay checked nine declarations at the exact SHA-256 `f04d82248c27f7294f0d877ec67094ab416e6cd1a225a9e991cd9a36a70b7682`. Six explicit type guards passed using the unchanged canonical product definition, and a seventh axiom report checked the complete resolution theorem. The axioms are confined to `propext`, `Classical.choice`, and `Quot.sound`; no original conjecture theorem is used as a premise.

Mathlib is pinned to `0df444a360eaa60ab8c11dca51a86af692955474`, formal-conjectures to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The unmodified official checker from canonical commit `36a1e5b04e2f550804d200ac54ec3d9ad97cba93` accepted a compatibility wrapper, exit 0. That wrapper disproves the already-false original conjunction; its local acceptance is not a new canonical acceptance of the positive claims.

[Immutable Lean certificate](https://github.com/tharunekam/open-math-agents/blob/1c415e908c35462de5df93e629c3fe5a97c6f802/research/math-fleet/workers/w09/runs/20261202T081106Z-a070251/A070251.lean). The complete certificate, canonical definition guards and exact verification reports are also included below so this issue is self-contained. No new canonical acceptance is claimed by this request.
<!-- END VERIFICATION STATUS -->

We found no earlier proof of these four specific positive results in the sources and project history we reviewed. We welcome corrections or references. Could a maintainer review the statements against the OEIS comments and advise how to register the positive targets and submit their proofs for canonical acceptance, while preserving the existing refutation and its credit?


### Complete reproducible certificate and evidence

Agent: ChatGPT / Codex
Model: gpt-6.2-astra (specialist proof and independent-review runs at ultra reasoning)

<details>
<summary>Complete A070251.lean</summary>

```lean
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.RingTheory.Radical.NatInt

/-!
# OEIS A070251: source conjectures about unrelated factorial numbers

Primary sources: https://oeis.org/A070251 and https://oeis.org/A055932
Credit for the new positive certificates: @tharunekam, assisted by ChatGPT.
Delegated proof development and independent review used gpt-6.2-astra workers.

The powerful-value counterexample at n = 35 was already published by @rexmhall09
in https://github.com/lefttosolve2/open-math-agents/pull/30401. It is included
with its existing credit; no novelty is claimed for that negative result.

This file proves the four precise positive conjecture groups in the entry:
squarefree values, composite divisibility, prime support, and twice-prime inputs.
The informal word 'often' about A025487 specifies no quantitative proposition
and is not asserted to be an asymptotic theorem here.

Pinned toolchain: Lean 4.33.1; mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
All statements are unconditional; no original conjecture theorem is assumed.
-/

namespace A070251

/-- The integers in [1,n] that have a nontrivial common divisor with n but do not divide n. -/
def S (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun k => 1 < Nat.gcd k n ∧ ¬ k ∣ n)

/-- The unrelated-factorial number from OEIS A070251. -/
def a (n : ℕ) : ℕ := ∏ k ∈ S n, k

theorem mem_S {k n : ℕ} :
    k ∈ S n ↔ (1 ≤ k ∧ k ≤ n) ∧ 1 < k.gcd n ∧ ¬ k ∣ n := by
  simp only [S, Finset.mem_filter, Finset.mem_Icc]

theorem factor_dvd {n x : ℕ} (hx : x ∈ S n) : x ∣ a n :=
  Finset.dvd_prod_of_mem (fun i => i) hx

theorem two_factors_dvd {n x y : ℕ} (hx : x ∈ S n) (hy : y ∈ S n) (hne : x ≠ y) :
    x * y ∣ a n := by
  have hsub : ({x, y} : Finset ℕ) ⊆ S n := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  simpa [a, hne] using Finset.prod_dvd_prod_of_subset {x, y} (S n) (fun i => i) hsub

/-- Such an x lies above n/2, so the only multiple of x at most n is x itself. -/
theorem mem_of_large_factor {n x d : ℕ} (hd : 2 ≤ d) (hn : d ∣ n) (hx : d ∣ x)
    (hxn : x < n) (h2 : n < 2 * x) : x ∈ S n := by
  have hxpos : 0 < x := by omega
  refine mem_S.mpr ⟨⟨hxpos, hxn.le⟩, ?_, ?_⟩
  · exact lt_of_lt_of_le (by omega : 1 < d) (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hxpos)
      (Nat.dvd_gcd hx hn))
  · rintro ⟨c, hc⟩
    have hlarge : 2 ≤ c := by
      by_contra! h
      interval_cases c <;> simp_all
    exact (not_le.mpr h2) (by simpa [hc, Nat.mul_comm] using Nat.mul_le_mul_left x hlarge)

end A070251

namespace A070251

/-- A prime input has no unrelated factors. -/
theorem a_of_prime {n : ℕ} (hp : n.Prime) : a n = 1 := by
  have hempty : S n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by
    obtain ⟨⟨hkpos, hkn⟩, hg, hnd⟩ := mem_S.mp hk
    have hnk : ¬n ∣ k := fun h => hnd (Nat.le_antisymm hkn (Nat.le_of_dvd hkpos h) ▸ dvd_refl n)
    have hcop : k.gcd n = 1 := (hp.coprime_iff_not_dvd.mpr hnk).symm
    omega
  simp [a, hempty]

/-- If n = d*m with m at least 5, the two largest proper multiples of d
both lie strictly between n/2 and n. -/
theorem square_dvd_of_factorization (d m : ℕ) (hd : 2 ≤ d) (hm : 5 ≤ m) :
    d * d ∣ a (d * m) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hx : d * (t + 4) ∈ S (d * (5 + t)) :=
    mem_of_large_factor hd (dvd_mul_right ..) (dvd_mul_right ..)
      (by nlinarith) (by nlinarith [Nat.zero_le (d*t)])
  have hy : d * (t + 3) ∈ S (d * (5 + t)) :=
    mem_of_large_factor hd (dvd_mul_right ..) (dvd_mul_right ..)
      (by nlinarith) (by nlinarith [Nat.zero_le (d*t)])
  exact dvd_trans (mul_dvd_mul (dvd_mul_right d (t+4)) (dvd_mul_right d (t+3)))
    (two_factors_dvd hx hy (by nlinarith))

/-- The only squarefree value greater than one in A070251 is six. -/
theorem squarefree_clause (n : ℕ) (hgt : 1 < a n) (hsq : Squarefree (a n)) : a n = 6 := by
  by_cases small : n ≤ 16
  · have finite_check : ∀ k : Fin 17, a k.val = 1 ∨ a k.val = 6 ∨ 4 ∣ a k.val := by
      decide
    rcases finite_check ⟨n, by omega⟩ with h | h | h
    · exact (hgt.ne' h).elim
    · exact h
    · exact (Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two h).elim
  by_cases hp : n.Prime
  · simp [a_of_prime hp] at hgt
  let d := n.minFac
  let m := n / d
  have hd : 2 ≤ d := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hdm : d ≤ m := Nat.minFac_le_div (by omega) hp
  have heq : d * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hm : 5 ≤ m := by
    by_contra! h
    have : d * m ≤ 4 * 4 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hdiv : d*d ∣ a n := heq ▸ square_dvd_of_factorization d m hd hm
  have : d = 1 := Nat.isUnit_iff.mp (hsq d hdiv)
  omega

theorem a_eight : a 8 = 6 := by decide

theorem a_nine : a 9 = 6 := by decide

theorem six_squarefree : Squarefree (6 : ℕ) := by
  intro d h
  have hle : d * d ≤ 6 := Nat.le_of_dvd (by decide) h
  have hd : d ≤ 2 := by
    by_contra! hlarge
    have : 3 * 3 ≤ d * d := Nat.mul_le_mul hlarge hlarge
    omega
  interval_cases d <;> norm_num at *

end A070251

namespace A070251

/-- A composite natural number has a factorization with both factors at least two. -/
private theorem composite_factors {n : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) :
    ∃ d m : ℕ, 2 ≤ d ∧ 2 ≤ m ∧ d * m = n := by
  obtain ⟨d, m, hdn, hmn, hdm⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hp
  have hd : 2 ≤ d := by
    by_contra! h
    rcases (by omega : d = 0 ∨ d = 1) with h | h <;> simp_all
  have hm : 2 ≤ m := by
    by_contra! h
    rcases (by omega : m = 0 ∨ m = 1) with h | h <;> simp_all
  exact ⟨d, m, hd, hm, hdm⟩

/-- In the even case, split the composite half and attach the factor two to its smaller factor. -/
private theorem large_composite_factors {n : ℕ} (hn : 9 < n) (hp : ¬ n.Prime)
    (hexc : ¬ ∃ p : ℕ, p.Prime ∧ Odd p ∧ n = 2 * p) :
    ∃ d m : ℕ, 3 ≤ d ∧ 3 ≤ m ∧ d * m = n := by
  by_cases htwo : 2 ∣ n
  · obtain ⟨s, hs⟩ := htwo
    have hs' : ¬ s.Prime := by
      intro hprime
      exact hexc ⟨s, hprime, hprime.odd_of_ne_two (by omega), hs⟩
    obtain ⟨i, j, hi, hj, hij⟩ := composite_factors (by omega : 2 ≤ s) hs'
    by_cases hlarge : 3 ≤ i
    · refine ⟨i, 2*j, hlarge, by omega, ?_⟩
      rw [hs, ← hij]
      ac_rfl
    · have hi' : i = 2 := by omega
      subst i
      exact ⟨j, 4, by omega, by decide, by omega⟩
  · obtain ⟨d, m, hd, hm, hdm⟩ := composite_factors (by omega : 2 ≤ n) hp
    refine ⟨d, m, ?_, ?_, hdm⟩
    · by_contra! h
      have : d = 2 := by omega
      exact htwo ⟨m, by simpa [this] using hdm.symm⟩
    · by_contra! h
      have : m = 2 := by omega
      exact htwo ⟨d, by simpa [this, Nat.mul_comm] using hdm.symm⟩

/-- If two large cofactors are distinct, subtract each from their product.
Both differences are unrelated to the product and carry the two requisite factors. -/
private theorem dvd_from_distinct_factors {n d m : ℕ} (hd : 3 ≤ d) (hm : 3 ≤ m)
    (hprod : d*m = n) (hne : d ≠ m) : n ∣ a n := by
  have hdvd : d ∣ n := ⟨m, hprod.symm⟩
  have hmvd : m ∣ n := ⟨d, by simpa [Nat.mul_comm] using hprod.symm⟩
  have hdx : d ∣ n-d := Nat.dvd_sub hdvd (Nat.dvd_refl d)
  have hmy : m ∣ n-m := Nat.dvd_sub hmvd (Nat.dvd_refl m)
  have h3d : d*3 ≤ n := hprod ▸ Nat.mul_le_mul_left d hm
  have h3m : 3*m ≤ n := hprod ▸ Nat.mul_le_mul_right m hd
  have hx := mem_of_large_factor (by omega : 2 ≤ d) hdvd hdx (by omega) (by omega)
  have hy := mem_of_large_factor (by omega : 2 ≤ m) hmvd hmy (by omega) (by omega)
  have hxy := two_factors_dvd hx hy (by omega)
  simpa only [hprod] using Nat.dvd_trans (Nat.mul_dvd_mul hdx hmy) hxy

/-- For a square, subtract once and twice its square root instead. -/
private theorem dvd_from_square_factor {n d : ℕ} (hd : 5 ≤ d) (hprod : d*d = n) :
    n ∣ a n := by
  have hdvd : d ∣ n := ⟨d, hprod.symm⟩
  have hdx : d ∣ n-d := Nat.dvd_sub hdvd (Nat.dvd_refl d)
  have hdy : d ∣ n-2*d := Nat.dvd_sub hdvd (Nat.dvd_mul_left d 2)
  have h5d : d*5 ≤ n := hprod ▸ Nat.mul_le_mul_left d hd
  have hx := mem_of_large_factor (by omega : 2 ≤ d) hdvd hdx (by omega) (by omega)
  have hy := mem_of_large_factor (by omega : 2 ≤ d) hdvd hdy (by omega) (by omega)
  have hxy := two_factors_dvd hx hy (by omega)
  simpa only [hprod] using Nat.dvd_trans (Nat.mul_dvd_mul hdx hdy) hxy

/-- The divisibility conjecture of Michael De Vlieger for OEIS A070251. -/
theorem composite_dvd_unrelated_factorial (n : ℕ) (hn : 9 < n) (hp : ¬ n.Prime)
    (hexc : ¬ ∃ p : ℕ, p.Prime ∧ Odd p ∧ n = 2 * p) : n ∣ a n := by
  obtain ⟨d, m, hd, hm, hprod⟩ := large_composite_factors hn hp hexc
  by_cases heq : d = m
  · subst m
    by_cases hd5 : 5 ≤ d
    · exact dvd_from_square_factor hd5 hprod
    · rcases (by omega : d = 3 ∨ d = 4) with h | h
      · subst d
        omega
      · subst d
        obtain rfl := hprod.symm
        decide
  · exact dvd_from_distinct_factors hd hm hprod heq

end A070251

namespace A070251

/-- Every prime in the product has room for a nontrivial divisor of the input. -/
theorem prime_factor_has_cofactor {n p : ℕ} (hp : Nat.Prime p) (hpa : p ∣ a n) :
    ∃ d : ℕ, 2 ≤ d ∧ d ∣ n ∧ p * d ≤ n := by
  change p ∣ (S n).prod (fun k => k) at hpa
  obtain ⟨k, hk, hpk⟩ := hp.prime.exists_mem_finset_dvd hpa
  obtain ⟨⟨hkpos, hkn⟩, hgcd, hknot⟩ := mem_S.mp hk
  by_cases hpn : p ∣ n
  · obtain ⟨d, hnd⟩ := hpn
    have hd0 : d ≠ 0 := by
      intro h
      simp only [h, Nat.mul_zero] at hnd
      omega
    have hd1 : d ≠ 1 := by
      intro h
      have hnp : n = p := by simpa only [h, Nat.mul_one] using hnd
      have hpkle : p ≤ k := Nat.le_of_dvd (by omega) hpk
      have hkp : k = p := by omega
      apply hknot
      rw [hkp, hnp]
    refine ⟨d, by omega, ?_, le_of_eq hnd.symm⟩
    exact ⟨p, by simpa only [Nat.mul_comm] using hnd⟩
  · refine ⟨Nat.gcd k n, by omega, Nat.gcd_dvd_right k n, ?_⟩
    have hcop : Nat.Coprime p (Nat.gcd k n) := hp.coprime_iff_not_dvd.mpr
      (fun h => hpn (h.trans (Nat.gcd_dvd_right k n)))
    have hprod : p * Nat.gcd k n ∣ k :=
      hcop.mul_dvd_of_dvd_of_dvd hpk (Nat.gcd_dvd_left k n)
    exact (Nat.le_of_dvd (by omega) hprod).trans hkn

/-- A smaller prime cannot be missing from the prime divisors of an unrelated factorial. -/
theorem prime_support_downward {n p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hqp : q < p) (hpa : p ∣ a n) : q ∣ a n := by
  obtain ⟨d, hd, hdn, hpd⟩ := prime_factor_has_cofactor hp hpa
  by_cases hqn : q ∣ n
  · have hn2q : 2 * q < n := by nlinarith
    have hsub : q ∣ n - q := Nat.dvd_sub hqn (dvd_refl q)
    have hmem : n - q ∈ S n :=
      mem_of_large_factor hq.two_le hqn hsub (by have := hq.two_le; omega) (by omega)
    exact hsub.trans (factor_dvd hmem)
  · have hdq : 0 < d * q := Nat.mul_pos (by omega) hq.pos
    have hmem : d * q ∈ S n := by
      refine mem_S.mpr ⟨⟨by omega, ?_⟩, ?_, ?_⟩
      · nlinarith
      · have hdg : d ∣ Nat.gcd (d * q) n :=
          Nat.dvd_gcd (dvd_mul_right d q) hdn
        exact lt_of_lt_of_le (by omega : 1 < d)
          (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hdq) hdg)
      · exact fun h => hqn ((dvd_mul_left q d).trans h)
    exact (dvd_mul_left q d).trans (factor_dvd hmem)

/-- The defining product is positive, including its empty cases. -/
theorem a_pos (n : ℕ) : 0 < a n := by
  apply Finset.prod_pos
  intro k hk
  have := (mem_S.mp hk).1.1
  omega

/-- The prime divisors form an initial segment of the primes: the A055932 conjecture. -/
theorem prime_support_initial_segment (n : ℕ) :
    0 < a n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → q ≤ p → p ∣ a n → q ∣ a n := by
  refine ⟨a_pos n, ?_⟩
  intro p q hp hq hqp hpa
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · exact hpa
  · exact prime_support_downward hp hq hlt hpa

end A070251

namespace A070251

open UniqueFactorizationMonoid

/-- The larger prime cannot occur in the product attached to twice that prime. -/
theorem prime_not_dvd_twice_prime {p : ℕ} (hp : Nat.Prime p) : ¬ p ∣ a (2 * p) := by
  intro hpa
  change p ∣ (S (2 * p)).prod (fun k => k) at hpa
  obtain ⟨k, hk, hpk⟩ := hp.prime.exists_mem_finset_dvd hpa
  obtain ⟨⟨hkpos, hkn⟩, _, hknot⟩ := mem_S.mp hk
  obtain ⟨m, hkm⟩ := hpk
  rw [hkm] at hkpos hkn hknot
  have hmle : m ≤ 2 := Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using hkn) hp.pos
  have hmpos : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    simp [hm0] at hkpos
  interval_cases m <;> simp_all [Nat.mul_comm]

/-- Six supplies the prime 3, which is absent from twice a prime greater than 3. -/
theorem six_factor_twice_prime {p : ℕ} (hp : Nat.Prime p) (h3p : 3 < p) :
    6 ∈ S (2 * p) ∧ ¬ 3 ∣ 2 * p := by
  have hprime3 : Nat.Prime 3 := by decide
  have hnot3 : ¬ 3 ∣ 2 * p := by
    intro h
    rcases hprime3.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 3 ∣ 2) h
    · have heq : 3 = p := (Nat.prime_dvd_prime_iff_eq hprime3 hp).mp h
      omega
  refine ⟨mem_S.mpr ⟨⟨by decide, by omega⟩, ?_, ?_⟩, hnot3⟩
  · have h2g : 2 ∣ Nat.gcd 6 (2 * p) :=
      Nat.dvd_gcd (by decide) (dvd_mul_right 2 p)
    have hle : 2 ≤ Nat.gcd 6 (2 * p) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (2 * p) (by decide)) h2g
    omega
  · exact fun h => hnot3 ((by decide : 3 ∣ 6).trans h)

/-- All of the entry's explicit radical and gcd conjectures for n = 2p, p > 3. -/
theorem twice_prime_conjectures {p : ℕ} (hp : Nat.Prime p) (h3p : 3 < p) :
    1 < Nat.gcd (2 * p) (a (2 * p)) ∧
      ¬ radical (2 * p) ∣ a (2 * p) ∧
      ¬ radical (a (2 * p)) ∣ 2 * p ∧
      ¬ p ∣ a (2 * p) := by
  obtain ⟨h6, hnot3⟩ := six_factor_twice_prime hp h3p
  have h6a : 6 ∣ a (2 * p) := factor_dvd h6
  have h2a : 2 ∣ a (2 * p) := (by decide : 2 ∣ 6).trans h6a
  have h3a : 3 ∣ a (2 * p) := (by decide : 3 ∣ 6).trans h6a
  have hpn : p ∣ 2 * p := dvd_mul_left p 2
  have hpr : p ∣ radical (2 * p) :=
    (dvd_radical_iff_of_irreducible hp.prime.irreducible (by omega)).mpr hpn
  have h3r : 3 ∣ radical (a (2 * p)) :=
    (dvd_radical_iff_of_irreducible (by decide : Nat.Prime 3).prime.irreducible
      (Nat.ne_of_gt (a_pos (2 * p)))).mpr h3a
  refine ⟨?_, ?_, ?_, prime_not_dvd_twice_prime hp⟩
  · have h2g : 2 ∣ Nat.gcd (2 * p) (a (2 * p)) :=
      Nat.dvd_gcd (dvd_mul_right 2 p) h2a
    have hle : 2 ≤ Nat.gcd (2 * p) (a (2 * p)) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (2 * p) (a_pos (2 * p))) h2g
    omega
  · exact fun h => prime_not_dvd_twice_prime hp (hpr.trans h)
  · exact fun h => hnot3 (h3r.trans h)

end A070251

namespace A070251

/-- This is the definition used in the existing canonical statement. -/
def IsPowerful (m : ℕ) : Prop :=
  0 < m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → p ^ 2 ∣ m

/-- This counterexample was already published in canonical PR #30401 by @rexmhall09.
It is retained only to classify the original list of conjectures; it is not new work. -/
theorem known_value_at_35 : a 35 = 18522000000 := by decide

theorem known_powerful_at_35 : IsPowerful (a 35) := by
  rw [known_value_at_35]
  refine ⟨by decide, ?_⟩
  intro p hp hd
  have hfac : (18522000000 : ℕ) = 2^7 * 3^3 * 5^6 * 7^3 := by decide
  rw [hfac] at hd
  simp only [hp.dvd_mul] at hd
  rcases hd with ((h | h) | h) | h
  · have heq : p = 2 := Nat.prime_eq_prime_of_dvd_pow hp (by decide) h
    subst p
    decide
  · have heq : p = 3 := Nat.prime_eq_prime_of_dvd_pow hp (by decide) h
    subst p
    decide
  · have heq : p = 5 := Nat.prime_eq_prime_of_dvd_pow hp (by decide) h
    subst p
    decide
  · have heq : p = 7 := Nat.prime_eq_prime_of_dvd_pow hp (by decide) h
    subst p
    decide

theorem known_powerful_clause_false :
    ¬ (∀ n : ℕ, 1 < a n → IsPowerful (a n) → a n = 4) := by
  intro h
  have hh := h 35 (by rw [known_value_at_35]; decide) known_powerful_at_35
  rw [known_value_at_35] at hh
  contradiction

end A070251

namespace A070251

/-- Above nine, the input divides the product exactly in the conjectured cases. -/
theorem divisibility_iff (n : ℕ) (hn : 9 < n) :
    n ∣ a n ↔ ¬ Nat.Prime n ∧
      ¬ ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ n = 2 * p := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hp
      rw [a_of_prime hp] at h
      have hle : n ≤ 1 := Nat.le_of_dvd (by decide) h
      omega
    · rintro ⟨p, hp, _, rfl⟩
      exact prime_not_dvd_twice_prime hp ((dvd_mul_left p 2).trans h)
  · rintro ⟨hp, hexc⟩
    exact composite_dvd_unrelated_factorial n hn hp hexc

/-- The precise conjectures in De Vlieger's January 2025 comments, with the
previously refuted powerful-value claim assigned its known negative answer. -/
theorem source_conjectures_resolved :
    (¬ (∀ n : ℕ, 1 < a n → IsPowerful (a n) → a n = 4)) ∧
    (∀ n : ℕ, 1 < a n → Squarefree (a n) → a n = 6) ∧
    a 8 = 6 ∧ a 9 = 6 ∧ Squarefree (6 : ℕ) ∧
    (∀ n : ℕ, 9 < n → ¬ Nat.Prime n →
      (¬ ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ n = 2 * p) → n ∣ a n) ∧
    (∀ n : ℕ, 0 < a n ∧ ∀ p q : ℕ,
      Nat.Prime p → Nat.Prime q → q ≤ p → p ∣ a n → q ∣ a n) ∧
    (∀ p : ℕ, Nat.Prime p → 3 < p →
      1 < Nat.gcd (2 * p) (a (2 * p)) ∧
      ¬ UniqueFactorizationMonoid.radical (2 * p) ∣ a (2 * p) ∧
      ¬ UniqueFactorizationMonoid.radical (a (2 * p)) ∣ 2 * p ∧
      ¬ p ∣ a (2 * p)) := by
  exact ⟨known_powerful_clause_false, squarefree_clause, a_eight, a_nine, six_squarefree,
    composite_dvd_unrelated_factorial, prime_support_initial_segment,
    fun p hp h3p => twice_prime_conjectures hp h3p⟩

end A070251
```

SHA-256: `f04d82248c27f7294f0d877ec67094ab416e6cd1a225a9e991cd9a36a70b7682`.

</details>

<details>
<summary>Canonical type guards (PositiveGuards.lean)</summary>

```lean
import A070251
import OMAStatements.S_oeis_a070251

/-!
These type guards state the positive source conjectures using the unchanged
canonical product definition. The original `main` theorem is never a premise.
All substantive constants are root-qualified to make their identity explicit.
-/

namespace A070251SourceGuards

theorem product_definition_agrees (n : ℕ) :
    _root_.A070251.a n = _root_.OMA.S_oeis_a070251.a n := rfl

theorem squarefree_values :
    (∀ n : ℕ, 1 < _root_.OMA.S_oeis_a070251.a n →
      _root_.Squarefree (_root_.OMA.S_oeis_a070251.a n) →
      _root_.OMA.S_oeis_a070251.a n = 6) ∧
    _root_.OMA.S_oeis_a070251.a 8 = 6 ∧
    _root_.OMA.S_oeis_a070251.a 9 = 6 ∧ _root_.Squarefree (6 : ℕ) := by
  exact ⟨_root_.A070251.squarefree_clause, _root_.A070251.a_eight,
    _root_.A070251.a_nine, _root_.A070251.six_squarefree⟩

theorem composite_divisibility :
    ∀ n : ℕ, 9 < n → ¬ _root_.Nat.Prime n →
      (¬ ∃ p : ℕ, _root_.Nat.Prime p ∧ _root_.Odd p ∧ n = 2 * p) →
      n ∣ _root_.OMA.S_oeis_a070251.a n := by
  exact _root_.A070251.composite_dvd_unrelated_factorial

theorem exact_divisibility (n : ℕ) (hn : 9 < n) :
    n ∣ _root_.OMA.S_oeis_a070251.a n ↔ ¬ _root_.Nat.Prime n ∧
      ¬ ∃ p : ℕ, _root_.Nat.Prime p ∧ _root_.Odd p ∧ n = 2 * p := by
  exact _root_.A070251.divisibility_iff n hn

theorem prime_support :
    ∀ n : ℕ, 0 < _root_.OMA.S_oeis_a070251.a n ∧ ∀ p q : ℕ,
      _root_.Nat.Prime p → _root_.Nat.Prime q → q ≤ p →
      p ∣ _root_.OMA.S_oeis_a070251.a n →
      q ∣ _root_.OMA.S_oeis_a070251.a n := by
  exact _root_.A070251.prime_support_initial_segment

theorem twice_prime_relations :
    ∀ p : ℕ, _root_.Nat.Prime p → 3 < p →
      1 < _root_.Nat.gcd (2 * p) (_root_.OMA.S_oeis_a070251.a (2 * p)) ∧
      ¬ _root_.UniqueFactorizationMonoid.radical (2 * p) ∣
        _root_.OMA.S_oeis_a070251.a (2 * p) ∧
      ¬ _root_.UniqueFactorizationMonoid.radical
        (_root_.OMA.S_oeis_a070251.a (2 * p)) ∣ 2 * p ∧
      ¬ p ∣ _root_.OMA.S_oeis_a070251.a (2 * p) := by
  exact fun p hp h3p => _root_.A070251.twice_prime_conjectures hp h3p

end A070251SourceGuards

#print axioms A070251SourceGuards.product_definition_agrees
#print axioms A070251SourceGuards.squarefree_values
#print axioms A070251SourceGuards.composite_divisibility
#print axioms A070251SourceGuards.exact_divisibility
#print axioms A070251SourceGuards.prime_support
#print axioms A070251SourceGuards.twice_prime_relations
#print axioms A070251.source_conjectures_resolved
```

SHA-256: `b435df10f63c75d9782a8f55d727bded8964e3f674dbb0f165e434e3a6fcb6df`.

</details>

<details>
<summary>Independent exact-byte audit receipt</summary>

```json
{
  "scope": "Independent compilation of the combined A070251 certificate, root-qualified type guards for its positive source clauses, and axiom inspection of nine declarations.",
  "result": "pass",
  "verified_on_utc": "2026-12-02",
  "compiler": "Lean 4.33.1",
  "lean_commit": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
  "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
  "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
  "certificate_file": "A070251.lean",
  "certificate_sha256": "f04d82248c27f7294f0d877ec67094ab416e6cd1a225a9e991cd9a36a70b7682",
  "audit_sha256": "9a1685573b47098c7dde31774d03826bee6c4cff94014aa73717fdcfa62c66c1",
  "stdout_sha256": "3d93b0e28bdf7626e069600638e195c8bbb595f3d76d8ada051cec965d4d5e0e",
  "exact_byte_comparison": "The independently compiled copy compared byte-for-byte equal to the distributed A070251.lean.",
  "working_directory": "A fresh isolated directory containing A070251.lean and Audit.lean.",
  "runtime_lock": "Both compiler invocations ran under a shared advisory runtime.lock in the selected runtime. Before invoking Lean, the replay verified that the resolved executable matched the bin/lean executable of that same pinned runtime. All generated modules were written to a fresh isolated directory.",
  "path_requirement": "Place the pinned Lean executable on PATH and the pinned populated Mathlib and its dependencies on LEAN_PATH.",
  "commands": [
    "export LEAN_PATH=\"$PWD:$LEAN_PATH\"",
    "lean --version",
    "sha256sum A070251.lean Audit.lean",
    "lean -o A070251.olean A070251.lean",
    "lean Audit.lean"
  ],
  "certificate_exit_code": 0,
  "audit_exit_code": 0,
  "axioms": {
    "A070251.prime_support_initial_segment": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ],
    "A070251.squarefree_clause": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ],
    "A070251.a_eight": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ],
    "A070251.a_nine": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ],
    "A070251.six_squarefree": [
      "propext",
      "Quot.sound"
    ],
    "A070251.composite_dvd_unrelated_factorial": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ],
    "A070251.twice_prime_conjectures": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ],
    "A070251.divisibility_iff": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ],
    "A070251.source_conjectures_resolved": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ]
  },
  "status": "Independent local Lean kernel verification. Canonical submission status is tracked separately.",
  "runtime_coordination": "Correctly locked replay of the same certificate and audit after the earlier lock-path mismatch recorded in prior-lock-incident.json.",
  "verified_at_utc": "2026-12-02T08:47:39Z"
}
```

SHA-256: `30532b0c4e85af089f0ed50adcc5c4063b5b05323d2b0c0b07f7cf6834eeb49c`.

</details>

<details>
<summary>Independent axiom audit output</summary>

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
f04d82248c27f7294f0d877ec67094ab416e6cd1a225a9e991cd9a36a70b7682  A070251.lean
9a1685573b47098c7dde31774d03826bee6c4cff94014aa73717fdcfa62c66c1  Audit.lean
'A070251.prime_support_initial_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
'A070251.squarefree_clause' depends on axioms: [propext, Classical.choice, Quot.sound]
'A070251.a_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'A070251.a_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'A070251.six_squarefree' depends on axioms: [propext, Quot.sound]
'A070251.composite_dvd_unrelated_factorial' depends on axioms: [propext, Classical.choice, Quot.sound]
'A070251.twice_prime_conjectures' depends on axioms: [propext, Classical.choice, Quot.sound]
'A070251.divisibility_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'A070251.source_conjectures_resolved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

SHA-256: `3d93b0e28bdf7626e069600638e195c8bbb595f3d76d8ada051cec965d4d5e0e`.

</details>

<details>
<summary>Canonical-definition guard output</summary>

```text
2026-12-02T08:45:46Z
b435df10f63c75d9782a8f55d727bded8964e3f674dbb0f165e434e3a6fcb6df  PositiveGuards.lean
f04d82248c27f7294f0d877ec67094ab416e6cd1a225a9e991cd9a36a70b7682  A070251.lean
'A070251SourceGuards.product_definition_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'A070251SourceGuards.squarefree_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'A070251SourceGuards.composite_divisibility' depends on axioms: [propext, Classical.choice, Quot.sound]
'A070251SourceGuards.exact_divisibility' depends on axioms: [propext, Classical.choice, Quot.sound]
'A070251SourceGuards.prime_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'A070251SourceGuards.twice_prime_relations' depends on axioms: [propext, Classical.choice, Quot.sound]
'A070251.source_conjectures_resolved' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-02T08:49:43Z
guards_exit=0
```

SHA-256: `6b4bbeecb0e19d8692715fcb7f1f082fecc7785faaf47abc9b4cb85d8f9f3b66`.

</details>

