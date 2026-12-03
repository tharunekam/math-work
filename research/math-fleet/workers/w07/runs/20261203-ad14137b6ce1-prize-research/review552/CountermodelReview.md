# A countermodel to selected numerical routes for Erdős Problem 552(ii)

**Status:** independent mathematical review draft, 2026-12-03. The arguments below are handwritten mathematical proofs, not a new Lean checker receipt. No graph construction, proof of the prize conjecture, or disproof of the prize conjecture is claimed. This draft is prepared for subsequent Lean formalization by the parent session.

## 1. Purpose and exact scope

Write

\[
f(n)=R(C_4,K_{1,n}).
\]

The prize question formalized as `Erdos552.erdos_552.parts.ii` asks whether, for every real \(c>0\), infinitely many natural numbers \(n\) satisfy

\[
f(n)\le n+\sqrt n-c.
\]

We construct an **abstract natural-number sequence** satisfying the specific numerical properties listed below while making every one of these positive-deficit sets empty. Consequently those numerical properties, by themselves, cannot imply the prize conjecture. Additional information beyond this enumerated numerical system is required; that could include graph structure or further numerical information.

This is not a proposed formula for the Ramsey number. For example, the model gives \(F(3)=5\), whereas the known Ramsey value is \(f(3)=6\). We do not claim the model matches every known finite value, every exact-value family in the literature, or every possible consequence of graph theory. The logical conclusion applies precisely to the assumptions explicitly proved below.

## 2. Definition and elementary square-root facts

For \(n\in\mathbb N\), let \(s(n)=\lfloor\sqrt n\rfloor\), equivalently Lean's `Nat.sqrt n`. Define

\[
F(0)=1,\qquad F(1)=4,\qquad
F(n)=n+s(n)+1\quad(n\ge2).
\]

The exceptional value at 1 matches \(R(C_4,K_{1,1})=4\); the value at 0 matches the one-vertex star convention. Neither convention creates the obstruction at large indices.

For every \(n\), integer square-root arithmetic gives

\[
s(n)^2\le n<(s(n)+1)^2.
\tag{2.1}
\]

In particular,

\[
s(n)\le n,\qquad \sqrt n<s(n)+1.
\tag{2.2}
\]

Inspection of the two exceptional cases and the defining formula gives the useful global bound

\[
F(n)\ge n+s(n)+1\quad\text{for every }n\in\mathbb N.
\tag{2.3}
\]

At \(n=0\) this is equality; at \(n=1\) it is \(4\ge3\); for \(n\ge2\) it is equality.

## 3. Monotonicity and Chen's increment bound

**Claim.** \(F\) is nondecreasing, and for every \(n\ge1\),

\[
F(n)\le F(n+1)\le F(n)+2.
\tag{3.1}
\]

For \(n\ge2\), monotonicity of the square root gives \(s(n)\le s(n+1)\). From \(n<(s(n)+1)^2\), integrality gives \(n+1\le(s(n)+1)^2\), and hence \(s(n+1)\le s(n)+1\). Thus

\[
F(n+1)-F(n)=1+s(n+1)-s(n)\in\{1,2\}.
\]

At \(n=1\), \(F(1)=F(2)=4\), so the increment is zero. At \(n=0\), \(F(0)=1<F(1)=4\), establishing monotonicity there, but the increment is three. **The upper increment bound is intentionally stated only for \(n\ge1\), exactly as in the registered R1.H2 and Chen's theorem.**

## 4. Square and prime-power anchors

If \(r,t\in\mathbb N\), \(t\le2r\), and \(r^2+t\ge2\), then

\[
r^2\le r^2+t\le r^2+2r<(r+1)^2,
\]

so \(s(r^2+t)=r\), and therefore

\[
F(r^2+t)=r^2+t+r+1.
\tag{4.1}
\]

Consequences:

1. For every integer \(r\ge2\),
   \[
   F(r^2)=r^2+r+1.
   \tag{4.2}
   \]
   In particular this holds for every prime and every nontrivial prime power. Thus the model satisfies R1.H1, and even the stronger condition at all integer squares \(r\ge2\).
2. For every integer \(r\ge1\),
   \[
   F(r^2+1)=r^2+r+2.
   \tag{4.3}
   \]
   The boundary \(r=1\) is valid because the argument is 2. The assertion with \(r=0\) would be false and is not used.
3. For every integer \(m\ge2\),
   \[
   F(m^2+3)=m^2+m+4.
   \tag{4.4}
   \]
   Indeed \(3\le2m\). This implies the upper bound in Boza's surviving infinite family, whose hypotheses are \(m\equiv2\pmod6\) and \(m\ge8\). The model satisfies that bound with equality, without needing the congruence restriction.

The square anchor at \(r=1\) is excluded in (4.2): \(F(1)=4\), not 3. This does not affect any prime-square anchor, because primes are at least 2.

## 5. Parsons-type upper bounds

**Claim.** For every \(n\ge2\),

\[
F(n)\le n+\left\lceil\sqrt{n-1}\right\rceil+1.
\tag{5.1}
\]

All square roots and ceilings in this section are ordinary real ones. To prove the claim, it is enough to show

\[
s(n)\le\left\lceil\sqrt{n-1}\right\rceil.
\]

We prove the stronger useful integer implication: if \(n\ge2\) and \(t\in\mathbb N\) satisfies \(n-1\le t^2\), then \(s(n)\le t\). Otherwise \(t+1\le s(n)\), so

\[
(t+1)^2\le s(n)^2\le n\le t^2+1.
\]

This forces \(2t\le0\), hence \(t=0\) and \(n\le1\), contrary to \(n\ge2\). Taking \(t=\lceil\sqrt{n-1}\rceil\) proves (5.1).

The model consequently also satisfies the weaker familiar upper bound

\[
F(n)\le n+\lceil\sqrt n\rceil+1.
\tag{5.2}
\]

For completeness it satisfies the alternative floor form

\[
F(n)\le n+\lfloor\sqrt{n-1}\rfloor+2,
\tag{5.3}
\]

because \(s(n)\le s(n-1)+1\). None of these assertions is made at \(n=1\), where some of the displayed bounds would fail.

## 6. Boza's functional disjunction

**Claim.** For all \(a,b\in\mathbb N\),

\[
F(a)\ge a+b\quad\text{or}\quad F(a+b)\le a+2b.
\tag{6.1}
\]

This slightly strengthens the positive-integer domain in the paper and handles the exceptional values of \(F\) uniformly.

If \(F(a)\ge a+b\), there is nothing to prove. Otherwise put \(s=s(a)\). By (2.3),

\[
a+s+1\le F(a)<a+b,
\]

so \(b\ge s+2\). In particular \(b\ge2\) and \(a+b\ge2\), so the regular formula for \(F(a+b)\) applies. Since \(s+1\le b-1\), (2.1) yields

\[
a+b<(s+1)^2+b\le(b-1)^2+b=b^2-b+1\le b^2.
\]

Thus \(s(a+b)<b\), and hence \(s(a+b)+1\le b\). Therefore

\[
F(a+b)=a+b+s(a+b)+1\le a+2b.
\]

This proves (6.1), including \(a=0\), \(a=1\), and \(b=0\). The exceptional value \(F(1)=4\) only strengthens the first alternative.

### 6.1. First functional corollary

Using natural-number truncated subtraction, for every \(n\in\mathbb N\),

\[
F(2n+1-F(n))\ge n.
\tag{6.2}
\]

At \(n=0\), the argument is 0 and the conclusion is \(1\ge0\). At \(n=1\), the argument is again 0, and the conclusion is \(1\ge1\).

For \(n\ge2\), put \(s=s(n)\) and \(a=n-s\), \(b=s\). As \(s\le n\), we have \(a+b=n\) and \(a+2b=n+s=F(n)-1\). The second alternative of (6.1) is therefore impossible, and its first alternative gives \(F(n-s)\ge n\). Since \(F(n)=n+s+1\), the natural-number identity \(2n+1-F(n)=n-s\) proves (6.2).

**Parentheses matter in Lean:** the intended index here is `2 * n + 1 - F n`. At large \(n\) it agrees with `2 * n - F n + 1`; at the exceptional indices it need not. The displayed proof uses the former expression and separately checks those indices.

### 6.2. Second functional corollary

For every \(n\in\mathbb N\),

\[
F(F(n)+1)\le2F(n)-n+2.
\tag{6.3}
\]

By (2.3), \(F(n)\ge n\). Apply (6.1) with \(a=n\) and \(b=F(n)-n+1\). Then \(a+b=F(n)+1\), so its first alternative would assert \(F(n)\ge F(n)+1\), which is impossible. The second alternative gives

\[
F(F(n)+1)\le n+2(F(n)-n+1)=2F(n)-n+2.
\]

All natural-number subtractions in this calculation are legitimate because \(F(n)\ge n\). It also covers \(n=0,1\).

## 7. Every positive-deficit set is empty

For every \(n\), (2.2) and (2.3) give the strict real inequality

\[
F(n)>n+\sqrt n.
\tag{7.1}
\]

Consequently, for every real \(c\ge0\),

\[
\{n\in\mathbb N:F(n)\le n+\sqrt n-c\}=\varnothing.
\tag{7.2}
\]

In particular the analogue of Erdős 552(ii) with \(F\) in place of the actual Ramsey number is false. This conclusion includes \(n=0,1\); it does not rely on discarding finitely many exceptional indices.

The standard coarse lower estimate \(F(n)\ge n+\sqrt n-6n^{11/40}\) is also automatic from (7.1), so adding that lower estimate cannot eliminate this countermodel.

## 8. Exact obstruction to the registered R1 jump-count strategy

For \(1\le n\le p^2\), define

\[
Z=\#\{i\in[n,p^2):F(i+1)=F(i)\},\qquad
T=\#\{i\in[n,p^2):F(i+1)=F(i)+2\}.
\]

The zero/one/two increment identity used by R1 gives

\[
F(p^2)+Z+n=F(n)+p^2+T.
\tag{8.1}
\]

For \(p\ge2\), substitute (4.2) into (8.1). The proposed R1.H3 inequality

\[
Z+p+K+1\le T+s(n)
\tag{8.2}
\]

is then algebraically equivalent to

\[
F(n)+K\le n+s(n).
\tag{8.3}
\]

But (2.3) makes (8.3) impossible for every \(K\ge0\). Therefore this model satisfies both R1.H1 and R1.H2 and violates R1.H3, even without imposing R1.H3's additional requirement that \(p\) be the first prime whose square is at least \(n\).

For \(n\ge2\), there are no stationary steps and \(T=p-s(n)\). Then (8.2) would simplify to \(K+1\le0\). At \(n=1\), the one stationary step is correctly handled by (8.1); no exceptional loophole exists.

This pinpoints the missing mathematics: a proof about actual graphs must force additional net double jumps beyond the square-root baseline. The telescoping identity and the known increment/anchor conditions do not supply that information.

## 9. Exact proposed Lean declarations

The following is an API plan, not a checked Lean file. The proofs should use `Nat.sqrt`, elementary natural-number arithmetic, and real square-root/ceiling conversion lemmas from Mathlib. The mathematical arguments above do not require importing any unproved Erdős declaration.

```lean
import Mathlib

namespace Erdos552NumericalCountermodel

def F (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then 4 else n + Nat.sqrt n + 1

-- Simplification and a bound valid at all indices.
theorem F_zero : F 0 = 1
theorem F_one : F 1 = 4
theorem F_regular {n : ℕ} (hn : 2 ≤ n) : F n = n + Nat.sqrt n + 1
theorem F_ge_baseline (n : ℕ) : n + Nat.sqrt n + 1 ≤ F n

-- Exactly the numerical assumptions in R1.H2, plus global monotonicity.
theorem F_mono : Monotone F
theorem F_step {n : ℕ} (hn : 1 ≤ n) :
    F n ≤ F (n + 1) ∧ F (n + 1) ≤ F n + 2

-- Square intervals and all needed anchors.
theorem F_square_interval {r t : ℕ}
    (hlarge : 2 ≤ r ^ 2 + t) (ht : t ≤ 2 * r) :
    F (r ^ 2 + t) = r ^ 2 + t + r + 1
theorem F_square {r : ℕ} (hr : 2 ≤ r) :
    F (r ^ 2) = r ^ 2 + r + 1
theorem F_prime_square {p : ℕ} (hp : p.Prime) :
    F (p ^ 2) = p ^ 2 + p + 1
theorem F_square_add_one {r : ℕ} (hr : 1 ≤ r) :
    F (r ^ 2 + 1) = r ^ 2 + r + 2
theorem F_square_add_three {m : ℕ} (hm : 2 ≤ m) :
    F (m ^ 2 + 3) = m ^ 2 + m + 4

-- Integer helper for the ceiling bound.
theorem sqrt_le_of_pred_le_sq {n t : ℕ}
    (hn : 2 ≤ n) (ht : n - 1 ≤ t ^ 2) : Nat.sqrt n ≤ t
theorem F_parsons_ceil {n : ℕ} (hn : 2 ≤ n) :
    (F n : ℝ) ≤ (n : ℝ) +
      (⌈Real.sqrt ((n - 1 : ℕ) : ℝ)⌉₊ : ℝ) + 1
theorem F_parsons_floor {n : ℕ} (hn : 2 ≤ n) :
    F n ≤ n + Nat.sqrt (n - 1) + 2

-- Boza's disjunction and its two natural-number corollaries.
theorem F_boza (a b : ℕ) :
    a + b ≤ F a ∨ F (a + b) ≤ a + 2 * b
theorem F_boza_lower (n : ℕ) : n ≤ F (2 * n + 1 - F n)
theorem F_boza_upper (n : ℕ) : F (F n + 1) ≤ 2 * F n - n + 2

-- The model's deficit is negative at every index.
theorem F_gt_sqrt (n : ℕ) : (n : ℝ) + Real.sqrt n < (F n : ℝ)
theorem F_deficit_set_empty {c : ℝ} (hc : 0 ≤ c) :
    {n : ℕ | (F n : ℝ) ≤ (n : ℝ) + Real.sqrt n - c} = ∅
theorem F_not_prize_analogue :
    ¬ (∀ c : ℝ, 0 < c → Set.Infinite
      {n : ℕ | (F n : ℝ) ≤ (n : ℝ) + Real.sqrt n - c})

-- Optional exact connection to the registered R1.H3 numerical predicate.
open scoped Classical in
def JumpBalance (K n p : ℕ) : Prop :=
  ((Finset.Ico n (p ^ 2)).filter (fun i => F (i + 1) = F i)).card
      + p + K + 1 ≤
    ((Finset.Ico n (p ^ 2)).filter (fun i => F (i + 1) = F i + 2)).card
      + Nat.sqrt n

theorem F_no_jump_balance {K n p : ℕ}
    (hn : 1 ≤ n) (hp : 2 ≤ p) (hnp : n ≤ p ^ 2) :
    ¬ JumpBalance K n p

end Erdos552NumericalCountermodel
```

For `F_no_jump_balance`, first prove the generic telescoping lemma for a sequence with increments in `{0,1,2}`; the existing registered reduction has a self-contained induction proof of exactly this lemma. Reusing that *idea* does not require depending on its imported Erdős problem statement. Once the telescoping identity is available, the contradiction follows from natural-number linear arithmetic using `F_square` and `F_ge_baseline`.

## 10. Source and review provenance

- Original problem and $100 offer: S. Burr, P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp, *Some Complete Bipartite Graph–Tree Ramsey Numbers*, Annals of Discrete Mathematics 41 (1989), Section 4, printed pages 88–89. Primary scan: https://www.renyi.hu/~p_erdos/1989-32.pdf . The paper asks for unbounded deficits and offers the reward for a proof or disproof.
- Chen increment bound: Guantao Chen, *A result on C4-star Ramsey numbers*, Discrete Mathematics 163 (1997), 243–246, https://doi.org/10.1016/0012-365X(95)00340-3 .
- Boza: Luis Boza, *Exact values and bounds for Ramsey numbers of C4 versus a star graph*, arXiv:2409.12770v2, revised 2026-06-12, https://arxiv.org/html/2409.12770v2 . The numerical properties reviewed here are its Corollary 3, Theorem 4, Theorem 6, and Corollaries 7–8. Version 1 contains additional material not retained in version 2; this draft does not rely on that removed material.
- Registered R1 reviewed read-only: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos552.erdos_552.parts.ii.R1.lean . Local reviewed source: `/workspace/scratch/254f0766b83a/lean-runtime/checker/reductions/Erdos552.erdos_552.parts.ii.R1.lean`, SHA-256 `d43ae6b4b407c0ad3764a0a2fdf2b84a7ab4a2fda480d4a5255537a795c9ab65`.
- Exact source target: https://lefttosolve.com/p/Erdos552.erdos_552.parts.ii .

**Interpretation:** this is a limitation result for selected proof strategies. It establishes neither the existence of graphs realizing \(F\) nor the failure of the original prize conjecture. It should not be submitted as `OMA.disproof` of `Erdos552.erdos_552.parts.ii`.
