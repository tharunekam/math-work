# Registered-target gap audit

Session: `sess-20261210-0106-062e`.

Proposed repository path: `verification/pointwise-representability/session-062e/registered-target-gap-audit.md`.

This is the preserved read-only audit prepared while the session's 18-name run `48452869057` awaited acceptance. Status language below refers to that audit snapshot. No Lean compiler or kernel command was executed as part of this audit; archived receipts were inspected and source identities were checked. A later run result must be recorded separately. This document makes no registered-proof acceptance claim.

## Result

**The finite-sieve pipeline does not yet discharge a registered leaf.** The inspected canonical path has H1, which is already proved, and H2, which remains the full representation problem for inputs not divisible by four. Completing the 9239 sieve would establish a substantial finite-prime research theorem, but would still leave both a pointwise large-prime obstruction problem and an input-range gap.

This was a read-only audit. I changed no proof, ownership claim, blob, branch, or ref. I used the canonical sources preserved in `math-work` and small reads of its current branch; I did not repeat the rate-limited upstream audit.

## 1. Exact registered statement and path

The pinned root source is:

- Repository/pin: `google-deepmind/formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Path: `FormalConjectures/OEIS/308734.lean`
- Verified Git blob: `8666a70e9ae8be599eb97ccee4405b58f01e21f7`

Its actual definition and theorem are:

```lean
namespace OeisA308734

def A (n : ℕ) : Prop :=
  ∃ a b c d x y : ℕ,
    n = (2 ^ a * 3 ^ b) ^ 2 +
        (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + y ^ 2

theorem conjecture (n : ℕ) (hn : 1 < n) : A n := by
  sorry
```

[Exact pinned root source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/308734.lean)

The canonical reduction, authenticated against preserved Git blob **`0b99ea833b9c4cb90ea8ffb47877779cd1cab261`**, contains precisely:

```lean
namespace OMA.R_OeisA308734_conjecture_R1

def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ 4 ∣ n →
    (∀ a b c d : ℕ,
      (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 ≤ n →
      ∃ q ∈ (n - (2 ^ a * 3 ^ b) ^ 2 -
                   (2 ^ c * 5 ^ d) ^ 2).primeFactors,
        q % 4 = 3 ∧
        ¬ Even (padicValNat q
          (n - (2 ^ a * 3 ^ b) ^ 2 -
               (2 ^ c * 5 ^ d) ^ 2))) →
    OeisA308734.A n
```

The reduction proves:

```lean
theorem main : H1 → H2 → type_of% @OeisA308734.conjecture
```

It handles multiples of four by strong-induction descent and scaling. The remaining registered leaf is therefore **`OeisA308734.conjecture.R1.H2`**, with the expected proof path:

```text
proofs/OeisA308734.conjecture.R1.H2.lean
```

The W105 state identifies the full root submission path as:

```text
proofs/OeisA308734.conjecture.lean
```

[Preserved exact reduction blob](https://api.github.com/repos/tharunekam/math-work/git/blobs/0b99ea833b9c4cb90ea8ffb47877779cd1cab261) · [W105 state on the research branch](https://github.com/tharunekam/math-work/blob/swarm/problem-OeisA308734.conjecture/research/math-fleet/workers/w105/STATE.json)

### Why H2 is still the full primitive problem

Write `AllBad(n)` for H2’s universal antecedent: every size-feasible restricted pair has a residual with some prime congruent to three modulo four occurring to odd valuation.

The two-square criterion gives:

\[
\operatorname{AllBad}(n)\iff \neg A(n).
\]

Indeed, if one feasible pair has no such obstruction, H1 constructs the two free squares. Conversely, a representation supplies a feasible pair whose residual is a sum of two squares, so its inert-prime valuations are even.

Consequently, for each fixed \(n>1\) with \(4\nmid n\), H2 asks for

\[
\neg A(n)\Longrightarrow A(n),
\]

which is classically equivalent to \(A(n)\). Its conditional form does not provide a weaker finite-sieve target.

The canonical H1 source already performs the short adapter:

```lean
theorem OMA.solution :
    OMA.R_OeisA308734_conjecture_R1.H1 := by
  intro n a b c d hle hodd
  obtain ⟨x, y, hm⟩ := Nat.eq_sq_add_sq_iff.mpr hodd
  exact ⟨a, b, c, d, x, y, by omega⟩
```

Its authenticated blob is **`c5512833e6efa8d8a8cc8f24a398ced564cc24e2`**. Recreating this connection would duplicate the already merged H1 work. [Preserved H1 source](https://api.github.com/repos/tharunekam/math-work/git/blobs/c5512833e6efa8d8a8cc8f24a398ced564cc24e2)

## 2. What the current 9239 pipeline can establish

The original 91c7b2 application uses the 575 primes

\[
7\le p\le9239,\qquad p\equiv3\pmod4
\]

and the period

\[
M=\operatorname{lcm}_p\operatorname{ord}_p(9).
\]

I recomputed this lcm from the authenticated original 575-row source and checked equality with its literal `period`: **\(M\) has 643 decimal digits.**

The intended finite-sieve application assumes

\[
n>8\cdot 9^{M+1},\qquad 4\nmid n.
\]

It chooses the parity-compatible coefficients below:

| \(n\bmod4\) | \((\alpha,\beta)\) | Restricted dyadic exponents \((a,c)\) |
|---|---:|---:|
| 1 | \((4,4)\) | \((1,1)\) |
| 2 | \((4,1)\) | \((1,0)\) |
| 3 | \((1,1)\) | \((0,0)\) |

The residuals are

\[
r=n-\alpha9^b-\beta25^d,\qquad
2\le b\le M+1,\quad 0\le d\le8.
\]

The quoted bound ensures these are positive; the shape choice ensures \(r\equiv1\pmod4\). The complete finite-prime argument would produce many such residuals that have even 3-adic valuation and are not divisible by any listed prime.

Our prime/order modules supply the equation-to-residue-class semantics needed to apply the arbitrary-residue counting theorem. The new optional-to-total adapter is suitable: assigning zero to an empty bad class may discard an extra safe exponent, but it preserves the required implication that avoiding the chosen class prevents the bad congruence. It does not assert an equivalence for the empty case.

[Original application and its explicit limitations](https://github.com/tharunekam/math-work/blob/swarm/problem-OeisA308734.conjecture/research/pointwise-representability/prime-order-peeling/README.md)

## 3. Concrete gap map

| Obligation | What existing work supplies | What still has to be shown |
|---|---|---|
| **Correct root predicate** | The exact `OeisA308734.A` definition is known. Older finite-coverage `Represents` unfolds to the same existential expression. | Final imports and definitional adapters are routine, but do not remove mathematical hypotheses. |
| **Multiples of four** | Canonical R1 already proves the descent/scaling assembly. | No new mathematical work is needed here once primitive H2 is proved. |
| **Feasible restricted offsets** | Existing parity/window sources explicitly prove positivity from their size hypotheses. The 9239 application has the explicit full-period bound above. | Every natural-subtraction/divisibility adapter must retain the bound \(S\le n\). Without it, truncated subtraction invalidates the intended arithmetic interpretation. |
| **Residual modulo four** | The three coefficient shapes make \(r\equiv1\pmod4\); actual parity-sieve sources implement these shapes. | Connect the selected shape to the final residual. This is assembly work. |
| **Prime 3** | Existing sources use `¬3∣r ∨ (9∣r ∧ ¬27∣r)`, yielding valuation 0 or 2. The 27-residue column argument handles it separately. | Apply that argument to the chosen finite-sieve column and translate it into `Even (padicValNat 3 r)`. Prime 3 is absent from our unit/order table because \(9\) is not a unit modulo 3. |
| **Primes from 7 through 9239** | 062e supplies prime/order semantics; a639 supplies digit/core capacity and certificate work; a62e and 87e9 own the remaining coordinate/CRT/reverse-peeling assembly. | Complete their actual theorem composition, keeping table identity, repeated orders, bounds, and all exposed hypotheses. The current 18-name 062e gate remains a separate pending check. |
| **Larger inert primes** | Existing companion-prime theorems imply that a surviving \(r\equiv1\bmod4\) which fails to be a norm has at least two distinct odd-valuation inert prime divisors. | **No present finite sieve excludes those primes. A different large prime pair can obstruct each residual.** |
| **All primitive input sizes** | An existing finite theorem covers \(2\le n<4{,}194{,}304\), plus powers-of-four multiples. | The 9239 full-period theorem starts above \(8\cdot9^{M+1}\). There is no supplied theorem covering the intervening primitive range, and the large-input theorem itself still only gives finite-prime safety. |
| **Registered H2 / full root** | H1 and R1 supply the final logical assembly once an unobstructed feasible residual exists. | Prove at least one actual residual has even valuation at **every** inert prime for each primitive \(n\), or obtain a certified counterexample. |

The ownership boundaries remain unchanged: original mathematics belongs to **91c7b2**; the ongoing formalization scopes remain with **a639**, **a62e**, **87e9**, and **062e**; the root remains W105’s scope.

### Positivity is not itself the root requirement

A zero residual is also a sum of two squares. It has no prime factors, so it immediately defeats `AllBad(n)` when the restricted pair is feasible. The essential requirement in the root/H1 interface is \(S\le n\), not strict positivity. The sieve proves strict positivity for its particular family because that makes its number-theoretic argument convenient.

Primes 2 and 5 require no separate obstruction treatment in H1: their residues modulo four are not three.

## 4. The existing theorem that precisely exposes the remaining gap

The actual Mathlib-native source `lemmas/SunPrimitiveObstructions.lean`, blob **`bbef6f6f9396bf0daa1b6ef6e955a0c2b0590586`**, defines:

```lean
def Norm (r : ℕ) : Prop :=
  ∃ x y : ℕ, r = x^2 + y^2

def Obstructs (p r : ℕ) : Prop :=
  p ∈ r.primeFactors ∧ p % 4 = 3 ∧
    ¬ Even (padicValNat p r)
```

Its theorem is:

```lean
theorem norm_iff_small {r : ℕ} (hr : r % 4 = 1) :
    Norm r ↔
      ∀ p, p*p < r → ¬ Obstructs p r
```

This uses the exact `primeFactors` / `padicValNat` vocabulary of registered H1/H2. It therefore provides a direct, precise sufficient target:

> For one size-feasible residual \(r\equiv1\bmod4\), exclude every odd-valuation inert prime \(p\) with \(p^2<r\).

The finite sieve excludes only a fixed initial list. If it also supplied a residual satisfying

\[
r\le9239^2=85{,}359{,}121,
\]

then clearing 3 and the listed primes would suffice by this theorem. The current full-period construction does not give that small-residual bound; in its stated large-input regime its selected residuals are far larger.

[Actual source of the norm criterion](https://github.com/tharunekam/math-work/blob/swarm/problem-OeisA308734.conjecture/lemmas/SunPrimitiveObstructions.lean)

Counting many surviving residuals is therefore insufficient by itself. An obstruction-counting proof would need an **upper bound** showing that the available large-prime obstructions cannot cover all candidates. The existing lower bounds on how many obstructing primes a counterexample would need do not provide such a contradiction.

Likewise, choosing an arbitrarily large finite cutoff after seeing \(n\) is not justified by the current result: its input threshold depends on that cutoff through the exponent periods.

## 5. Finite-range evidence checked against actual source

I read the current `SunFiniteFourMillion.lean` and `SunFiniteCoverage.lean`, not just the ledger. The former states:

```lean
theorem initial_interval (n : Nat)
    (lo : 2 ≤ n) (hi : n < 4194304) :
    Represents n

theorem scaled_interval (k n : Nat)
    (lo : 2 ≤ n) (hi : n < 4194304) :
    Represents (4^k*n)
```

`Represents` is the same six-variable equation as canonical `A`.

Both current source SHA-256 values exactly match the archived source manifest. The archived receipt records strict compiler exit zero, kernel exit zero, and the standard three axioms for the two public interval theorems. I inspected that receipt; I did not claim a new execution.

- Entry-point blob: **`bd8d1541a6352ad31d0bb143b3da351561fb8b9e`**
- Predicate-definition blob: **`a5eca5f04e2ade1ca7c5f97e430c1d2d1c949ca5`**
- Manifest blob: **`f83012245429b25b0389aa3cfae7994422373cb3`**
- Receipt blob: **`a41d231c23c6f9cf1dac54a281c5a3dc58c54709`**

[Interval theorem](https://github.com/tharunekam/math-work/blob/swarm/problem-OeisA308734.conjecture/lemmas/SunFiniteFourMillion.lean) · [Exact predicate](https://github.com/tharunekam/math-work/blob/swarm/problem-OeisA308734.conjecture/lemmas/SunFiniteCoverage.lean) · [Archived receipt](https://github.com/tharunekam/math-work/blob/swarm/problem-OeisA308734.conjecture/verification/pointwise-representability/sun-four-million-receipt.json)

## 6. Direction toward completion

Within the inspected canonical R1 and current research references, **there is no unclaimed short adapter that closes a registered leaf**. The short two-square connection is H1 and is already merged. The bounded interval can be transferred to canonical `A` easily, but that still proves only a bounded theorem.

The substantive target remaining after the finite formalization is:

\[
\forall n>1,\;4\nmid n\Longrightarrow
\exists a,b,c,d,\quad
S\le n\ \land\
\forall q\in(n-S).\mathrm{primeFactors},\
q\equiv3\bmod4\Longrightarrow
\operatorname{Even}(v_q(n-S)),
\]

where \(S=(2^a3^b)^2+(2^c5^d)^2\).

A proof needs pointwise control at the fixed input—through an actual globally safe residual, a large-prime covering bound, or a sufficiently strong signed divisor-sum estimate—together with coverage of its excluded input range. Further finite-prime formalization can support that effort, but should continue to be reported as research infrastructure until that condition is proved.

## Evidence identity appendix

The 575-row source used for the exact lcm recomputation is preserved as Git blob [`3e67bacbc0da6ef5c2b9d0697bfe3b4f288696d0`](https://api.github.com/repos/tharunekam/math-work/git/blobs/3e67bacbc0da6ef5c2b9d0697bfe3b4f288696d0). The recomputation used exact integer arithmetic on the literal second coordinates and compared the resulting lcm with the source's literal `period`; it was not a Lean verification of that certificate.

The currently read finite sources matched these archived SHA-256 values exactly:

| Source | SHA-256 |
|---|---|
| `lemmas/SunFiniteFourMillion.lean` | `3c73d4a9d8c019a674bd675124624dc84f47c01415476c6bd137ce1e4cbd2ec4` |
| `lemmas/SunFiniteCoverage.lean` | `5747e0452d2ce65ba526fd108b54495fbe1c722079fc075ea601b26514d02f56` |

The finite-range receipt inspected in Section 5 dates to `2026-12-08T14:28:47.742988+00:00` and identifies Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Its kernel command is recorded as `leanchecker SunFiniteFourMillion`; this audit does not upgrade that archived command to a newly run `--fresh` check. Session 062e's separate source-bound hosted checks, including pending run `48452869057`, have their own execution records and are not evidence that the registered H2 or full root has been proved.
