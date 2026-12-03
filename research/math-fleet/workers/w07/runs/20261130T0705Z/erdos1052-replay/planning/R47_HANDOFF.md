# Next exact w07 target: largest-prime replay for balanced products

## Recommendation and frozen source

Proceed with `Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1`
after the current mod3 target is finished and the coordinator has completed
fresh admission and taken a separate lease. No proof has been authored and no
lease or remote claim has been made for this target.

Source main: `56874291a02b0ae0984d9e390993087dd65f5ea4`.
Reduction path:
`reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.lean`.

- Git blob: `39c3b79102e2499a996e5e54c6b69e6782e95088`.
- SHA256: `33ce53c3de1c434b848edb8def0213e5f8ece9f97e6b0a810a2171c0adee0ceb`.
- Bytes: 3,189.
- Exact default shard: w07, computed by SHA256 of the UTF-8 target ID modulo ten plus one.
- Expected first import:
  `OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47`.
- Expected theorem type:
  `OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H1`.

The exact statement is:

```lean
let pivot (D x : ℕ) := (x.primeFactors.filter fun p => ¬ p ∣ D).sup id
  let advance (D : ℕ) (st : ℕ × ℕ) :=
    let p := pivot D st.1
    if 2 < p ∧ p < st.2 then (st.1 + st.1 / p, p) else st
  ∀ (D x L : ℕ) (S : Finset ℕ), 0 < x →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ D ∧ p < L) →
    x * (∏ p ∈ S, (p+1)) = D * ∏ p ∈ S, p →
    ((∀ k, S.card ≤ k → ((advance D)^[k] (x,L)).1 = D) ∧
      ∀ j < S.card, ((advance D)^[j] (x,L)).1 < D)
```

It is an elementary unbounded termination theorem for a precisely specified
arithmetic update. It does not assume the original unitary-perfect-number
conjecture, a prime-power bound, or squarefreeness of x.

## Ordinary proof plan

Write A(S) = product over p in S of p+1, and B(S) = product over p in S of p.
The balance is x A(S) = D B(S), with x positive and every p in S an odd
prime greater than two that does not divide D.

### 1. Positivity and the strict deficit

A(S) and B(S) are positive. The balance consequently forces D positive; the
D = 0 case is impossible, rather than requiring an extra hypothesis.

If S is nonempty, each factor p+1 strictly exceeds its positive counterpart p,
so A(S) > B(S). If D were at most x, then

```
D B(S) ≤ x B(S) < x A(S) = D B(S),
```

a contradiction. Thus x < D whenever the remaining support is nonempty.
Use ordinary finite-product inequalities and multiplication by the positive x;
there is no need to change the statement to rational products.

### 2. Identify the pivot with the maximum support prime

For nonempty S, let q = max(S). Show both of the following.

First, every prime r dividing x with r not dividing D belongs to S. Such an r
divides the left side of the balance, hence divides D B(S). Primality and
nondivisibility of D force r to divide B(S). A prime divisor of a finite product
of primes equals one of those primes, so r belongs to S.

Second, q itself divides x. It divides D B(S), so the balance makes it divide
x A(S). It cannot divide any p+1 for p in S. Indeed p ≤ q, p is odd, and
therefore 2 divides p+1. Since q is an odd prime, 2 and q are coprime. If q
also divided p+1, then 2q would divide p+1, giving

```
2q ≤ p+1 ≤ q+1,
```

contrary to q > 2. Thus q does not divide A(S), and primality forces q to
divide x.

The first result bounds every element of the filtered `x.primeFactors` by q;
the second places q in that filter. The two inequalities for `Finset.sup id`
give pivot(D,x) = q. The branch condition in advance is now true because
q > 2 and the original support condition gives q < L.

**Do not assert equality of the entire filtered prime-factor set with S.**
Only subset inclusion plus membership of the maximum is needed. For example,
D = 8, x = 5, S = {3,5}, L = 6 satisfies the balance, but initially only 5
divides x. The algorithm moves to 6, then uses the remaining prime 3.

Here the balance is 5*(4*6) = 8*(3*5) = 120. The full example is:

| Iterations | State | Pivot | Next state |
|---|---|---|---|
| 0 | (5,6) | 5 | (6,5) |
| 1 | (6,5) | 3 | (8,3) |
| 2 and later | (8,3) | 0 | (8,3) |

Both pre-completion numerators, 5 and 6, are strictly less than D = 8.
The condition that all support primes exceed two is used in the
nondivisibility argument; it avoids the adjacent-prime obstruction 3 dividing
2+1. Preserve this hypothesis exactly.

### 3. Preserve the exact balance after removing the maximum

Let T = S.erase q and y = x/q. Since q divides x, this is exact natural
division: q*y = x. The update is

```
x' = x + x/q = (q+1)*y.
```

Split both finite products at q. Substituting q*y for x in the balance and
cancelling the nonzero q gives

```
x' A(T) = D B(T).
```

This is an equality of natural numbers. No floor approximation, rational
rounding, or unproved divisibility assumption is introduced.

The new numerator is positive since x is positive. Every p in T is still
a prime greater than two, does not divide D, and is strictly smaller than q:
it was at most the maximum and differs from the erased q. Thus the induction
hypotheses hold for the new state (x',q) and support T.

No separate assertion that x is squarefree is required. The new balance
itself preserves all needed prime-divisibility information.

### 4. Empty support and arbitrary iteration counts

When S is empty, the balance reduces to x = D. Every prime divisor of D
divides D, so the filtered prime-factor set is empty and its supremum is
zero. Hence the advance branch condition is false and (D,L) is fixed, for
every L, including zero. Every iterate has first coordinate D; the strict
inequality clause has no indices j < 0.

For nonempty S, its cardinality is the cardinality of T plus one and one
advance gives exactly (x',q). Use induction on the support cardinality,
generalizing x and L:

- If k ≥ S.card, then k = i+1 for some i ≥ T.card. The induction hypothesis
  yields first coordinate D after the remaining i advances.
- For j < S.card, the j = 0 case is the strict deficit x < D from step 1.
  If j = i+1, then i < T.card and the induction hypothesis gives the strict
  deficit for the advanced state.

The relevant iterate identity moves one application to the input state;
check its exact Mathlib orientation when implementing. This proves both
conjuncts at once and handles every natural iteration index.

## Existing-source and dependency review

The reduction itself declares H1, H2 and H3 and combines them in main. It has
no replay helper theorem that can simply be invoked.

Its immediate imported ancestor,
`reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.lean`,
has Git blob `aa3d48f4fa31eb9c8a40334633bc331c4eeef900`. Its H1 is a
square-overlap divisibility assertion and H2 is the open one-large-seed-prime
bound. They are propositions, not assumptions available to this proof.
The replay argument needs neither, and must not invoke the imported original
conjecture or a placeholder declaration.

The existing sibling H2 proof is by @quenzburn, Git blob
`cd2a64bef0ab5b5e96c89b95a0ef4f3847aa2023`, SHA256
`20c584a40dd2604bc2684b31171139117c2253d61db64d6bf18570d3d974f647`.
It proves the valuation budget from the same balance, using ordinary
finite-product divisibility and coprimality. It is useful as a library/API
example, but the new proof need not import or depend on that sibling.

A related existing reduction,
`Erdos1052.erdos_1052.R5.H2.R2.H1.R1`, Git blob
`2ee35507a34033e6655db3d3290cac5e6b60120e`, contains the private
`odd_component_valuation` lemma. Its first arithmetic argument already
uses the same useful pattern: for odd primes p ≤ q, divisibility of p+1
by both 2 and q gives the impossible inequality 2q ≤ p+1. The source uses
`Nat.coprime_primes`, `Nat.Coprime.mul_dvd_of_dvd_of_dvd`,
`Nat.le_of_dvd`, and `omega`. That private declaration is not a callable
dependency from this target; its small argument can be reproduced with source
credit if helpful.

Expected implementation ingredients are standard prime-factor membership,
prime divisibility of a finite product, maximum/supremum inequalities,
product splitting at an erased element, exact `Nat.mul_div_cancel'`,
positive multiplication cancellation, finite-set cardinal induction, and
function iteration identities. No new computational oracle or bounded
enumeration is needed. The main formalization risk is routine bookkeeping
around the two local functions and iterate orientation. No Lean compilation
has been attempted for this target.

## Closure and admission handoff

The portable `closure_scout.py` reuses the prior independently inspected
family tree and 61 exact reduction sources, and adds 17 exact source files.
It computes a deliberately optimistic closure over 2,104 proof paths and
3,719 reduction paths using 78 exact arities; unfetched reductions use the
same conservative lower-bound rule as the prior audit.

All six ancestors of the recommended exact target are absent even from this
overapproximation. The exact target has no proof file and no descendant
reduction. The currently checked mod3 target was optimistically added as if
proved; this only enlarges the closure and avoids relying on its current
runtime status.

`CLOSURE.json` binds the input path-list hash and all exact source hashes.
Its SHA256 is
`ebaf3111b1592f580bac2932fc331942da5bf95d2c7472360db672ed7d084960`.
The rerun script requires an explicit `--prior` directory and reports
portable cache names and relative paths. The independent reviewer is handling
fresh main, open PR, and live CONTROL checks. These time-sensitive checks and
a new target lease remain required before authorship.

Actual arity is **three**. H2 has its own exact proof. H3 is the still-open
uniform bound on the number of large prime factors of the binary seed under
two algorithmic stopping conditions. Proving H1 would complete the replay
theorem; it would not close the parent or settle Erdős 1052.

## Bounded alternatives and exclusions

Two easy w07 backup leaves were also source-checked:

1. `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H1.R2.H2`:
   for prime p ≠ 2 with p mod 4 = 3 and odd e, show
   `2 ≤ (1+p^e).factorization 2`. Its reduction blob is
   `e4a1cad240c99b27dd40d9058731054879f07b90`.
   A direct mod-four power calculation gives 4 dividing the positive
   1+p^e, then the prime-power/factorization equivalence gives the bound.
   H1 and H3 have proof files; actual H4 is still open. Separate full
   ancestor admission remains unfinished for this backup.

2. `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H2.R2.H2`:
   the same mod-three parity statement as the currently checked proof.
   Reduction blob `7a3a8a204624939f031ea550b1cca572a2e9d6c8`.
   It is mechanically attainable but adds no different mathematical result;
   H1 and H4 also remain open. It is lower priority than the replay theorem,
   and separate full ancestor admission remains unfinished.

The root R12.H3 and R13.H2 targets are not simple missing helpers: they ask
for finiteness or uniform valuation bounds on residual unitary-perfect-number
families. The short R5 descendants likewise keep the difficult eventual
prime-factor bounds after proving their arithmetic invariants. They are not
recommended for immediate authorship.

## First implementation action after the lease

Create a local candidate package bound to the exact reduction bytes above.
Begin with the ordinary arithmetic lemma identifying the pivot from subset
inclusion plus membership of the maximum; then prove the exact erase/update
balance. Only after those facts are established, assemble the simultaneous
termination/strict-deficit induction. Keep the first compiler run small enough
to isolate iteration/API issues. All authored source must still pass the
unchanged linter, exact target guard, Lean kernel check, and allowed-axiom
audit.
