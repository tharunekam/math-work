# Independent review: finite-field product-distance palettes

## Verdict and scope

The proposed finite-field lemma is correct. The condition that both sets have
more than \(p\) points can be removed: nonemptiness of both sets suffices.
The proof below is an ordinary mathematical argument using Cauchy–Davenport.
It is not a Lean compiler receipt, an official checker verdict, or a solution
of Erdős problem 661. No novelty claim is made.

Reviewed for the w32 problem owner on 2026-12-04 18:55:39 UTC.
The corresponding diagnostic program is `audit/check_palette.js`,
Git blob `d40195862bef31194e7f669757e916317c347d8d` in `tharunekam/math-work`.
This review and the diagnostic were prepared as Git blob objects only; the
parent worker controls integration and publication.

## Exact strengthened statement

Let \(p\) be prime, and let \(A,B\) be nonempty subsets of
\(\mathbb F_p^2\). Define
\[
 D(A,B)=\{(x-u)(y-v):(x,y)\in A,\ (u,v)\in B\},\qquad k=|D(A,B)|.
\]
If \(k<p\), then
\[
                         |A|+|B|\le p(k+1).
\]

The sets are genuine sets, so points within each set are distinct. They need
not be disjoint from one another. The statement is specifically about the
prime field; the proof does not assert an extension-field analogue.

## Proof

For \(x,u\in\mathbb F_p\), put
\[
 A_x=\{y:(x,y)\in A\},\quad B_u=\{v:(u,v)\in B\},\quad
 a_x=|A_x|,\quad b_u=|B_u|.
\]
The fibers partition each set, so
\[
 |A|=\sum_x a_x,\qquad |B|=\sum_u b_u.
\]

### 1. Inequality for two nonempty off-diagonal fibers

Suppose \(x\ne u\) and both fibers are nonempty. Multiplication by \(x-u\)
is injective, and
\[
       (x-u)(A_x-B_u)\subseteq D(A,B).
\]
Consequently \(|A_x-B_u|\le k\). Cauchy–Davenport gives
\[
       \min(p,a_x+b_u-1)\le |A_x-B_u|\le k<p.
\]
The minimum therefore cannot equal \(p\); it follows that
\[
                         a_x+b_u\le k+1.                 \tag{1}
\]

This use of Cauchy–Davenport requires both fibers to be nonempty. Empty
fibers are handled separately below.

### 2. Case in which all vertical fibers have size at most \(k\)

Assume \(a_x\le k\) and \(b_u\le k\) for every \(x,u\). Then (1) also holds
if one fiber is empty: its left side is at most \(k\). Thus
\(a_x+b_u\le k+1\) for every \(x\ne u\).

Choose the nonzero field element \(1\). For every \(x\), \(x\ne x+1\), so
\[
                         a_x+b_{x+1}\le k+1.
\]
Summing over \(x\in\mathbb F_p\) and using the bijection \(x\mapsto x+1\)
proves
\[
                         |A|+|B|\le p(k+1).
\]
This avoids the original double sum and cancellation of \(p-1\).

### 3. Case in which an oversized vertical fiber exists

The distance set is unchanged by interchanging \(A\) and \(B\), since
\((u-x)(v-y)=(x-u)(y-v)\). We may therefore suppose \(a_c>k\) for some \(c\).

If \(B\) contained a point \((u,v)\) with \(u\ne c\), the injective map
\[
                         y\longmapsto(c-u)(y-v)
\]
would embed \(A_c\) into \(D(A,B)\), contradicting \(a_c>k\). Hence all of
\(B\) lies on the vertical line with first coordinate \(c\). Write
\(b=|B|=b_c\).

If all of \(A\) also lies on that line, then \(D(A,B)=\{0\}\), because the
sets are nonempty. Thus \(k=1\), and \(|A|+|B|\le2p=p(k+1)\).

Otherwise there is a point of \(A\) off the line. Holding that point fixed
gives an injective map from \(B\) into \(D(A,B)\). Therefore
\(1\le b\le k\).

For every \(x\ne c\), (1) gives \(a_x+b\le k+1\) when \(A_x\) is nonempty.
The same inequality holds when \(A_x\) is empty, because \(b\le k\).
Also \(a_c\le p\). Consequently
\[
\begin{aligned}
 |A|+|B|
 &\le p+(p-1)(k+1-b)+b\\
 &\le p(k+1).
\end{aligned}
\]
The second inequality is exact: subtracting its first right-hand side
from \(p(k+1)\) gives
\[
                         (k-1)+(p-2)(b-1)\ge0,
\]
using \(k\ge1\), \(p\ge2\), and \(b\ge1\). This finishes the proof.

## The original greater-than-\(p\) statement

Under the originally proposed hypotheses \(|A|>p\) and \(|B|>p\), case 3
is impossible. For each \(x\), some point of \(B\) has first coordinate
different from \(x\), because a vertical line has only \(p\) points.
The injection above gives \(a_x\le k\). Interchanging the sets gives
\(b_u\le k\). Case 2 alone then proves the proposed statement.

Thus the original sketch is sound, including its empty-fiber handling.
Its double-sum version is also valid: every fiber is counted \(p-1\)
times, and \(p-1>0\). The single-translation version is shorter and
avoids an unnecessary natural-number cancellation step.

## Consequences and edge cases

For balanced sets of cardinality \(n\) with \(k<p\),
\[
       2n\le p(k+1),\qquad
       n\le\left\lfloor\frac{p(k+1)}2\right\rfloor,\qquad
       k\ge\left\lceil\frac{2n}{p}\right\rceil-1.
\]
When \(n>p\), the fiber argument forces \(k\ge2\), so the upper bound on
\(n\) is strictly stronger than \(n\le pk\).

For arbitrary nonempty sets one may state an unconditional version:
\[
 |D(A,B)|\ge
 \min\!\left(p,\left\lceil\frac{|A|+|B|}{p}\right\rceil-1\right).
\]
If the palette is the full field, this follows from \(|D|=p\); otherwise
it follows from the proved inequality. Independently, \(|D|\ge1\).

Nonemptiness matters for the strengthened statement. If
\(A=\mathbb F_p^2\) and \(B=\varnothing\), then \(k=0\), and the proposed
bound would incorrectly say \(p^2\le p\).

The prime \(p=2\) is covered without modification. Under the original
strict cardinality hypotheses no proper palette occurs over \(\mathbb F_2\).

There is an equality example for the strengthened theorem at \(p=3\):
let \(A=\{(x,x):x\in\mathbb F_3\}\), and let \(B\) be its complement.
Then \(|A|=3\), \(|B|=6\), \(D(A,B)=\{0,2\}\), and
\(|A|+|B|=9=3(2+1)\).

The balanced finite-field example in the test result has \(n=4\), \(p=3\),
and \(k=2\), attaining the integer bound \(n\le4\). Its two sets overlap
at \((0,0)\); it is not a disjoint real-plane construction.

## Why this does not prove or refute the planar root

The problem owner supplied the exact pinned target from
`FormalConjectures/ErdosProblems/661.lean` at Formal Conjectures
commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
There \(F(n)\) is the minimum number of Euclidean cross distances between
two disjoint \(n\)-point subsets of \(\mathbb R^2\), and the target is
\[
                  F(n)=o\!\left(\frac{n}{\sqrt{\log n}}\right).
\]

The reviewed lemma is a lower bound for a different distance form over a
finite field. It supplies no construction of real planar point sets.

A precise limited connection exists for an odd prime \(p\equiv1\pmod4\).
Choose \(i\in\mathbb F_p\) with \(i^2=-1\). The invertible linear change
\[
                 (r,s)\longmapsto(r+is,r-is)
\]
transforms a squared Euclidean difference into a product difference:
\[
 ((r-r')+i(s-s'))((r-r')-i(s-s'))
                      =(r-r')^2+(s-s')^2.
\]
Over \(\mathbb R\), there is no analogous real linear identification of
the positive-definite Euclidean form with the indefinite product form.

For integer or appropriately denominator-cleared rational configurations,
a reduction modulo \(p\) that is injective on each point set allows the
finite-field palette to bound the real squared-distance count from below.
Such a transfer requires its own proof and hypotheses; it does not apply
automatically to arbitrary real coordinates.

Even granting that transfer, injectivity of an \(n\)-point set into
\(\mathbb F_p^2\) requires \(n\le p^2\). In the proper-palette case this
lemma gives only \(k\ge2n/p-1\), which is at most \(2\sqrt n-1\).
Including the full-palette alternative gives the generic guarantee
\(\min(p,\lceil2n/p\rceil-1)\), of order at most \(\sqrt n\) after optimizing
over \(p\). That scale is much smaller than \(n/\sqrt{\log n}\).

Thus the lemma can constrain a specified modular palette construction.
It neither supplies the required little-o upper bound nor supplies a
lower bound strong enough to refute it. Any CRT, lifting, or multi-prime
argument needs additional independently proved steps. No implication from
this helper to the exact upstream theorem is asserted.

## Exhaustive diagnostic and provenance

The exact retained JavaScript source was executed in the available V8
runtime on 2026-12-04 18:55:39 UTC, using an output adapter for
`console.log`. It enumerates every ordered pair of nonempty
subsets of \(\mathbb F_2^2\) and \(\mathbb F_3^2\), constructs the palette
directly from all point pairs, and tests the strengthened inequality.
It uses no random sampling or external dependencies.

| Prime | Ordered nonempty pairs | Proper palettes | Proper palettes with both sizes greater than \(p\) | Violations |
|---|---:|---:|---:|---:|
| 2 | 225 | 54 | 0 | 0 |
| 3 | 261121 | 9171 | 36 | 0 |

These finite checks corroborate the proof and the edge cases. They do not
establish the all-primes theorem and are not a substitute for Lean checking.
The full exact output is:

```json
{
  "statement": "For nonempty A,B subset F_p^2, k=|{(x-u)(y-v)}|<p implies |A|+|B|<=p(k+1).",
  "scope": "Exhaustive finite diagnostic for p=2 and p=3; no general theorem or Lean compilation is inferred from these tests.",
  "exhaustive": [
    {
      "p": 2,
      "orderedNonemptyPairs": 225,
      "pairsWithProperPalette": 54,
      "properPalettePairsWithBothSizesGreaterThanP": 0,
      "properPalettePairsWithBothSizesGreaterThanPAndDisjoint": 0,
      "violations": 0,
      "firstViolation": null
    },
    {
      "p": 3,
      "orderedNonemptyPairs": 261121,
      "pairsWithProperPalette": 9171,
      "properPalettePairsWithBothSizesGreaterThanP": 36,
      "properPalettePairsWithBothSizesGreaterThanPAndDisjoint": 0,
      "violations": 0,
      "firstViolation": null
    }
  ],
  "examples": {
    "balancedP3": {
      "p": 3,
      "A": [
        [
          0,
          0
        ],
        [
          2,
          0
        ],
        [
          1,
          1
        ],
        [
          0,
          2
        ]
      ],
      "B": [
        [
          0,
          0
        ],
        [
          1,
          0
        ],
        [
          0,
          1
        ],
        [
          2,
          2
        ]
      ],
      "D": [
        0,
        1
      ],
      "k": 2,
      "cardinalitySum": 8,
      "upperBound": 9
    },
    "equalityP3UnequalSizes": {
      "p": 3,
      "A": [
        [
          0,
          0
        ],
        [
          1,
          1
        ],
        [
          2,
          2
        ]
      ],
      "B": [
        [
          0,
          1
        ],
        [
          0,
          2
        ],
        [
          1,
          0
        ],
        [
          1,
          2
        ],
        [
          2,
          0
        ],
        [
          2,
          1
        ]
      ],
      "D": [
        0,
        2
      ],
      "k": 2,
      "cardinalitySum": 9,
      "upperBound": 9
    }
  }
}
```

## References and formalization boundary

- [Exact Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/661.lean).
- [Primary problem page](https://www.erdosproblems.com/661).
- [Pinned Mathlib Cauchy–Davenport module](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Additive/CauchyDavenport.lean).
  The independently inspected API is
  `ZMod.cauchy_davenport`: for nonempty finite subsets \(s,t\)
  of `ZMod p`, it proves
  `min p (s.card + t.card - 1) ≤ (s + t).card`.
  Apply it to \(s\) and \(-t\) for a difference set.

The all-primes argument has been independently reviewed as ordinary
mathematics. This reviewer did not compile a Lean implementation or run
the official OMA checker. All such statuses remain pending.
