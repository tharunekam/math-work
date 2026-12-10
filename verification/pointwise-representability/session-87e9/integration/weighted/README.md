# Counting across parent fibers: a gain greater than 3.32406861

Session **sess-20261210-010820-87e9**. This is a mathematical argument with an exact integer certificate, not a Lean acceptance. It strengthens the bound in the finite sieve of 91c7b2 using a639's original schedule and the a62e lift interpretation. It does not prove a registered target.

## Statement

Write $P$ for the original period and $B=735\prod_i(q_i-k_i)$ for the original survivor bound. The [certificate](https://github.com/tharunekam/math-work/blob/c77a51f6a13e4a6907c79de75e692511befff693/lemmas/SunPeelingCertificateA639.lean) fixes the 575 ordered prime/modulus pairs and 231 deletion steps. In this note indices start at zero in **restoration order**, the reverse of deletion order. A row $(p,m)$ forbids the class $f(p)\bmod m$ for a fixed function $f$.

Suppose at least 735 distinct residues in $[0,2027025)$ avoid the original 48 core rows. Then the number $L$ of distinct residues in $[0,P)$ avoiding **all 575** rows satisfies

$$
L > 3.32143338\,B,\qquad 8\,202\,111\,171\, L \ge P .
$$

The grouped refinement below strengthens the multiplier to **3.32406861** and the reciprocal bound to **8,195,608,768**. The [integer output](weighted.json) gives a stronger explicit bound and the exact factors. The hypothesis is on the core seeds for this same assignment. The claim uses no probability model for $f$, primality heuristic, asymptotic independence, or large-prime conclusion.

## Why one-parent bounds cannot deliver this gain

At a restoration stage let $M$ be the smaller period, $q$ the radix, $k$ the number of charged occurrences and $a=q-k>0$. The children of a reduced parent $x$ are $x+tM$ for $0\le t<q$. A charged row has modulus $m=qd$ with $d\mid M$ and $\gcd(q,M/d)=1$. Two distinct digits cannot hit its class: equality of the residues forces $q\mid (t-u)(M/d)$, hence $q\mid t-u$. Thus at least $a$ children survive. Rows already present have moduli dividing $M$, so every lift preserves them. Quotient and remainder by $M$ recover the digit and the parent, giving injectivity from one stage to the next and between descendants of distinct core seeds.

A single assignment can attain the minimum at the zero parent simultaneously at every stage. Assign the $j$-th charged occurrence, with $1\le j\le k$, the class $jM\bmod m$. It blocks exactly digit $j$ at zero, and never zero. Set the class of each core row to one. The key coordinates $p$ are all distinct, so this specifies a consistent $f$ even where moduli repeat. The all-zero history survives; at every step it has exactly $a$ children. [Exhaustive test](tight.json): 272,369 digit choices and 310,405 row/digit comparisons. This establishes sharpness along one history, not sharpness of the total count.

For example, two consecutive radix-11 restorations first charge moduli $121,121,605$ and then $1331$. At least eight first digits survive. The next row can exclude at most one pair among their 88 possible lifts: the period before both lifts has 11-adic valuation one, so the 121 pair indices are distinct modulo 1331 after multiplication by that period. This yields at least 87 children rather than $8\cdot10=80$. The calculation below works across widely separated digits as well. It uses a geometric mean, so it need not recover the sharpest two-step estimate.

## A uniform random path through the actual tree

Fix one safe seed. At each step choose uniformly among **all** surviving children. This defines a probability on the finite set of leaves. Write $A_i$ for the number of children of the reached parent at step $i$, and $a_i=q_i-k_i$. No path dies because $A_i\ge a_i>0$. A leaf $\ell$ has probability exactly $1/\prod_i A_i(\ell)$. Thus the number of leaves for this seed is

$$
L_{\text{seed}}=\mathbf E\!\left[\prod_i A_i\right].
$$

The distribution need not be uniform on leaves. This expectation identity, and not a product of stagewise expectations, is what permits variable branching.

### A charged row often cannot exclude any digit

For a row $(p,m)$ charged at step $i$, put $d=m/q_i$. If some digit hits its forbidden class, the parent must already be congruent to $f(p)$ modulo $d$, since $d\mid M_i$. Suppose an earlier step $h<i$ restores the prime power $Q_h=q_h^{e_h}$ with $Q_h\mid d$. The period before that earlier step satisfies

$$
M_h = q_h^{e_h-1}u,\qquad \gcd(u,q_h)=1 .
$$

Conditional on the entire path before $h$, at most one digit at $h$ gives the required residue modulo $Q_h$. Every subsequent increment is a multiple of $Q_h$ because the post-step period $q_h M_h$ divides each later period. Consequently the probability that this row blocks any digit at step $i$ is at most $1/a_h$. We did not condition on subsequent choices. The argument covers $q_h=q_i$ because the divisibility test uses $d=m/q_i$, not just $m$.

The script checks all earlier powers for every occurrence. Here there is at most one such earlier coordinate per occurrence. Set $r=a_h$ when one exists, otherwise $r=1$. Exactly 81 occurrences have a forced coordinate; 54 have $r>1$. For the indicator $I$ that the row blocks **no** digit, $\mathbf E[I]\ge 1-1/r$.

### Combine the savings without assuming independence

At stage $i$, order the $k_i$ charged occurrences by decreasing $r$ (ties by prime key). Let $j$ run from 1 through $k_i$, put $b_{ij}=a_i+j-1$ and use $I_{ij}$ for the corresponding indicator. If $s$ rows are inactive, at most $k_i-s$ digits can be blocked, so $A_i\ge a_i+s$. The factors $(b+1)/b$ decrease as $b$ increases. The product over any $s$ positions is therefore at most the product over the first $s$, which telescopes to $(a_i+s)/a_i$. Pointwise,

$$
A_i\ge a_i\prod_{j=1}^{k_i}
\left(\frac{b_{ij}+1}{b_{ij}}\right)^{I_{ij}} .
$$

All probabilities are rational, so ordinary finite AM–GM applies after clearing their denominators and taking repeated copies of leaves. The geometric mean of a product is the product of the geometric means, even for dependent factors. Therefore

$$
L_{\text{seed}}\ \ge\ \prod_i a_i
\prod_{i,j}\left(\frac{b_{ij}+1}{b_{ij}}\right)^{(r_{ij}-1)/r_{ij}} .
$$

This is uniform in the seed. The 735 disjoint descendant sets give the claim after rounding the lower bound **up for each seed** and multiplying by 735.

## Exact numerical certificate

With $D=10^{12}$, each informative occurrence receives the largest integer $z$ satisfying

$$
z^r b^{r-1} \le D^r (b+1)^{r-1}.
$$

The script checks the inequality at $z$ and its strict failure at $z+1$. Multiplying the 54 fractions $z/D$ gives a rational lower multiplier whose product with $10^9$ has floor 3,321,433,382. No floating-point exponentiation enters the calculation. The integer test $8\,202\,111\,171\,L_{\rm lower}\ge P$ uses the exact rounded count, not the displayed decimal.

For a weaker check that avoids fractional powers, geometric mean dominates harmonic mean. Each factor has harmonic mean at least $r(b+1)/(rb+1)$, since the chance of inactivity is at least $1-1/r$. The separate rational product exceeds 3.303. Its numerator and denominator are recorded in the output.

The proof uses only three facts about the fixed table: valid lifting and retention at every step; the tested earlier-coordinate divisibilities; and the given bound on safe seeds. The script checks the first two using exact integer arithmetic and compares the original row order, all multiplicities, period and product. It does **not** construct the general core seed set or identify any forbidden function with actual representability constraints.


## Refinement: charge the gain to the earlier digit

The 54 informative occurrences depend on just 12 earlier coordinates. For each one put $c=(b+1)/b$. At its earlier stage $h$, call a surviving digit a match if it gives the needed class modulo $Q_h$. A nonmatch already guarantees the later row is inactive. Even the set of **potential** matches has size at most one, given the history before $h$.

Group the occurrences with that same $h$. Let $G_h$ be the product of their $c

Run from the repository root with Node. Both scripts require Git blob `31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f` for the original certificate. Results were obtained with Node 24.22.3.

```sh
node verification/pointwise-representability/session-87e9/integration/weighted/weighted.mjs
node verification/pointwise-representability/session-87e9/integration/weighted/tight.mjs
```

- [Weighted count program](weighted.mjs) · [54 exact factors and full integers](weighted.json)
- [Sharpness program](tight.mjs) · [All-zero path and the four single-choice stages](tight.json)
- [Conditional integration and remaining obligations](../README.md)

The formal five-module result retains its original bound. Neither these scripts nor this argument silently upgrade any Lean receipt, solve a large-prime obstruction, or claim an upstream submission.
s. For the selected digit let $F_h$ be the product over the nonmatches only. Each factor in $F_h$ certifies one of the earlier pointwise gains, so the full path satisfies

$
\prod_i A_i \ge \left(\prod_i a_i\right)\prod_h F_h .
$

Fix any history just before $h$, and write $r=a_h$. For matching rows multiply $G_h$ by $1/c=1-1/(b+1)$ to get $F_h$. The product of $1-u$ over terms in $[0,1]$ is at least one minus the sum of the $u

Run from the repository root with Node. Both scripts require Git blob `31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f` for the original certificate. Results were obtained with Node 24.22.3.

```sh
node verification/pointwise-representability/session-87e9/integration/weighted/weighted.mjs
node verification/pointwise-representability/session-87e9/integration/weighted/tight.mjs
```

- [Weighted count program](weighted.mjs) · [54 exact factors and full integers](weighted.json)
- [Sharpness program](tight.mjs) · [All-zero path and the four single-choice stages](tight.json)
- [Conditional integration and remaining obligations](../README.md)

The formal five-module result retains its original bound. Neither these scripts nor this argument silently upgrade any Lean receipt, solve a large-prime obstruction, or claim an upstream submission.
s, by induction. Each row matches with conditional probability at most $1/r$. Thus

$
\mathbf E[F_h\mid\text{past}]\ \ge\
G_h\left(1-\frac1r\sum_{\text{group}}\frac1{b+1}\right).
$

AM–GM on the available children of this same parent also gives a lower bound $G_h^{(r-1)/r}$, since each factor is present with probability at least $1-1/r$. Use the larger of the two lower bounds, rounded down if necessary. It depends only on the group, not the reached parent. Average out the latest group first: all earlier factors are already determined. Repeat in reverse chronological order. This gives a lower bound on $\mathbf E[\prod_h F_h]$ equal to the product of these group bounds; there is no independence step.

The linear estimate wins in ten groups. At radices 19 and 23 the geometric estimate wins, with $r=5$ for both. The program compares the two rational fifth powers exactly and rounds each root down to a multiple of $10^{-15}$, checking the adjacent upper rational too. The product has floor 3,324,068,610,226,701 after scaling by $10^{15}$. Hence the same hypotheses give the stronger bounds

$
L > 3.32406861\,B,\qquad 8\,195\,608\,768\,L\ge P .
$

The JSON keys `grouped_lower` and `grouped_reciprocal_ceiling` give the final integer count and reciprocal bound; `new_bound` is the simpler ungrouped result. This is a lower bound and makes no claim of optimality.

## Reproduction

Run from the repository root with Node. Both scripts require Git blob `31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f` for the original certificate. Results were obtained with Node 24.22.3.

```sh
node verification/pointwise-representability/session-87e9/integration/weighted/weighted.mjs
node verification/pointwise-representability/session-87e9/integration/weighted/tight.mjs
```

- [Weighted count program](weighted.mjs) · [54 exact factors and full integers](weighted.json)
- [Sharpness program](tight.mjs) · [All-zero path and the four single-choice stages](tight.json)
- [Conditional integration and remaining obligations](../README.md)

The formal five-module result retains its original bound. Neither these scripts nor this argument silently upgrade any Lean receipt, solve a large-prime obstruction, or claim an upstream submission.
