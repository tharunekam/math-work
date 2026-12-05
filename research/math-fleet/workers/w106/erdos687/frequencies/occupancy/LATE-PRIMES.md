# How larger primes change empty-window comparisons

For a finite set of integer sites contained in an interval of length at most $h$, let $K$ count the sites coprime to an old modulus under a uniform shift. Add a prime $q>h$ that does not divide the modulus. The following comparison applies to two such experiments, including experiments with different old moduli and different sets of sites.

## The exact transition at every threshold

Given $K=k$ and the old surviving sites, those $k$ sites occupy distinct classes modulo $q$. The Chinese remainder theorem makes the newly chosen class independent of the old shift. The new count is $k-1$ with probability $k/q$ and is $k$ otherwise. In integer counts this sends a bin of $A_k$ old phases to $(q-k)A_k$ phases with $k$ units and $kA_k$ phases with $k-1$ units.

The [Lean proof for integer windows](LatePrimeCRT.lean) gives this transition for every function $f$ from natural counts to natural values. With old start $a$ and modulus $N$, it sums $f$ of the actual number of sites coprime to $Nq$ over the $q$ starts $a+rN$. If the old count is $k$, the sum is $(q-k)f(k)+kf(k-1)$. Its hypotheses allow any finite set of offsets between zero and $q-1$, any prime $q$, and any old modulus coprime to $q$. Taking an indicator for $f$ gives every bin of the new histogram. Taking $f(k)=(k-t)_+$ gives the [threshold identity for the lifted integer windows](LatePrimeWindow.lean) below. The proof targets Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [exhaustive small-modulus check](check_window_lifts.py) tests every subset of the $q$ offsets, every old start, and all old moduli from 1 through 18 coprime to $q$, for $q=2,3,5,7,11,13$. It verifies 1,646,916 complete histograms by direct gcd counts. Run `python3 -I check_window_lifts.py` from this directory.

For two experiments with equal mean define $D_t=\mathbb E (K_2-t)_+-\mathbb E (K_1-t)_+$ at nonnegative integer thresholds $t$. If the same prime $q$ is added to both moduli, then
$$
D'_t=\left(1-\frac{t+1}{q}\right)D_t+\frac{t}{q}D_{t+1}.
$$
Indeed, writing $f_t(k)=(k-t)_+$, the conditional expectation after adding the prime is $f_t(k)-(k/q)\mathbf1_{k>t}$. The identity $k\mathbf1_{k>t}=(t+1)f_t(k)-t f_{t+1}(k)$ gives the formula. The means are both multiplied by $1-1/q$. On the support of an interior threshold both coefficients are nonnegative, and the coefficient of $D_t$ is strictly positive.

Suppose $D_t\ge0$ at every threshold, equivalently the second count dominates the first in convex order. After adjoining **any finite set** $T$ of distinct primes greater than $h$ that divide neither old modulus to both moduli, convex order persists. Each strict interior inequality satisfies the quantitative bound
$$
D^{(T)}_t\ \ge\ D_t\prod_{q\in T}\left(1-\frac{t+1}{q}\right).
$$
This follows by iteration. Equal means give $D_1=\Pr(K_2=0)-\Pr(K_1=0)$, since $(k-1)_+=k-1+\mathbf1_{k=0}$. Thus an initial positive difference in empty probability has the lower bound $D_1\prod_{q\in T}(1-2/q)$.

In particular, take $p$ from $7,11,13,17,19,23,29,31,37,41,43,47,53,59,61$ and let $Q=\prod_{r<p}r$, where the product is over primes. Compare length $p-1$ modulo $Q$ with length $p$ modulo $pQ$. The [exact distributions](diagonal-occupancy.csv) give 124 strict interior comparisons in total. The theorem extends each of these finite checks to **infinitely many pairs of moduli**. For every positive integer $M$ supported on primes strictly above $p$, the length-$p$ experiment modulo $pQM$ has strictly greater empty probability than the length-$(p-1)$ experiment modulo $QM$. Prime powers in $M$ have the same unit indicator as their radical. This conclusion concerns the displayed values of $p$ and arbitrary finite extensions at each such $p$.

## A prime step that reduces empty probability

For any four distinct primes $q_1,\ldots,q_4>11$, let $R=q_1q_2q_3q_4$. The empty-window probability for length 11 modulo $231R$ is **strictly smaller** than for length 10 modulo $21R$. The variance still increases by the [general variance theorem](SHAPE-VARIANCE.md), since 3 and 7 already divide the old modulus.

Start with the full periods 21 and 231. Direct gcd enumeration gives the following counts.

| Units | 4 | 5 | 6 | 7 | 8 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| Length 10 modulo 21 | 1 | 6 | 12 | 2 | 0 |
| Length 11 modulo 231 | 10 | 84 | 102 | 32 | 3 |

Both means equal $40/7$. Multiplying the threshold differences by 231 gives zero at $t=1,2,3,4$, then $-1,16,3$ at $t=5,6,7$. In four applications of the transition, the only contribution from $D_5$ to $D^{(4)}_1$ takes the $D_{t+1}$ term every time. Higher thresholds cannot contribute in four steps. Hence
$$
\Pr_{231R}(\text{empty at }11)-\Pr_{21R}(\text{empty at }10)
=-\frac{4!}{231R}.
$$
Every old window has at least four units. Four new primes can therefore make a window empty exactly when it initially had four. Each bijection between these sites and the four labelled primes specifies one selection of residues, giving $4!$ completions per such window. The two periods therefore have exactly 24 and 240 empty starts, respectively.

For $T=\{13,17,19,23\}$, a second computation scans the complete periods by gcd. It finds **24 of 2,028,117** old starts and **240 of 22,309,287** new starts. Ten times as many empty starts occur in a period eleven times as large. These moduli omit both 2 and 5. The consecutive-primorial comparisons above retain all primes below the inserted prime.

The same reasoning isolates any first unequal threshold. If $D_1,\dots,D_{s-1}$ vanish, adjoining exactly $s-1$ distinct primes greater than the window lengths gives $D^{(s-1)}_1=(s-1)!\,D_s/\prod q$. It follows directly by taking the unique sequence of index increments that can reach $s$.

The [Lean arithmetic](LatePrime.lean) expresses the one-prime transition pointwise and sums it over a histogram of old phase counts. The [Python verification](check_late_primes.py) compares the resulting transitions with the original data and checks the explicit reverse example by direct gcd scans. Run `lean LatePrime.lean` with Lean 4.33.1 and `python3 -I check_late_primes.py` from this directory.

[Verifier for the threshold recurrence and full-period counterexample](check_late_primes.py) · [Initial convex-order checks](SHAPE-VARIANCE.md)

[Eventual signs, binomial moments, and the sharp six-prime reversal](EVENTUAL-EMPTY.md)
