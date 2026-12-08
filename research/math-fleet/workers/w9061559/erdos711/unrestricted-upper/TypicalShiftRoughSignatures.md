# Polylogarithmic typical-shift matching via rough quotient signatures

Written proof, 2026-12-08 UTC. This is a typical-shift (and average-width) result, **not** an unrestricted maximum bound, not a Lean verdict, and not a historical priority claim.

## 1. Statement

Put L=lcm(1,...,n), R=prod_{p<=n} p, and let W(n,a) be the least H for which (a,a+H] contains distinct multiples of every d<=n. For every fixed epsilon>0 and A>0, with k=ceil((log n)^(2+epsilon)), for sufficiently large n,

    #{a mod L : W(n,a)>nk}/L <= n^(-A).                         (1)

In fact, the stronger conclusion holds outside this exceptional set: each d has a representative x_d in the window with gcd(x_d,L)=d. These exact gcd signatures are pairwise disjoint. Consequently

    (1/L) sum_{a mod L} W(n,a) = O_epsilon(n (log n)^(2+epsilon)). (2)

Erdos--Pomerance (1980), Theorem 6, proved an upper bound n exp((1.6825...+o(1))log n/log log n) for the average. The present proof improves that displayed classical upper bound; no exhaustive literature-priority claim is made. The maximum remains open. For comparison, known maximum lower bounds are superpolylogarithmic (Chen--Korsky 2026, arXiv:2607.26450v2), so this method cannot show that every shift succeeds at (1).

The argument also works for independently placed **multiple** blocks d*(j_d+[0,k)), provided each marginal j_d is uniform modulo R (arbitrary dependence between rows). It does not assume independence of different rows.

## 2. Exact finite random-sieve inequality

Fix integers 2<=y<k<=n. Consider k consecutive integers q+1,...,q+k, with q uniform modulo R. Condition on every residue q mod p for p<=y. Let M0 be the number of indices i in [1,k] not eliminated by these small primes. It is deterministic under this conditioning. Define

    B = prod_{y<p<=k}(1-1/p),    C = prod_{k<p<=n}(1-1/p),
    mu = M0 B,                  V = sum_{y<p<=k} (2 ceil(k/p))^2.

Then, for mu>0, conditional on the fixed small-prime residues,

    Pr(no i with gcd(q+i,R)=1)
       <= exp(-mu^2/(2V)) + exp(-mu C/2),                       (3)

with the first term interpreted as zero if V=0 (no medium primes).

Proof: CRT makes the remaining prime residues independent. After revealing the medium primes (y,p<=k), let M be the surviving index count. Its mean is mu. Changing the residue choice for one prime p changes the survivor count by at most 2 ceil(k/p), because each excluded congruence class meets the index interval in at most ceil(k/p) positions. The bounded-differences inequality (McDiarmid) gives Pr(M<mu/2)<=exp(-mu^2/(2V)). This uses the actual finite coordinate differences; no assumption of independence of survival events at different indices.

Now fix the medium choices with M>=mu/2. Each large prime p>k can eliminate at most one index, and the choices for different large primes are independent. For each surviving index the probability of receiving no large-prime hit is exactly C. We show directly that the probability all M indices are hit is at most (1-C)^M.

More generally consider independent draws, each hitting at most one bin or none. For a bin i, conditioning on no draw hitting i preserves independence, replacing each individual distribution by its conditional distribution avoiding i. Couple by resampling precisely the draws that hit i; all draws that hit other bins stay fixed. Thus every event requiring a specified set of OTHER bins to be occupied is at least as probable conditional on i being empty as unconditionally. For E such an event, Pr(E and i occupied)<=Pr(E)Pr(i occupied), by subtracting the empty intersection. The zero-probability empty case is trivial. Induct over bins to bound the probability all are occupied by the product of their marginal occupied probabilities. Applying this to the large primes yields (1-C)^M<=exp(-CM). Combining the two bounds proves (3). This elementary coupling is a special case of standard occupancy negative dependence, but needs no general theorem.

## 3. Uniform small-prime sieve and the exponent 2+epsilon

Choose a fixed real alpha with 1/(2+epsilon)<alpha<1/2, put y=floor(k^alpha). The classical lower-bound linear sieve, applied to the interval of k consecutive integers, gives M0 >= c_alpha k/log y uniformly in the small-prime residues. Indeed CRT realizes the residues by a translate of the interval. For each squarefree divisor b of R_y=prod_{p<=y} p the number of excluded multiples is k/b+O(1), with absolute error <=1, uniformly in that translate. Use a sieve level D=k^theta for 2alpha<theta<1; the total remainder up to D is O(D), and the dimension-one local density is 1/p. The lower sieve function is positive at s=theta/alpha>2. The resulting remainder and asymptotic sieve error are o(k/log y). This standard form follows e.g. from Friedlander--Iwaniec, Opera de Cribro, linear sieve (12.12)--(12.13), or the stated Lemma 2.5 in Weighted sieves with switching (publisher URL below). Choose theta so that 2<s<4 if desired. Mertens' product estimate gives B asymp log y/log k and C asymp log k/log n (uniform for these parameters).

It follows that mu >>_alpha k/log k. Also

    V <= 16 k^2 sum_{j>y} j^(-2) <= 16 k^2/y.

Hence (3), uniformly in every small-prime phase assignment, implies

    Pr(no rough quotient) <= exp(-c_alpha y/(log k)^2)
                              + exp(-c_alpha k/log n).          (4)

Both exponents divided by log n tend to infinity: (2+epsilon)alpha>1 and k/log n grows as (log n)^(1+epsilon). This gives any fixed inverse-polynomial saving after a union bound over n rows.

## 4. From rough quotients to matching on the original period

Sample the offset a uniformly modulo L*R (not merely modulo L). For each d<=n, the integer floor(a/d) is uniform modulo R: d*R divides L*R, and each quotient residue occurs in exactly d residues modulo d*R. The k multiples

    d(floor(a/d)+i), 1<=i<=k,

are inside (a,a+nk], including signed offsets by periodicity. Apply (4) to each quotient marginal. No independence between rows is used. With probability at least 1 minus n times the right side of (4), every row has a quotient coprime to R and thus to L. If x=dq and gcd(q,L)=1, then gcd(x,L)=d because d divides L; this also holds for negative x. Distinct d imply distinct x. The event of failure of exact-gcd-signature matching itself is periodic modulo L (even though the sufficient rough-quotient event need not be). Its density on L*R is exactly its density on L, giving (1). The same argument with j_d-1 in place of floor(a/d) proves the independent-block marginal statement.

A deterministic fallback W(n,a)<=n^2 follows by greedily choosing distinct sites from n multiples in each row (each d<=n has at least n multiples in n^2 slots). Combining it with (1), say A=3, gives (2). This does not invoke the previous unformalized endpoint estimates.

## 5. Conditional density and deterministic necessary obstruction

The conclusion holds uniformly conditional on any fixed offset residue modulo the y-smooth part L_y=prod_{p<=y} p^{floor(log_p n)} of L. Indeed sample a modulo L*R conditional on that residue. For a given row, further condition on a mod d and on floor(a/d) mod p for p<=y. The large prime quotient residues remain independent and uniform: in the CRT decomposition of a modulo d*R, fixing a mod d fixes only the lower v_p(d) digits at each p, and fixing the small-prime conditions touches no large-prime coordinate. More formally write a=dq+r for fixed r and let a run over the compatible residue classes; at every p>y the coordinate q mod p remains free because conditioning on r fixes a mod p^{v_p(d)}, and a modulo p^{v_p(d)+1} still has p equiprobable lifts. Uniform modulo L*R supplies those lifts. This proves (4) conditional on all small-prime data, and the union bound is uniform on the specified offset class. Since the gcd signature event is periodic L, conditional failure density descends to the class modulo L.

There is a robust extension: one may additionally fix a residue of a modulo the full prime-power factors of L for any set T of primes p>y, as long as sum_{p in T} ceil(k/p) <= c_alpha k/(2 log y), where c_alpha is the small-sieve lower-bound constant. Condition also on q mod p for p in T for each row. Deleting these fixed congruences leaves at least half the small-sieved candidates. The remaining random primes are still independent; deleting primes only increases B and C and reduces V. Therefore (4) and the resulting conditional density bound hold with adjusted absolute factors in the exponent. This proves an exclusion of abundant bad shifts even inside every such prescribed phase cylinder, not exclusion of individual bad shifts.

Deterministically, failure of distinct representatives implies at least one row has no rough quotient among the specified k consecutive multipliers for EVERY lift of the offset modulo L; if any lift makes all rows rough, its signatures transfer back. For any single lift the covering of that row's initial small-sieved set by primes p>y is necessary. In particular its medium residue choices must either reduce the surviving candidate count below mu/2, or the large primes must hit every remaining candidate. The probability proof quantitatively constrains these two mechanisms but does not bound their worst-case realizability.

## 6. A quantitative restriction on the lcm of EVERY deficient family

The estimates (3)--(4) hold more generally whenever 2<=y=floor(k^alpha)<k<=n, with fixed 0<alpha<1/2 and k tending to infinity. Define E=c_alpha min(y/(log k)^2,k/log n), reducing c_alpha if necessary. The failure density is at most 2n exp(-E), uniformly conditional on any fixed class modulo L_y, or on that class plus the admissible fixed large-prime factors from section 5.

Suppose D is any Hall-deficient family in an nk-slot window at offset a, and put L_D=lcm(D). Its deficiency is periodic modulo L_D. Inside the offset class a mod L_y, the fraction also congruent to a mod L_D is exactly gcd(L_y,L_D)/L_D, since L_y,L_D divide L and the simultaneous residue system is consistent. Every such offset still fails matching for all periods. Therefore

    log(L_D/gcd(L_D,L_y)) >= E - log(2n).                     (5)

If we additionally fix the full prime powers for any admissible T in section 5, put Q=L_y prod_{p in T}p^{floor(log_p n)}. The same bound holds for log(L_D/gcd(L_D,Q)), with a possibly smaller constant c_alpha. In particular the witness must have many prime factors OUTSIDE the prescribed small-prime and fixed large-prime data. No assumption on the density or shape of D is used.

For k=ceil(n^delta), 0<delta<1, and every fixed 0<alpha<1/2, for sufficiently large n the right side of (5) is >> n^{delta alpha}/(log n)^2. Each distinct prime contributes at most log n to the left. Consequently every deficient family at that polynomial scale must contain >> n^{delta alpha}/(log n)^3 distinct prime factors larger than y in its combined lcm. In particular, for every fixed eta>0, such a witness has at least n^{delta/2-eta} distinct prime factors above a cutoff n^{delta/2-eta} (if eta>=delta/2 this assertion is trivial). This improves the earlier log-lcm witness restriction in period-mean.md at polynomial widths. The conclusion is a uniform deterministic restriction on exceptional families, although the probabilistic proof alone does not rule out a large collection of prime factors. For a prime-only family the earlier midpoint cardinality restriction is stronger; this result is targeted at composite families whose combined prime support is small.

## 7. Reproducibility and scope

Companion exact integer checker tests finite CRT uniformity, conditional means, coordinate-change bounds, and the all-bins-occupied inequality by exhaustive residue enumeration. It also checks the exact gcd-signature construction and descent on the period L. It is not a native Lean verification or a verification of the analytic linear sieve or concentration theorem.

References:
- P. Erdos and C. Pomerance, Matching the natural numbers up to n with distinct multiples in another interval (1980), Theorem 6: https://math.dartmouth.edu/~carlp/PDF/matching.pdf
- J. Friedlander and H. Iwaniec, Opera de Cribro (2010), linear sieve (12.12)--(12.13).
- Weighted sieves with switching, Lemma 2.5 (linear sieve): https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C
- C. McDiarmid, On the method of bounded differences (1989).
- D. Dubhashi and D. Ranjan, Balls and bins: a study in negative dependence (1998), https://doi.org/10.1002/(SICI)1098-2418(199809)13:2%3C99::AID-RSA1%3E3.0.CO;2-M.
