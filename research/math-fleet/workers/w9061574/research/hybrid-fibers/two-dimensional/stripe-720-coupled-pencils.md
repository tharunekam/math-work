# Conditional exterior pencils on nine ordinary prime coordinates

The exact whole-plane lower bound is **6868028826857/7610145177600 = 90.24832860051902%** in the original progression and **8141945559479/9019431321600 = 90.27116310515530%** in the centered $E$-th-power progression. The finite period-2520 calculation uses 6,350,400 coarse exponent pairs and certifies proper compositeness on the stated share in every full period of the enlarged finite congruence system, as well as the corresponding natural density on expanding square boxes.

For the multiplier progression extending the full 12,575 ordinary prescriptions and 109,768 previous exterior divisors, we prescribe 38,825 further, distinct primes. The conjugate centered progression retains the 828-digit degree $E$ and the 290 perfect-power grids. Each of the two versions preserves its preceding congruences, moving-stripe guarantee and proper-divisor threshold, provided the multiplier is taken larger than the maximum divisor in the enlarged roster. The unrestricted quantifier over every exponent pair in Erdős 203 remains open.

## Construction

For each prime $p\le5{,}000{,}000$, compute the joint order $n$ of $2,3$ modulo $p$. We consider $n=qhr$ with $h=\gcd(n,2520)$ dividing 60, $r$ in $\{11,13,17,19,23,29,31,37,59\}$, and $q$ a prime outside all 13 ordinary coordinate primes. For the displayed orders, $q,r,h$ are pairwise coprime. The normalized direction $d$ at $q$ is the slope of the $2^{288hr},3^{720hr}$ character, including the vertical direction. Remove every $(q,d)$ species present anywhere in the preceding exterior roster. Retain each further species at most once. The resulting 38,825 primes come from different directions within each $q$ and are automatically disjoint from the entire ordinary roster because of their joint orders. The two-stage choice of each low phase controls both $h$ and $r$. The heuristic chooses explicit integers, and the constructor hashes the complete resulting table. Both progressions' actual factor phases are checked by modular exponentiation on all these primes.

For the centered variant the factor target has order dividing $hr$ and its prescribed negative inverse has order dividing $2hr$, a unit modulus for $E$. The checker directly replays the CRT root condition prime-by-prime for all 161,168 prescribed primes. On each selected perfect-power grid, the usual odd-power factorization applies. The five new positive exponent pairs with coprime coordinates in the JSON certificate are genuine rank-two congruence classes gained on the original progression. The checker tests every former ordinary and exterior condition, then verifies the exact factor at the new prime. Repetitions by a common period preserve membership and descent of the proper factor.

## Relative count at $q$

Fix a residue pair modulo the coarse period $T$ and all nine $r$-coordinate residue pairs $z_r$. Suppose $s$ previous distinct directions and $t$ fresh distinct directions are active at $q$. All are concurrent at the same center for the specified version. If an old line or the algebraic center was already active, let $R$ denote the old survivor count; then $R\le q^2-1$. The $t$ new lines remove $t(q-1)$ previously surviving points, so they leave at most $R(1-t/(q+1))$. If no old line or center was protected, $t>0$ new lines remove $1+t(q-1)$ points. Since $t\le q+1$, the same relative bound follows with $R=q^2$. When $t=0$ the relative factor is 1. This proves the conditional relative budget even when several different $r$ produce new directions at the same $q$.

After taking the product over independent exterior $q$ coordinates, the additional relative survival is at most the exponential of minus the sum of $1/(q+1)$ over active new directions. Split this sum by the nine $r$ coordinates. For a fixed coarse cell and $z_r\in\mathbf F_r^2$, let $W_r(z_r)$ be this partial sum with each summand rounded **down** to multiples of $2^{-32}$. Thus an upper bound for the $r$-part is
\[
 b_r(z_r)=2^{-20}\left\lceil\frac{2^{20}}{1+W_r(z_r)+W_r(z_r)^2/2}\right\rceil .
\]
The inequality uses $e^x\ge1+x+x^2/2$ for $x\ge0$. The weights depend only on the coarse pair modulo 60 and the absolute pair $z_r$. Raw modular reevaluation of 16 independent $(r,k,l)$ tests compares every descending prefix against the optimized accumulator.

## Combining the ordinary survivor bound and the weights

The ordinary $r$ and $r^2$ rows can leave different survivor sets at each coarse tile. Write $A$ for the cardinality of the union of their exact $r$-lines, and $B$ for the union after adding the $r$-projections of the lifted $r^2$-lines. Each new point of the projection removes at least a $1/r$ conditional share. Hence the old ordinary survivor share is at most $M/r^3$, where $M=r^3-rA-(B-A)$. Equivalently, with conditional availabilities $0\le\alpha_z\le1$ on the $r^2$ field points, $\sum_z\alpha_z\le M/r$.

For any threshold $b\ge0$ one has $\sum_z\alpha_z b_z\le b M/r + \sum_z\max(b_z-b,0)$. To maximize the fractional budget, allocate it to descending weights. If $k=\lfloor M/r\rfloor$ and $j=M\bmod r$, the resulting surviving share is at most the sum of the first $k$ weights plus $(j/r)$ times the next, all divided by $r^2$. The coarse-to-absolute field coordinate change is a permutation since $r$ is coprime to $T$, so the bound only requires the sorted weights. Distinct ordinary prime coordinates are independent after the coarse pair is fixed. The earlier exterior lines involve only the coarse pair and their own exterior coordinates. This justifies multiplication across the nine ordinary prime factors and the old exterior factors, with upwards rounding at every survivor bound.

## Reproduction

Run the following commands in this directory. The first two regenerate all phase choices and evaluate every coarse residue. The independent root path verifies the progressions' modular semantics and the newly covered positive pairs.

```sh
node stripe_720_coupled_pencils.mjs
node stripe_720_coupled_pencils.mjs --powers
python stripe_720_power_centers_export.py /tmp/w74-7735.json
node stripe_720_coupled_pencils.mjs --roots /tmp/w74-7735.json
```

The Lean companion proves the relative-loss inequalities and weighted-threshold inequality over rationals. The large finite enumerations, integer rounding, and the resulting full-plane rational bound are executable certificates.

## Counting the actual field-point weights

The same two multipliers admit stronger full-plane lower bounds of **20538637107115/22728966930432 = 90.36326714706796%** and **1540782707624929/1704672519782400 = 90.38584770649136%**, respectively. No extra primes or phases are needed for this improvement.

For an ordinary coordinate of prime order $r$, let $A$ be the set of field points on an exact old line and $B$ the union of $A$ and all old prime-square projections. At the point $z$, write $b(z)$ for the dyadic upper bound on additional survival, after the 38,825 new prescriptions. The weighted field contribution is at most
\[
\frac{r\sum_z b(z) - r\sum_{z\in A} b(z) -
       \sum_{z\in B\setminus A}b(z)}{r^3}.
\]
Points in $A$ have no survivors. A point in $B\setminus A$ loses at least one of the $r$ equally weighted lifts. The previous rearrangement bound applies to these same quantities after discarding the point labels. The weighted replay retains the actual labels and absolute positions.

To evaluate a union of lines, the verifier precomputes every used directional line sum on each of the 3,600 low tiles. At a point on $d$ selected lines, it subtracts $(d-1)b(z)$ from the sum of the individual lines. Distinct lines of equal slope are disjoint. Across the other pairs, the intersection count at a shared point is $d(d-1)/2$, which recovers $d$. The local-to-absolute coordinate map $z=(k+Tu,\ell+Tv)\bmod r$ supplies the weight at each intersection. Both field totals are stored as exact integers in units of $2^{-20}$, and every later rational upper bound is rounded upward.

```sh
node stripe_720_coupled_pencils.mjs --weighted
node stripe_720_coupled_pencils.mjs --weighted --powers
```

These commands also rebuild all 19,696 raw per-point weights in the 16 independent test slices and compare their directional sums. `Stripe720WeightedLines.lean` states the weighted pointwise survivor budget and its finite summation over the whole field.
