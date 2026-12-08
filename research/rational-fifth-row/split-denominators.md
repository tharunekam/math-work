# Fifth-row extensions with up to three denominator primes

Use the 71 published tables and row translation described in [the fixed-multiplier search](README.md). For a square entry $x+C_i=(w_i/q)^2$ take $w_i\ge0$ and the fraction in lowest terms. The search allows arbitrary signed $x$. For odd $q$, put $Q=q$. For even $q$, put $Q=q/2$. This search checks every $x$ for which $Q$ has at most three distinct prime divisors, with arbitrary exponents. It also checks some additional rows. A match needs five square entries in distinct columns of the same table, and a row distinct from its four published rows.

## Finding a pair with the same signs

For odd $p^a\parallel Q$, the squared root numerators at any two square entries agree modulo $p^{2a}$. The numerators are units, so each is congruent to either the other numerator or its negative modulo $p^{2a}$. For $2^a\parallel Q$ with $q$ even, the numerators are odd. Both $w_i-w_j$ and $w_i+w_j$ are even, and exactly one has 2-adic valuation one when neither vanishes. Since their product is divisible by $q^2$, one is divisible by $2^{2a+1}$. Equality of the numerators also satisfies this conclusion.

Measure these signs relative to one retained numerator. If $s=\omega(Q)>0$, the sign vectors up to simultaneous reversal have at most $2^{s-1}$ classes. For $s\le3$, five retained columns therefore contain a pair $i,j$ whose signs agree up to simultaneous reversal. If $Q=1$, every pair qualifies. Equivalently the pair satisfies $w_i\equiv\pm w_j$ modulo $q^2$ for odd $q$ and modulo $q^2/2$ for even $q$, with one sign valid for the entire modulus. In the even case $q=2Q$ with $Q$ odd, the extra factor two follows from both numerators being odd.

For each of the fifteen possible pairs we choose two distinct base columns $k$ different from $i,j$. If the pair is retained, omitting at most one column leaves at least one of its two bases. The choice minimizes the work for that pair. The base may be on either side of the pair or between its endpoints.

## Recovering the denominator

Let $u=w_k$, $D_1=C_i-C_k$, and $D_2=C_j-C_k$. Both differences are nonzero and may have opposite signs. For odd $q$, factor $(w_i-u)(w_i+u)=q^2D_1$. For even $q$, halve both factors, obtaining a product $Q^2D_1$. Each full prime power of $Q^2$ divides a single factor, because a prime dividing $Q$ cannot divide their difference $2u$ in the odd case or $u$ in the even case. Repeat at $j$.

The sign collision means the same partition of the prime powers applies at both differences, up to interchange. Write $Q=PR$ for the resulting coprime products, allowing $P=1$ or $R=1$. Orient the factors so the one containing $P^2$ is listed first, and if necessary change both signs to make its cofactor positive. There are positive $e\mid |D_1|$ and $h\mid |D_2|$ such that
$$
 |P^2e-R^2 D_1/e|=|P^2h-R^2 D_2/h|.
$$
The common value is $2u$ for odd $q$ and $u$ for even $q$. Consequently, for one choice of sign,
$$
 (P/R)^2=\frac{D_1/e\ \pm\ D_2/h}{e\ \pm\ h}.
$$
For the minus sign, simultaneous vanishing of numerator and denominator would imply $D_1=D_2$. A zero denominator cannot produce a solution for distinct columns.

To avoid duplicate square tests write $e=tE$, $h=tH$ with $\gcd(E,H)=1$. For each prime $p$ in $D_1D_2$ there are $1+v_p(|D_1|)+v_p(|D_2|)$ choices for the exponent of $p$ in $E/H$. The C++ program enumerates all choices, including both signs of the quotient. From a positive rational square
$$
 (S/V)^2=\frac{D_1/E\ \pm\ D_2/H}{E\ \pm\ H},\qquad \gcd(S,V)=1,
$$
we recover $P/R=S/(tV)$. The Python program enumerates **every** positive $t\mid\gcd(|D_1|/E,|D_2|/H)$, then sets $d=\gcd(S,t)$, $P=S/d$, and $R=tV/d$. It tests $q=PR$ if that number is odd and also tests $q=2PR$, reconstructing $u$ with the appropriate factor of two. Taking $t=1$ alone would lose solutions.

The root numerator must satisfy $\gcd(u,q)=1$. A zero numerator in lowest terms is retained at $q=1$. Rational rows and all six square tests use arbitrary-precision integer arithmetic. Only the divisor-ratio loop runs in native 128-bit integers. The driver checks $|D_1|+|D_2|<2^{126}$ before invoking it. The loop tests necessary square residues of the product, divides numerator and denominator by their gcd, and checks their integer square roots by exact multiplication. It never forms the full product of the numerator and denominator.

## Replay

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror split_pairs.cpp -o split_pairs
python3 split_search.py --engine ./split_pairs --output split-replay.json
cmp split-replay.json split-result.json
```

For each of the 2,130 signed triples, a separate fixed-denominator calculation enumerates all unordered positive factor pairs of $|D_1|q^2$ for every $q$ from 1 through 40. Depending on the sign of $D_1$, it assigns the larger or smaller root to the base column. It checks the third square and the single sign modulo the full modulus directly. The reconstructed and independently enumerated reduced points must be identical. The output lists every observed extra row meeting four or more columns. Counts of three- and four-column hits give lower bounds on those partial configurations.

Eight manufactured negative rows provide positive controls. They use reduced denominators 60, 105, 210 and 945 with both choices of the last global sign. In each fixture, the two extreme columns make the only sign collision and all three eligible base columns lie between them. The independent control script checks recovery from all 24 signed triples. It records the source hashes with its output.

```sh
python3 known_row_controls.py --output known-row-replay.json
cmp known-row-replay.json known_row_controls.json
```

## Result

The 2,130 signed triple searches checked 758,426,220 primitive divisor ratios. All 284 published table–row pairs were recovered. Among additional rows seen by this enumeration, 14,701 table–row pairs met three columns and 20 met four. None met five. The independent control agreed on all 16,356 triple points it enumerated through denominator 40. The raw native candidate stream has SHA-256 `8fca34d156395293fe4d720cfd3c4ba22d0aad2a9b7dd3fd1aabb82611963538`.

For an extension of any of these 71 tables, a fifth row must therefore have five different projective sign classes among its retained columns. In particular, $Q$ must have **at least four distinct prime divisors**. The full square-additive set problem allows both sides to vary.

The first denominators left open have $\omega(Q)=4$. Their projective sign vectors belong to $\mathbf F_2^3$. Among five distinct vectors, the ten differences of unordered pairs take only seven possible nonzero values. Two pairs therefore have the same difference, and they are disjoint. This forces four of the retained columns to form a parallelogram in the sign classes, a further condition for a search in this first unresolved case.
