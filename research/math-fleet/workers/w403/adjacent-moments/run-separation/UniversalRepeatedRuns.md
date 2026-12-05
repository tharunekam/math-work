# Arbitrary initial length, repeated length, number of runs, and absolute position

**Theorem.** Let $a,\ell\ge2$ and $q\ge1$. Let the exceptional support start with a consecutive run of length $a$ and contain $q$ further consecutive runs, each of length $\ell$, with exactly one missing index at each junction. Put $w=a+q(\ell+1)-1$. At every absolute minimum index $r\ge w$, its exceptional moment differs from the ordinary moment of **every finite ordinary support**. There is no restriction on either cardinality and no parity hypothesis. This covers arbitrary values of all four parameters simultaneously. The original W403 target allows additional support shapes and translations.

Write $k=\ell+1$, $B=2^k$, $T=B^2$, and let $C=K/D$ be the reduced limiting quadratic coefficient in PeriodicFamilies.md, $D>0$. Every one among its first $a+qk$ binary digits forces an extra ordinary weight. It suffices to prove that there are at least $q$ ones. We use the proved state-period result: after the recurrence enters $-D<v<0$, its successive base-$T$ digits have a period whose popcount exceeds two per digit, and whose digits are all distinct. In **any segment of length $h$** after entering that interval, the aggregate popcount is at least $2h-2k-2$. Remove the complete periods. In the remaining partial period there is at most one zero digit and at most $2k$ one-bit digits; every other digit has at least two bits.

A convenient stopping certificate is an aligned position $N$ (a multiple of $2k$) with the state in $(-D,0)$ and
$$
 \operatorname{pc}(C\bmod 2^N)\ \ge\ \left\lceil (N-a)/k\right\rceil+2k+4.
$$
For any later prefix of length $a+qk$, its part after $N$ contains $h$ complete $T$-digits, followed by fewer than $2k$ bits. Then $q<(N-a)/k+2h+2$, proving the claim from the partial-period bound. Prefixes before the stopping position must be checked separately.

## Long initial runs

For every $k\ge3$, all $a\ge12k+100$ pass at every $q$. The first $a$ bits of $C$ agree with $-16/3$, with a one at each even index from 4 onward. These contribute at least $a/2-3$ ones. The positive odd denominator satisfies $D<B^3$. Writing $z=2^a/(B-1)$ gives $C=-16/3+6z-(3+(B-1)/(B+1))z^2<0$, and $|C|<2^{2a+3}$. At an aligned position $N\ge2a+3k+5$, the signed state is $(K-Dd)/2^N$ for some $0\le d<2^N$. Since $|K|<2^{2a+3k+3}$, this state is greater than $-D-1$ and negative; it differs from $-D$ by coprimality. Choose the first such aligned position, so $N<2a+5k+5$. Now
$$
 \left\lceil(N-a)/k\right\rceil+2k+4
 \le a/k+2k+12 \le a/2-3.
$$
The last inequality follows from $a(1/2-1/k)\ge a/6$ and the assumed bound. The initial $a$ bits therefore cover the entire preperiod, the remaining short prefixes up through $N$, and the required stopping margin.

## Long repeated runs

Suppose $k\ge64$ and $2\le a<12k+100$. We prove that each of the first $J=4k+100$ base-$B$ digits of $C$ has at least two set bits. Expand its exact rational expression in powers of $B$:
$$
 C=-16/3-6\cdot2^a\sum_{j\ge0} B^j+
  2^{2a}\sum_{j\ge0}(\mathbf{1}_{2\mid j}-3(j+1))B^j .
$$
Let $A_i$ be the ordinary base-$B$ digits of $-16/3$. Every $A_i$ has at least $\lfloor(k-4)/2\rfloor$ ones. In a column $i<J$, the two subtracted terms have the form $c2^{a\bmod k}$ and $d2^{2a\bmod k}$, where $c$ is either 0 or 6, and $0\le d\le3J$. Let $t_i$ be the nonnegative incoming borrow, initially zero. The ordinary output digit is $H_i=(A_i-c2^{a\bmod k}-d2^{2a\bmod k}-t_i)\bmod B$. By induction $0\le t_i\le4J+20\le24k<B$: as both shifts are below $B$ and $t_i<B$, the next borrow is at most $6+3J+1$. Thus $t_i$ and $d$ each have at most $\lceil\log_2 k\rceil+6$ binary digits.

Modulo $2^k$, binary addition can only reduce total popcount relative to the sum of the summands' popcounts. Applying this to $A_i\equiv H_i+t_i+c2^{a\bmod k}+d2^{2a\bmod k}$ gives
$$
 \operatorname{pc}(H_i)\ge\lfloor(k-4)/2\rfloor-2\lceil\log_2k\rceil-14\ge2.
$$
For the final numerical inequality, on $2^j\le k<2^{j+1}$, $j\ge6$, the lower bound is at least $2^{j-1}-2-2(j+1)-14$, at least 2 starting at $j=6$ and increasing thereafter. Every prefix of length $a+qk\le Jk$ therefore contains at least $q$ ones. At the aligned position $N=Jk$ the count is at least $2J$, which exceeds the required stopping threshold since $J\ge2k+4$. Also $N\ge2a+3k+5$, so the state is stationary by the preceding size argument. This closes all larger $q$ as well.

## Finite completion

For $3\le k<64$ and $2\le a<12k+100$ we use integer arithmetic to inspect every prefix up to an aligned stopping certificate. universal-run-bank.js implements the signed state recurrence, checks each applicable $q$ before stopping, and verifies the strict stationary-state bounds. It actually checks the redundant larger rectangle $3\le k<128$: all 109,750 initial-length cases and 694,668 explicit prefixes pass. The latest stopping time is 45 base-$T$ digits. universal-run-bank.json records the aggregate for each $k$ and all failure lists, which are empty. The program and the analytic argument in PeriodicFamilies.md give a finite, reproducible proof for the remaining moderate sizes. Together the three ranges prove the theorem.
