# A bounded witness for 36 distinct least prime factors

Let $H=9\cdot10^{18}$. Fix one parity of the input integer $n$. Let $S$ be the set of distinct admissible shifts $F_s+F_t^2\le H$ of the opposite parity, requiring at least one of $F_s,F_t$ to be odd, exactly as in the finite certificate. The two sets contain 1,813 and 1,853 shifts. The sets concern integer values, so two coordinates yielding the same shift contribute only once.

The original unrestricted 34-slot search permits any odd prime and one residue class for each explicitly used prime. It also permits each unnamed slot to cover four completely arbitrary points. It still fails to cover $S$ in each parity. This stronger relaxed assertion, including the arbitrary fallback capacity four, is needed below. The separate completed 384-case structural search rules out every full 35-prime cover of the admissible Fibonacci grid. It does use necessary arithmetic-progression and period conditions.

## At least 34 primes come from a fixed finite pool

Suppose a set of at most 35 odd primes covers all admissible shifts considered below, where covering means dividing $n-F_s-F_t^2$. The initial sample forces exactly 35 such primes. Write $r_p$ for the number of points of $S$ in the residue $n\bmod p$. If two primes each hit at most two points, their union has size at most four. Keep the other 33 primes and replace this pair by one arbitrary fallback slot. This contradicts the unrestricted relaxed 34-slot search. Hence at least 34 distinct primes each hit three distinct sample shifts. Each belongs to the fixed finite pool $\mathcal P_3(S)$ consisting of the odd primes for which some residue occurs at least three times on $S$. In particular each is at most $H$, since it divides a nonzero difference of two sample values. Select 34 of these bounded primes and denote the remaining prime by $p_*$. Its size is unrestricted.

There is also a sharper count. For all primes whose actual hit count is at most four,
\[
\sum_{p:r_p\le4}(4-r_p)\le3.
\]
Otherwise their union fits into one fewer group of four arbitrary points and again gives a relaxed 34-cover. Consequently, among the selected 34 primes one can arrange that all have hit count at least three and that at most two have hit count exactly three. If a prime hits at most two points, discard it; at most one remaining prime has three hits. Otherwise discard a three-hit prime if there is one. There were at most three.

## Five shifts test a whole residue pair against the remaining prime

Let $T$ be the least common multiple of 3 and the full Fibonacci state periods of the 34 bounded primes. The parity period 3 preserves admissibility, and each chosen prime sees constant residues in any index pair modulo $T$. Their periods are even: the Fibonacci transfer matrix $A=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$ has determinant $-1$ and $A^{T_p}=1$ over the odd field $\mathbf F_p$. Hence $T$ is even.

Fix an admissible pair of index residue classes missed by all 34 primes; take representatives $2\le s,t\le T+1$. If the whole initial range were covered by the 35 primes, $p_*$ would cover the following five cross-arm shifts:
\[
 F_s+F_t^2,\quad F_{s+T}+F_t^2,\quad F_{s+2T}+F_t^2,\quad
 F_s+F_{t+T}^2,\quad F_s+F_{t+2T}^2.
\]
It would then cover the entire residue pair. To see this, work over $\mathbf F_{p_*}$ and put $M=A^T$. Write $L=\operatorname{tr}(M)$. Since $\det M=1$, each Fibonacci coordinate subsequence sampled with step $T$ satisfies the recurrence with characteristic polynomial $X^2-LX+1$. Its difference from a fixed constant is killed by the monic cubic $(X-1)(X^2-LX+1)$. The first three cross-arm congruences imply that $F_{s+iT}$ stays constant for all $i$.

The symmetric square of $M$ has characteristic polynomial $(X-1)(X^2-(L^2-2)X+1)$. One may triangularize over an algebraic closure, where the eigenvalues are $\lambda^2,1,\lambda^{-2}$ including multiplicity; Cayley–Hamilton also covers repeated eigenvalues. Thus $F_{t+jT}^2$ and its difference from a fixed constant obey this same monic cubic. The three vertical congruences show that $F_{t+jT}^2$ stays constant. Both cubics have unit constant, so forward and backward propagation hold on all integer indices where needed. The initial congruence proves the claim for every $(s+iT,t+jT)$.

Every admissible index pair either belongs to a residue pair hit by the bounded primes or belongs to a cross-arm test of this kind. Therefore, if every admissible shift through
\[
 B(T)=F_{3T+1}^2+F_{3T+1}
\]
were covered, the entire admissible Fibonacci grid would have a 35-prime cover. This contradicts the separate full-cover theorem.

For every $n>\max\{H,B(T)\}+1$, all these selected residuals are positive odd integers greater than one. If they had at most 35 distinct least prime factors, those primes would give the impossible finite cover. This proves the pointwise lower bound of 36 distinct least prime factors for all $n$ beyond the uniform threshold obtained by bounding $T$.

## An explicit numerical bound independent of a new search

For an odd prime $p\ne5$ the full state period divides $p-1$ or $2(p+1)$ according to the splitting of $X^2-X-1$ modulo $p$. The period for 5 is 20. As $H\ge10$, every one of the 34 selected periods is at most $2(H+1)$. Thus choose
\[
 T_{\max}=3[2(H+1)]^{34}.
\]
The preceding bound works for every $n>F_{3T_{\max}+1}^2+F_{3T_{\max}+1}+1$, and in particular for every $n>2^{6T_{\max}+3}+1$. An independent finite-pool census can replace $T_{\max}$ with a smaller bound. The previous unconditional 35-least-factor bound already holds from the much smaller parity-specific thresholds in the original height-$H$ certificate.

The proof uses the original unrestricted 34-slot certificate, whose worker packet identifies solver bfc6745ba89a66c9ed7807dd02a4d63642a880ba, validator f89fb1c2dd73f41f8c15cb29c7c44335695a1740, and the two initial matrices by SHA-256 20356e435cc45b5d7bf3a267038f79da0f9b69bb694b2f6d87387d02a2f59c3c and 821f71959917b9d5f577185325f227a0e891ac20cb8209c840f8a7aaceb89caf. The full 35-slot structural certificate has Git blob 6cac24902b2c058c0641699902ce6efbf732f5bd.
