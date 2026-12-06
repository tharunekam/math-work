# A sufficient total of 512m colors in Erickson's problem

For every integer $m\ge3$ and $c\ge512m$, the countably infinite complete graph has an exact $c$-edge-coloring for which every infinite induced clique avoids palette size $m$.

We use the [four-role coloring and tail construction](occupancy-800.md), which follows the four-set method of Stacey and Weidl and Ranđelović. The improvement comes from balancing the number of copies of each label. All but 60 labels have six copies, and the other 60 have seven. [Stacey and Weidl](https://www.sciencedirect.com/science/article/pii/S009589569891855X) · [Ranđelović, §3](https://arxiv.org/html/2512.04233v1#S3)

## A sample with enough surviving positions

Write $T(k)=k(k-1)/2$, $S\ge58$ and $r=\lceil S/2\rceil$. Take $M=6q+60$ positions. In each of four independent roles uniformly permute the multiset of slots on $q$ labels with the indicated multiplicities. A dense tuple is an $r$-subset of positions that collectively occupies at most $S$ labels across the four roles.

A pair of distinct positions agrees in one role with probability
$$
p=\frac{30q+720}{M(M-1)}.
$$
Sharing a recolored edge requires agreement in a role on each side of the bipartition, giving at most four pairs of roles to check. The expected number of conflicting position pairs is at most $2M(M-1)p^2$. For $q\ge300$ this is at most $2(5+425/(M-1))^2<55$. We prove below that the expected number $D$ of dense tuples is less than one. The sum of the two integer obstruction counts is then at most 55 for some sample. Deleting one position from each surviving obstruction leaves at least $6q+5$ positions. Any smaller number may be retained.

For a single role put $A_j(X)=(1+X)^j-1$ and use a weight $0<y<1$ per occupied label. The role polynomial is
$$
F_q(X)=(1+yA_6(X))^{q-60}(1+yA_7(X))^{60}.
$$
At $r$ fixed positions the underlying unordered slot set is uniform. Summing the weighted count over the four roles and over the position sets gives
$$
D\le y^{-S}\frac{([X^r]F_q(X))^4}{\binom{M}{r}^{3}}.
$$

## Exact bounds for 58 through 4,095

Choose $q_0$ to be the largest integer satisfying $T(4q_0-1)+2<512(T(S-2)+3)$. Before extending the weighted sum to all occupancies, fix the occupied label counts of each role. A role with $k$ occupied regular labels and $j$ occupied seven-slot labels contributes a factor $\binom{q-60}{k}\binom{60}{j}[X^r]A_6^k A_7^j$. With total occupancy $u\le S$, the logarithmic derivative in real $q$ of the resulting term, including the three binomial denominators, is at most
$$
\frac{u}{q-60-r}-\frac{3r}{q+10}.
$$
This uses the falling products for the binomials, $k\le r$ in each role, and $M=6(q+10)$. Each positive term decreases for $q\ge q_0$ because $u\le2r$ and the verifier checks $q_0>200+3r$. Thus an upper bound at $q_0$ for the restricted sum applies to every larger $q$. We extend the weighted sum only after making this comparison.

At $q=q_0$ use $y=P/Q$, the reduced fraction $15625S/[102024(4q-S)]$. Put $H_r=r!Q^r[X^r]F_q$. The exact integer test is
$$
H_r^4 < r!\,(M)_r^3 P^S Q^{4r-S},\qquad (M)_r=M(M-1)\cdots(M-r+1).
$$

The [verifier](balanced-slots-512.mjs) supplies two evaluations. The first differentiates the product $F_q(QX)$ and clears the two one-label polynomial denominators. Their product has degree 13. The second evaluates the powers for the six-slot and seven-slot populations separately and convolves the resulting factorial-scaled coefficients using binomial coefficients. Both methods check the strict inequality at each of the 4,038 support sizes. A third [direct binomial-mixture calculation](balanced-slots-mixture.mjs) expands the two populations into independent binomial variables $I,J$ and sums $(6I+7J)_r$ against their joint law. Its [five coefficient hashes](balanced-slots-mixture.json) agree with both recurrences, including the maximizing case. The largest upper bound rounded upwards to millionths is 196,484 at $S=58$. The smallest label count is $q_0=314$ there. [Exact output](balanced-slots-512.json)

## A uniform estimate for every larger support

For $S\ge4096$ take $q\ge\lceil113S/20\rceil$. Write $t=q/S$, $R=4097/8192$ and $x=2/5$. Then $1/2\le r/S\le R$. Put
$$
A=A_6(x)+\frac{60}{q}(A_7(x)-A_6(x))<327/50,\qquad y=(4tA)^{-1}.
$$
The weighted arithmetic-geometric mean inequality gives $F_q(x)\le(1+yA)^q$. Nonnegative coefficients give $[X^r]F_q\le F_q(x)/x^r$. Summing the chord lower bound for $\log(1-j/M)$ over $0\le j<r$ gives $(M)_r\ge[M(M-r)]^{r/2}$. The trapezoid bound for $\log(r!)$ gives $r!\le e\sqrt r(r/e)^r$. Finally $\log(1+z)\le z-z^2/2+z^3/3$ for $z\ge0$.

Using $M\ge6tS$ in the binomial denominator now gives
$$
D\le e^3r^{3/2}\left[4tA\exp\!\left(1-\frac1{8t}+\frac1{48t^2}\right)\right]^S
\left[\frac{R^3}{e^3 x^4[6t(6t-R)]^{3/2}}\right]^r .
$$
The last bracket is less than one since $6t>33$, $6t-R>32$ and $R<1$. Substituting the lower bound $r\ge S/2$ in that exponent gives $D\le e^3r^{3/2}B^{S/2}$, where
$$
B=\frac{16A^2R^3}{e x^4[6(6-R/t)]^{3/2}t}
\exp\!\left(-\frac1{4t}+\frac1{24t^2}\right).
$$

The verifier checks $B<99/100$ with rational arithmetic. Uniformly $\sqrt{6(6-R/t)}>1191/200$ and $e>2718/1000$. On $113/20\le t\le59/10$, use the left endpoint for the rational prefactor and bound the exponential above by $1/(1+\delta+\delta^2/2)$ with $\delta=1/(4(59/10))-1/(24(113/20)^2)>0$. For $t\ge59/10$ the rational prefactor alone is below $99/100$. Put $n=\lfloor S/140\rfloor\ge29$. Since $(100/99)^{70}>2$, the exponential factor $B^{S/2}$ is below $2^{-n}$. Also $e^3r^{3/2}<27\cdot140^2(n+1)^2<2^n$. The last inequality holds at 29 and persists because $(n+2)^2<2(n+1)^2$. This proves the required strict bound for all $S\ge4096$.

## From positions to the claimed coloring

For $\widehat q=\lceil113S/20\rceil$ we have $4\widehat q-1\le(113S+15)/5$. The polynomial
$$
25\cdot512((S-2)(S-3)+6)-100-(113S+15)^2
$$
is positive at 4096 with positive first and second differences from that point onward. Therefore $T(4\widehat q-1)+2<512(T(S-2)+3)$ throughout the large range.

The [fixed-target results](balanced-range-1564.md) handle $3\le m\le1564$. For larger $m$ let $k$ be minimal with $T(k)\ge m$ and set $S=k+1$. The established triangular-plus-one and triangular-plus-two cases leave $m\ge T(S-2)+3$. For the tail shift $h\in\{1,2\}$ in the [coloring proof](occupancy-800.md), let $n$ be least with $T(n)\ge c-h$ and the same parity as $c-h$. Our order bounds imply $n\ge4q_0$ in the finite range or $n\ge4\widehat q$ in the large range. With $q=\lfloor n/4\rfloor$, the required support count is $(T(n)-(c-h))/2\le (3n-6)/2\le6q+3$. The retained positions suffice. Each support removes two internal colors, the parity condition excludes the target at order $k$, and the dense-tuple exclusion gives the required lower bound at every larger order. The tail shift then realizes precisely $c$ colors and avoids $m$ in every infinite induced clique.

Run `node balanced-slots-512.mjs` and `node balanced-slots-512.mjs --independent` and compare each output with the archived JSON. Lean formalization of this quantitative bound remains open.
