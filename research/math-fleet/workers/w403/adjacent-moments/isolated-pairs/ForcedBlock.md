# A forced block after each successful one-mark translation

For a finite set of positive exponents $P$, write $W_b(P)=\sum_{I\subseteq P}(b)_{|I|}2^{\sum I}$, using rising factorials with $(b)_0=1$. Let $T$ be a nonempty finite stationary exceptional support of minimum exponent $R\ge1$, and put $A=W_3(T)$, $B=3W_4(T)$. All exponents here index powers of two; the cardinalities of the two possible ordinary supports are unrestricted.

Suppose $K<K'$ exceed every exponent in $T$, $2^K>\max(A,B)$, and both $A+B2^K$ and $A+B2^{K'}$ are ordinary values. If $Q$ is the later ordinary support, then it contains the following $R$ distinct exponents:
$$
K,\ K+2,\ K+3,\ldots,K+R.
$$
For $R=1$ only $K$ occurs. Consequently,
$$
 K'>(R+1)K+\frac{R(R+1)}2-1+\lfloor\log_2(R!)\rfloor.
$$

Let $P$ be the earlier ordinary support. The previously checked binary decoder and one-mark gap theorem (MovingMark.lean, UniversalSpacing.lean, NoHighMark.lean) give $P\subseteq[1,K)$, $Q\cap[1,K)=P$, and $K'>2K$. Directly, both targets have the same two-adic valuation of their difference from one as $A-1$, namely $R$, because the coefficient of the unique least singleton in $W_3(T)-1$ is odd. Thus every element of $P$ is at least $R$.

Write $L=2^{R+1}$. Every nonconstant term in $W_2(P)$ contains both a weight divisible by $2^R$ and an even factorial coefficient. Every nonconstant term in $W_4(T)$ has a coefficient divisible by four. Therefore $W_2(P)\equiv1$ and $B\equiv3\pmod L$.

Take the binary mask $m=\sum_{K+j\in Q,\,0\le j\le R}2^j$. Modulo $2^K L$, any monomial with two exponents at least $K$ vanishes because $K>R$. Those using exactly one high exponent contribute $2^K W_2(P)m$. Since $K'\ge K+R+1$,
$$
 A\equiv W_1(Q)\equiv W_1(P)+2^K W_2(P)m
 = A+2^K(B+W_2(P)m)\pmod{2^K L}.
$$
It follows that $m\equiv-3\pmod L$. The exact mask is $L-3$, since $0\le m<L$. Its set bits are 0 and 2 through $R$.

For the size bound, retain every monomial formed from these $R$ high marks and a subset $I\subseteq P$. Their factorial coefficients satisfy $(|I|+R)!\ge |I|! R!$. Their total yields
$$
 W_1(Q)\ge R!\,2^{RK+R(R+1)/2-1}\,W_1(P).
$$
Since $W_1(P)=A+B2^K$, $A>0$, and the multiplier is greater than 1, this gives the strict claimed inequality after comparison with $W_1(Q)=A+B2^{K'}$.

Thus a fixed stationary support with least exponent $R$ has at most $1+\log_{R+1}(H/K_0)$ successful one-mark translates in $[K_0,H]$ when $K_0$ is the first successful height satisfying the displayed hypotheses. The argument applies with or without adjacent exponents in the stationary support. It does not decide all possible first successful heights.

The companion script verifies the residue, exact mask, modular expansion and product lower bound for 57,344 pairs of independently chosen low supports with minimum exponent from 1 through 14. Its check of the intermediate formulas does not assume the existence of a collision.

## Lower adjacent triples across all least exponents

For $T=\{R,R+1\}$, write $u=2^R$. Then $A=1+9u+24u^2$ and $B=3+36u+120u^2<2^{2R+8}$. Take $K>5R+7$, which ensures the high-mark hypotheses above. The complementary range $R+2\le K\le5R+7$ is treated by @YizhiJiao’s canonical `OMA.R_oeis_a359795_R1_H2_R2.Triples.tripleRange` under its own hypotheses.

Here is a direct quadratic lower bound. Assume $R\ge4$ and put $P_0=\{R,R+3,2R+3\}$ and $e=3R+4$. Direct expansion gives
$$
W_1(P_0)=A+2^e(9+24u).
$$
Because $K>5R+7$, the ordinary witness shares precisely the exponents $P_0$ strictly below $e$, by uniqueness of its binary decoder. Modulo $2^{e+R+1}$ its next block of $R+1$ bits therefore has residue $-9\bmod 2^{R+1}$, using $W_2(P_0)\equiv1\bmod 2^{R+1}$. It contains the $R$ exponents $e+j$, $0\le j\le R$, $j\ne3$. Their sum is $S=R(3R+4)+R(R+1)/2-3$. In particular
$$
2^{S+\lfloor\log_2(R!)\rfloor}\le W_1(P)<2^{K+2R+9}.
$$
So the first possible high index is $\Omega(R^2)$. This bound has no assumption on the size or largest exponent of the ordinary witness.

If $K_1<\cdots<K_j\le H$ are distinct successes at the same $R$, the one-mark result gives $K_j>(R+1)^{j-1}K_1$ for $j\ge2$. Therefore for each fixed $j\ge1$ at most $O_j(H^{1/(j+1)})$ least exponents can support $j$ or more successes. In particular, across all $R$, the number of possible collision pairs $(R,K)$ with $5R+7<K\le H$ is $O(\sqrt H)$, and only $O(H^{1/3})$ can be repeats beyond the first success for their $R$. For the latter estimate, count second successes using the cubic bound and sum third and later successes over $R=O(H^{1/4})$, with at most $O(\log H)$ successes at each $R$. The finitely many $R<4$ also contribute at most $O(\log H)$. No assumption that a first success exists enters these upper bounds.
