# Concentration of matched prime witnesses in every supported progression

Let $m=\log X$, $X^{0.525}\le H\le X$, and $M=\operatorname{lcm}(2,q)$.
Fix separated positive power bands for $F_s$ and $F_t^2$, with strict margins as in [the progression argument](GROWING-MODULUS-MATCHING.md). The index intervals have length between $cm$ and $Cm$, all their shifts are $o(X)$, and the shifts $d_{st}=F_s+F_t^2$ are distinct. Choose a residue and compatible input parity for which the finite local condition has a witness, and take the resulting residue modulo $M$. Put $k=\omega_{\mathrm{odd}}(q)$ and $B=6\cdot3^k$.

For every fixed $A$, all $q\le m^A$, and all sufficiently large $X$, there are
\[
 \gg {H\over M\log(2B)}
 \quad\text{inputs in this one class, each with}\quad
 \gg {M\over\varphi(M)}\,{m\over B^2}
\]
pairwise matched prime representations. In particular the input proportion within the class is $\gg1/(1+k)$, uniformly in the prime factors, their powers, the supported residue and the parity. Both the ordinary and the squared Fibonacci indices are distinct within each matching, as are the primes. Constants may depend on the fixed power bands and $A$.

## Counting a sparse set of admissible pairs

Partition each index band into disjoint intervals of length $B$, leaving a shorter interval at the end. The [translated rectangle theorem](../index-obstructions/translated-gaps/UniformRectangle.md) supplies an admissible pair in each Cartesian product of two full intervals. Select exactly one such pair per product. Call the resulting set $D$. For $q\le m^A$ the factorial bound on $k$ implies $B=m^{o(1)}$, uniformly, so
\[
 |D|\asymp m^2/B^2,\qquad \max_v\deg_D(v)\ll m/B.
\]
A fixed ordinary index belongs to one ordinary-index interval and can contribute once per squared-index interval. The same argument works after interchanging the two indices. For each input $n$ let $G_n$ consist of the pairs in $D$ with a prime residual and the prescribed congruence for $n$. Denote its edge count by $E_n$ and maximum matching size by $\nu_n$. The uniform prime supply in each reduced progression from Alweiss–Luo, Theorem 2.3, gives
\[
 S=\sum_n E_n \gg {Hm\over\varphi(M)B^2}.
\]

## Singular factors in translated Fibonacci sequences

Write $W(h)=\prod_{p\mid h}(1+1/p)$ for nonzero integers $h$. For every fixed real $r\ge1$, uniformly in integer $c$ and an interval $I$ of $O(m)$ consecutive nonnegative indices with $1\le|F_i-c|\le e^{Cm}$ whenever the difference is nonzero,
\[
 \sum_{i\in I:\,F_i\ne c} W(F_i-c)^r\ll_{C,r}m.
\]
Here and below $p$ is prime. The factors from $p>m^2$ are bounded by an absolute constant depending on $C,r$: the number of such divisors is at most $Cm/(2\log m)$, and each contributes at most $\exp(r/m^2)$. On the smaller primes expand $W^r$ into its positive squarefree-divisor sum with prime coefficients $a_r(p)=(1+1/p)^r-1$. For a nontrivial squarefree divisor $d$ write $T(d)=\max_{p\mid d}T_p$, where $T_p$ is the period of the consecutive Fibonacci pair modulo $p$. The congruence $d\mid F_i-c$ implies the corresponding congruence at a prime attaining $T(d)$. By Cassini's identity a prescribed residue occurs at most four times per period: for either parity the second coordinate satisfies a monic quadratic, and a given consecutive pair occurs once. Thus the number of indices in $I$ satisfying this divisibility condition is at most $4(Cm/T(d)+1)$.

For $R\ge2$, each prime of period at most $R$ divides $P_R=\prod_{1\le j\le\lfloor R\rfloor}F_j$. Consequently
\[
 \sum_{d:\,T(d)\le R} a_r(d)\le W(P_R)^r\ll_r (\log(2R))^r.
\]
Indeed $\log P_R=O(R^2)$; apply the Mertens product up to $R^2$ and bound $\sum_{p\mid P_R,\,p>R^2}1/p$ by $O(1)$. Dyadically summing $a_r(d)/T(d)$ now gives a bounded total. The additive counting error contributes at most $\sum_{d:\,p\mid d\Rightarrow p\le m^2}a_r(d)\ll_r(\log(2m))^r$. After dividing by $m$ this term is bounded for fixed $r$. The divisor $1$ gives the initial $O(m)$.

The identical proof applies to $W(P(F_i)-c)$ for any fixed monic integer polynomial $P$ of positive degree, under the same nonzero size bound. In the prime field $P(U)-c$ is nonzero with at most $\deg(P)$ roots, each attained by $F_i$ at most four times per period. This replaces 4 by $4\deg(P)$ in the divisibility estimate. More generally a fixed polynomial with any nonzero leading coefficient has only finitely many prime divisors of that coefficient, and their total contribution to $W^r$ can be absorbed into the constant.

## Incidences with a common index

Distinct edges incident to the same squared index have difference $F_s-F_u$, and distinct edges incident to the same ordinary index have difference $F_t^2-F_v^2$. In either case fix the common index and one varying neighbor. Apply the polynomial version of the preceding fourth-moment estimate to the remaining neighbor, with $P(U)=U$ or $P(U)=U^2$. Summing the $O(m^2)$ choices of the two fixed indices shows that the fourth powers of $W$ over all ordered off-diagonal collisions have total $O(m^3)$. This argument works across all index classes.

Within $D$ the number of these ordered collision triples is at most $2|D|\max_v\deg_D(v)\ll m^3/B^3$. Hölder bounds the sum of their weights by
\[
 (m^3/B^3)^{3/4}(m^3)^{1/4}\ll m^3/B^{9/4}.
\]
The uniform two-form upper-bound sieve for each pair of shifts in the progression gives $O(HM W(h)/(\varphi(M)^2m^2))$ prime pairs. Diagonal terms use the single-prime upper bound $O(H/(\varphi(M)m))$. Therefore
\[
 \sum_n\sum_{v\in G_n}\deg_n(v)^2
 \ll {Hm\over\varphi(M)B^2}
 \left(1+{M\over\varphi(M)}B^{-1/4}\right)
 \ll {Hm\over\varphi(M)B^2}.
\]
In the last inequality $M/\varphi(M)\le k+2$ by bounding the product over the at most $k+1$ distinct prime factors successively by $2/1,3/2,\ldots$. Exponential growth of $6\cdot3^k$ dominates $k+2$. The matched endpoints of a maximal matching meet every edge, so $E_n^2\le 2\nu_n\sum_v\deg_n(v)^2$. Cauchy–Schwarz over $n$ then yields
\[
 \sum_n\nu_n\gg {Hm\over\varphi(M)B^2}.
\]

### Isolated witnesses

One can require that each counted edge is isolated at its input inside the entire selected family: no other represented selected pair uses its ordinary index or its squared index. Only off-diagonal collisions matter. An edge with a shared endpoint belongs to at least one unordered collision, and an unordered collision involves two edges. For any fixed $r>3$, the $r$th-moment version of the preceding argument gives
\[
 \sum_n \#\{\text{nonisolated edges of }G_n\}
   \ll_r {HMm\over\varphi(M)^2 B^{3-3/r}}.
\]
Its ratio to $\sum_nE_n$ is $O_r((M/\varphi(M))B^{-1+3/r})$, which tends uniformly to zero as $k$ tends to infinity.

For any prescribed $\epsilon>0$ this ratio can be made at most $\epsilon$ uniformly for **all** $k$. Partition the bands into boxes of integer side $b=\lceil C_\epsilon B\rceil$ and choose one admissible pair in each. Such a pair exists because the larger square contains a $B\times B$ square. Then $|D|\asymp m^2/b^2$, the maximum candidate degree is $O(m/b)$, and the new ratio is $O_r((M/\varphi(M))b^{-1+3/r})$. Choose $C_\epsilon$ large using the boundedness of $(k+2)B^{-1+3/r}$. The isolated edges at an input form a matching without making any choices between colliding witnesses. Their total is at least $(1-\epsilon)\sum_n E_n$; the arbitrary-edge second moment below therefore proves the same input and witness bounds for **isolated** edges, with constants depending on $\epsilon$.

## Pairs of arbitrary edges and the input count

It remains to control the concentration of $\nu_n$ across the progression. For distinct $e,e'\in D$, put $h=d_e-d_{e'}$, which is nonzero and at most $e^{Cm}$ in absolute value. For small-prime squarefree $d$ as above, fix the squared index of $e$ and both indices of $e'$. The condition $d\mid h$ forces the ordinary index of $e$ into a fixed Fibonacci residue modulo a prime attaining $T(d)$. Enlarging to the full bands gives
\[
 {1\over |D|^2}\#\{e\ne e':d\mid d_e-d_{e'}\}
   \ \ll\ \min\left(1,{C B^4\over T(d)}+{C B^4\over m}\right).
\]
For $T(d)\le B^4$, the sum of divisor coefficients for $W$ is $O(\log(2B))$. For $2^j B^4<T(d)\le2^{j+1}B^4$ use $O(2^{-j})$ for the first term and $O(\log(2^{j+1}B^4))$ for the coefficient sum. Their product sums to $O(\log(2B))$. The second term is summed only once over divisors on primes $\le m^2$, giving $O(B^4\log(2m)/m)$. The primes exceeding $m^2$ have a bounded product as before. It follows that
\[
 {1\over |D|^2}\sum_{e\ne e'}W(d_e-d_{e'})
 \ll \log(2B)+{B^4\log(2m)\over m}
 \ll \log(2B).
\]
Apply the same one- and two-form sieve bounds to $E_n^2$. Since $B=m^{o(1)}$,
\[
 \sum_n E_n^2
 \ll {Hm\over\varphi(M)B^2}
       + {HMm^2\log(2B)\over\varphi(M)^2B^4}
 \ll {HMm^2\log(2B)\over\varphi(M)^2B^4}.
\]
There are at most $2H/M$ candidate inputs. Removing those with $\nu_n<c(M/\varphi(M))m/B^2$, for sufficiently small fixed $c$, leaves at least half the lower bound for $\sum\nu_n$. Cauchy–Schwarz on the remaining set, using $\nu_n\le E_n$, gives the asserted $\gg H/(M\log(2B))$ inputs.

## Isolation among all pairs in two short index intervals

Here the candidate graph can comprise **every** admissible pair in two contiguous index intervals. For fixed $\epsilon>0$ choose intervals of equal integer length
\[
 T=\left\lfloor c_\epsilon{\varphi(M)\over M}\,{m\over B^2}\right\rfloor
\]
within the two original bands, with $c_\epsilon$ sufficiently small. Uniformly in all $q\le m^A$, one has $T=m^{1-o(1)}$ and $T/B\to\infty$. Let $D$ consist of all locally admissible pairs in their Cartesian product. Then $N=|D|\gg T^2/B^2$ by the box bound.

For a consecutive index interval of length $T$ located within the original bands, the polynomial-shift moment proof actually gives $O_r(T+(\log(2m))^r)=O_r(T)$: the divisibility count is $O(T/T(d)+1)$, and the cutoff for prime divisors is still $m^2$ because sizes remain $\exp(O(m))$. The sum of the weights of **all** common-index collisions, before requiring primality, is therefore $O(T^3)$ by the first-moment version. The count after requiring two primes and summing inputs is $O(HMT^3/(\varphi(M)^2m^2))$. The edge first moment is $\gg HN/(\varphi(M)m)\gg HT^2/(\varphi(M)mB^2)$. Thus, by choosing $c_\epsilon$ small, at most an $\epsilon$-fraction of all represented incidences have another represented edge with the same ordinary or squared index. This time isolation is relative to the entire pair of intervals. A represented edge automatically has the requisite local parity and reduced residual since its prime is $\asymp X$ while $q\le m^A$.

The argument for arbitrary edge pairs now fixes three indices in intervals of length $T$ and uses $N^2\gg T^4/B^4$. It yields mean singular weight $O(\log(2B)+B^4\log(2m)/T)=O(\log(2B))$. Since $MN/(\varphi(M)m)\to\infty$, the off-diagonal bound dominates the single-edge second-moment term. At least $\gg H/(M\log(2B))$ inputs consequently have $\gg MN/(\varphi(M)m)$ isolated witnesses each. A lower bound for this latter scale is $\gg_\epsilon(\varphi(M)/M)m/B^6$. If $k$ is bounded, the two intervals have length comparable to $m$, so their power-band widths are bounded below independently of $X$, and the conclusion gives optimal-order isolated matches on a positive fraction of the class.

## Consequence for almost all polynomial-sized moduli

Apply the same argument on the common good-modulus set of [the progression proof](GROWING-MODULUS-MATCHING.md). In $Q<q\le2Q$, $Q\le X^\rho$, put $Y=\log m$, $K=\lceil(\log\log Y)^2\rceil$ and $B'=6\cdot3^K$. Before imposing large prime factors, select exactly one locally admissible pair per $B'\times B'$ box for the at most $K$ small odd prime divisors. The previously established large-prime loss is $o(m^2/(B')^2)$ even counting **all** pairs, so removing spoiled pairs retains a constant fraction of the selected pairs, with maximum degree $O(m/B')$. The prime supply for all translated intervals and reduced classes holds simultaneously off the same minorant exceptional set.

One additional exceptional set of $o(Q)$ moduli suffices for $M/\varphi(M)\le(B')^{1/4}$. Indeed its average is bounded by
$4\prod_p(1+1/(p(p-1)))$ using the positive divisor expansion and
$\lfloor 2Q/d\rfloor\le2Q/d$. Markov now applies as $B'\to\infty$. For all the remaining moduli, every supported residue and compatible parity has
\[
 \gg {H\over q(1+K)}\quad\text{inputs with}\quad
 \gg {M\over\varphi(M)}\,{m\over (B')^2}
\]
matched prime witnesses throughout the permitted range of $H$, with the same exceptional set for every $H$ and residue. In particular the denominator in the relative input proportion grows only like $(\log\log\log m)^2$. For fixed $\epsilon>0$ the previous constant-order conclusion on at least $(1-\epsilon)Q$ moduli continues to hold.

The persistence of the first moment after retaining one pair per box uses the published Alweiss–Luo prime minorant. The divisor and matching estimates above are elementary apart from the standard one- and two-linear-form upper-bound sieves. This is a mathematical consequence of those results and the translated rectangle lemma; the seven-module Lean decimal verifier concerns a separate residue theorem.
