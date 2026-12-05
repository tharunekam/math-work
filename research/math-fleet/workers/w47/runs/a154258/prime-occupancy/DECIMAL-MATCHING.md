# Near-prime Fibonacci matchings with prescribed final decimal digits

Fix $M=2^a5^b$ with $a,b\ge0$, a class $r\bmod M$, and
$0<\eta<u<1$. For sufficiently large $X$ and every $X^{0.525}\le H\le X$,
at least $\delta H$ integers $n\in(X,X+H]$ with $n\equiv r\bmod M$
have at least $c\log X$ representations
$$n=p+F_s+F_t^2.$$
The primes, the ordinary indices and the squared indices are each pairwise
distinct. All primes are odd, $s,t>1$, $F_s$ is odd, the two sets of
indices are disjoint, and every representation counted satisfies
$$X^\eta<F_t^2\le n-p<X^u.$$
The positive constants $c,\delta$ and the threshold can depend on the
fixed modulus and exponents. This includes every fixed string of terminal
decimal digits. The proof uses the published Baker–Harman–Pintz lower
bound for ordinary primes. It also applies to any fixed binary or
hexadecimal suffix.

## Odd Fibonacci values modulo powers of two and five

Act on $(F_n,F_{n+1})^T$ by the matrix $Q$ with rows $(0,1)$ and $(1,1)$.
Thus $Q^j$ has rows $(F_{j-1},F_j)$ and $(F_j,F_{j+1})$ for $j\ge1$.

Modulo 8, $Q^6=5I$. Squaring and inducting gives
$$Q^{3\cdot2^{k-1}}\equiv (1+2^k)I\pmod{2^{k+1}}\qquad(k\ge2).$$
Indeed, the square of a matrix congruent to $(1+2^k)I$ modulo $2^{k+1}$
is congruent to $(1+2^{k+1})I$ modulo $2^{k+2}$. For odd $F_n$ the
index shift $3\cdot2^{k-1}$ therefore interchanges its two lifts from
modulo $2^k$ to modulo $2^{k+1}$. Modulo 4, $F_2=1$ and $F_4=3$.
Induction realizes every odd residue modulo every $2^k$. The matrix
period divides $3\cdot 2^{k-1}$ for $k\ge2$.

Modulo 25, $Q^{20}=I+5B$ with $B$ having rows $(1,3)$ and $(3,4)$
modulo 5. The binomial theorem gives
$$Q^{20\cdot5^{j-1}}\equiv I+5^jB\pmod{5^{j+1}}\qquad(j\ge1).$$
Through $0\le n<20$ the derivative $F_n+3F_{n+1}$ is nonzero modulo 5.
Moreover, for each of the four classes of $n$ modulo 4, the five
indices of that class in $[0,20)$ give all five residues of $F_n$ modulo 5.
The finite checks are recorded in [DecimalSeedBases.lean](DecimalSeedBases.lean).
The derivative remains a unit after translating $n$ by a multiple of 20.
If $n$ realizes the desired residue modulo $5^j$, let $n$ vary by
$d\cdot20\cdot5^{j-1}$ for $d=0,1,2,3,4$. Modulo $5^{j+1}$ the changes
in $F_n$ are $d\cdot5^j(F_n+3F_{n+1})$. This gives all five lifts while
preserving $n\bmod 4$. The matrix period divides $20\cdot5^{j-1}$.

Enlarge the binary factor to at least 4 and the quinary factor to at
least 5 if necessary. For any odd target $z\bmod 2^k5^j$, first choose
a binary index $n_2$. Then choose a quinary index $n_5\equiv n_2\bmod 4$
giving the target value modulo $5^j$. The gcd of the two stated matrix
periods divides 4. The generalized Chinese remainder theorem on the
indices gives $F_s\equiv z\bmod 2^k5^j$. Every such target occurs on
an entire arithmetic progression of indices. If $M$ is odd, fix one
lift of the input residue to modulo $2M$ and work there.

### Exact frequencies of the odd suffixes

Jacobson determined the binary residue frequencies and gave the corresponding distribution modulo $2^a5^b$, including the 3-to-1 distinction for odd residues. The short lifting argument here isolates the part used to count Sun witnesses. [E. T. Jacobson, *Distribution of the Fibonacci Numbers Mod $2^k$*, Fibonacci Quarterly 30 (1992), 211–215, especially p. 215](https://www.fq.math.ca/Scanned/30-3/jacobson.pdf#page=5)

For $a\ge3$, $b\ge1$ and every odd $r\bmod 2^a5^b$, the number of occurrences of $F_n\equiv r$ in one period of length $T=3\cdot2^{a-1}5^b$ is
\[
 \begin{cases}
  3,& r\equiv1\pmod4,\\
  1,& r\equiv3\pmod4.
 \end{cases}
\]
In particular a prescribed odd target of the second type can be absent from $T-1$ consecutive indices. For $10^j$ with $j\ge3$ one has $T=3\cdot10^j/2$. This shows the scale of the complete-index-block argument for decimal moduli up to a constant times $\log X$.

In the six entries modulo 4, the odd residues 1 and 3 occur three times and once respectively. Moving an odd binary entry by the binary period toggles its next bit, so each lifting step gives each of its two child residues the same count that its parent had in the preceding period. On the quinary side, the distinguished map
\[
 n\longmapsto(n\bmod4,F_n\bmod5^b)
\]
from $0\le n<4\cdot5^b$ onto the product of the two residue sets is surjective by the preceding lifting proof and periodicity. Both sets have the same cardinality, so each pair occurs exactly once. For each binary index class modulo $3\cdot2^{a-1}$, exactly one quinary index modulo $4\cdot5^b$ is compatible with that class modulo 4 and has the required value. The periods have gcd 4, so the index CRT gives one solution per compatible pair in a full period $T$. This proves the formula. In the small cases $a=2$ or $a=1$, $b\ge1$, the binary and quinary periods have gcd 2 or 1 respectively. For $a=2$ this yields counts six or two in the period $12\cdot5^b$; for $a=1$ every odd target occurs eight times in that same period.

## Counting the witnesses

Choose exponents $0<v_1<v_2<\min(0.525,\eta/2)$ and
$\eta<w_1<w_2<u$. Use ordinary indices with $X^{v_1}<F_s<X^{v_2}$
and squared indices with $X^{w_1}<F_t^2<X^{w_2}$. Choose $t$ in a
single class modulo 12 where $F_t$ has the parity of $r$.
Every fixed periodic class of indices contributes order $\log X$ indices
in the corresponding band by exponential Fibonacci growth.
The two index ranges are disjoint. The distance between consecutive
distinct squared values in the latter band is $\gg X^{w_1}$, so every
pair $(s,t)$ has a distinct shift $F_s+F_t^2$.

For **each fixed** $t$ use all primes in
$$(X-F_t^2,\ X+H-F_t^2-X^{v_2}].$$
The Baker–Harman–Pintz quantitative lower bound gives $\gg H/\log X$
primes before the upper-end truncation. In detail, start at $y=X-F_t^2$
and pack consecutive forward blocks of length $y^{0.525}$, updating
$y$ at each block. If $H\le2(2X)^{0.525}$, the first block already
supplies the claimed order and fits because $X-F_t^2<X$. Otherwise the
uncovered remainder is at most $(2X)^{0.525}\le H/2$. Each starting
point is comparable to $X$. Deleting a terminal piece of length
$X^{v_2}$ loses at most $X^{v_2}+1=o(H/\log X)$ primes. This argument
allows $F_t^2$ to exceed $H$ because it translates the interval
separately for each $t$.

For every remaining prime $p$, the class $r-p-F_t^2$ is odd.
It occurs as $F_s$ along a fixed progression of indices, hence for
$\gg_M\log X$ available ordinary indices. Each resulting $n$ lies in
$(X,X+H]$ and belongs to the prescribed input class. Summing over the
$\gg\log X$ choices of $t$ gives $\gg_M H\log X$ edges of the
bipartite representation graphs $G_n$. The deficit inequalities follow
from $\eta<w_1<w_2<u$ and $v_2<w_1$.

For clarity, let $W(d)=\prod_{\ell\mid d}(1+1/\ell)$, with prime factors
$\ell$. The short-interval Selberg upper sieve bounds prime pairs with
a fixed nonzero even difference $d$ by $O(HW(d)/\log^2 H)$ uniformly
in the initial point here. Its one-prime bound is $O(H/\log H)$.
The Fibonacci rank-of-apparition mean estimate gives
$\sum_{j\le L}W(F_j)=O(L)$. These are precisely the two upper bounds
used in the matching moment argument.

For two ordinary indices sharing a squared index, separate their
classes modulo 12 first. The square of the total degree is bounded by
12 times the sum of the squared degrees within these classes.
For $s>v$ in one class write $b=(s-v)/2$. Then
$F_s-F_v=F_b L_{(s+v)/2}$, where $L_j$ is the Lucas number, so its
weight is at most $W(F_b)W(F_{s+v})$. The map $(s,v)\mapsto(b,s+v)$
is injective. For two squared indices in the chosen class,
$F_t^2-F_l^2=F_{t+l}F_{t-l}$ for $t>l$, and $(t,l)\mapsto(t+l,t-l)$
is injective. All coordinates are $O(\log X)$, so each sum of pair
weights is $O(\log^2 X)$ by the mean estimate. Including the diagonal
and summing over the $O(\log X)$ vertices gives
$\sum_n\sum_{v\in G_n}\deg_n(v)^2=O(H\log X)$.

Take a maximal matching of cardinality $m_n$ in each graph. Every edge
meets a matched endpoint. Cauchy–Schwarz gives
$(\sum_n E_n)^2\le 2(\sum_n m_n)(\sum_n\sum_v\deg_n(v)^2)$, hence
$\sum_n m_n\gg_M H\log X$. Since each $m_n=O(\log X)$ and the interval
has at most $H+1$ integers, a positive proportion has
$m_n\ge c\log X$. Distinct shifts give distinct primes for a fixed $n$.

If one instead requires the **ordinary** Fibonacci term to dominate
with an independently prescribed lower exponent, a common prime bulk
for the whole family only gives this argument when that term is
$o(H/\log X)$. The proof above deliberately leaves the ordinary terms
small and allows arbitrarily large sublinear exponents on the squares.

## Uniformly many inputs in every decimal suffix up to size log X

In fact constants $c,\delta,\kappa>0$ can be chosen independently of
the suffix length for all $M=2^a5^b\le\kappa\log X$. For every target
class, the number of good inputs is at least $\delta H/M$ and their
matching sizes are at least $c\log X$. Using the published short-interval
prime minorant of Alweiss and Luo, this holds for **either** ordering of
the ordinary and squared Fibonacci bands, with either term as large as a
prespecified sublinear power of $X$. The positive constants may depend
on the chosen separated bands. For a modulus with no factor 2, take
one parity lift and replace $M$ by $2M$, at a cost of an absolute
factor.

Write $m=\log X$. The common period of the consecutive Fibonacci pair
modulo $M$ is at most $C M$ by the explicit binary and quinary periods
above, including the small cases by enlargement. Every odd residue
occurs on a class of indices of this common period. Any fixed positive
power band for $F_s$ contains a consecutive interval of at least
$c_0 m$ possible indices. Choose $\kappa$ small enough that each such
index class contributes at least $c_1 m/M$ indices. Fix a squared
index $t$ with the parity of $F_t$ equal to that of $r$. As $a$ ranges
over the $\varphi(M)$ units modulo $M$, the residues
$r-F_t^2-a$ are distinct odd Fibonacci targets. Consequently at least
$c_1\varphi(M)m/M\gg m$ ordinary indices in the band have a reduced
prime residual. There are $\gg m$ squared indices in a fixed suitable
class modulo 12. These counts are uniform in $M$, since
$M/\varphi(M)\le 5/2$ for binary–quinary moduli.

For each admissible pair individually, apply Alweiss and Luo's
quantitative prime minorant with $Q=M$, $z=\max(H,x^{0.525})$ and the
translated endpoint $x=X+H-F_s-F_t^2+1$. The maximum absolute error
in a single class is $O_A(H/m^A)$ and the main contribution is
$\gg H/(\varphi(M)m)$; take $A=4$. The first moment is therefore
$\gg Hm/M$. Counting two prime forms on $n=r+Mk$ by the upper-bound
sieve costs
$O\left({H\over M m^2}(M/\varphi(M))^2W(h)\right)
 = O\left({H W(h)\over M m^2}\right)$
for a nonzero even difference $h$, and the one-form upper bound is
$O(H/(Mm))$. Partition the ordinary side by index residue modulo 12
in the degree squares. The same unrestricted Fibonacci pair-weight
mean used above bounds the sum of $W(h)$ by $O(m^2)$ at each vertex.
There are $O(m)$ vertices, so $\sum_{n,v}\deg_n(v)^2=O(Hm/M)$.
The maximal-matching argument gives $\sum_n\nu_n\gg Hm/M$; each
matching is $O(m)$ and the number of candidate inputs is $O(H/M)$.
This proves the two uniform lower bounds.

The bands can make $F_s$ the macroscopic summand because each
individual pair receives its own translated prime interval. The
elementary common-bulk BHP argument above also gives the uniform
$H/M$ count when $F_t^2$ is the macroscopic summand and $F_s=o(H/m)$:
each prime gives $\gg m/M$ acceptable ordinary indices at each $t$,
and the same progression-restricted upper bounds give the stated
degree moment. Using the separately identified Li preprint, Theorem 3,
one may replace $0.525$ by $0.520$ in the two-orientation theorem.

[Uniform short-interval prime count](SHORT-INTERVAL-AP-OCCUPANCY.md).
[Progression sieve and degree estimates](GROWING-MODULUS-MATCHING.md).

For every fixed $A>0$ this uniform-in-the-suffix conclusion extends further
to all $M\le(\log X)^A$. Coprimality of the residual uses only the
prime divisors 2 and 5. The bounded-prime-factor theorem maintains
the same positive proportion of admissible index pairs independently
of the prime powers. [Growing-modulus matching proof](GROWING-MODULUS-MATCHING.md).

R. C. Baker, G. Harman and J. Pintz, “The difference between consecutive
primes, II,” *Proceedings of the London Mathematical Society* 83
(2001), 532–562, final quantitative estimate on p. 562.
[Paper](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf).
The finite base checks use the Lean kernel. The infinite lift,
analytic prime estimates and matching deduction above are mathematical proofs in prose.
