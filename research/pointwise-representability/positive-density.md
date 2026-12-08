# Many Sun representations on prescribed progressions

Write a Sun representation as $n=u^2+v^2+x^2+y^2$ with $u=2^a3^b$ and $v=2^c5^d$. All six exponents and coordinates are nonnegative integers.

The following applications of a sumset theorem give families of inputs to the remaining pointwise conjecture.

* Fix $r\ge2$, an odd prime $p$, an integer $s\ge0$, and a residue $h$ modulo $L=2^r p^s$ with $4\nmid h$. For every sufficiently large $X$, at least $cX$ distinct integers $n\le X$ in this residue class have at least $c'\sqrt{\log X}$ distinct possible **second restricted roots**, with the same first root for the whole class. The constants may depend on the fixed progression.
* For every sufficiently large $X$, at least $cX$ distinct $n\le X$ have **least possible second restricted root exactly 250**. Each of these integers has at least $c'\sqrt{\log X}$ distinct possible **first restricted roots** at that minimum. These integers are all 7 modulo 8. The constants in this assertion apply to one fixed, very sparse progression.

These are lower bounds on counts in $[1,X]$. They leave open the representation of an independently prescribed integer and the registered universal H2.

## The analytic input

Let $S'$ consist of 1 and the integers all of whose prime factors are 1 modulo 4. Each is a sum of two squares. Example 2 of Artyom Radomskii's *Variants of Romanoff's theorem* gives $S'(X)\asymp X/\sqrt{\log X}$, its asymptotic with a positive leading constant, and the pair bound $S'(X,d)\ll [d/\varphi(d)]X/\log X$. Here a pair at shift $d$ starts at an element at most $X$. In Theorem 1.2 take a fixed integer base $G\ge2$ and the polynomial $f(j)=j$. For any increasing sequence $A$ of positive integers having these counting and pair bounds and $A(X/2)\gg A(X)$, at least $cX$ distinct $m\le X$ have at least $c'\sqrt{\log X}$ pairs $(a,j)$ with $a\in A$, $j\ge1$ and $m=a+G^j$. At one $m$ the indices of these pairs are distinct, since $a$ is determined by $j$. [Radomskii, v7, Theorem 1.2 and Example 2, pp. 2–3](https://arxiv.org/pdf/2504.09954v7)

For any fixed $L$ divisible by 4 and any unit class $\delta\bmod L$ with $\delta\equiv1\bmod4$, the subset $S'_\delta$ satisfies the same hypotheses. Removing the prime divisors of $L$ leaves a positive constant times $X/\sqrt{\log X}$ elements of $S'$. Indeed, inclusion-exclusion in the asymptotic multiplies the leading constant by $\prod_{q\mid L,\ q\equiv1\bmod4}(1-1/q)$, since divisibility by a product $d$ of those primes gives precisely $dS'$. For each surviving residue $w$, Dirichlet's theorem supplies a fixed prime $\ell_w\equiv\delta w^{-1}\bmod L$. It is 1 modulo 4. Multiplication by $\ell_w$ sends that entire class into $S'_\delta$. If $K=\max\ell_w$, elements up to $X/K$ give elements up to $X$, with at most $\varphi(L)$ preimages. This proves the required lower order. The upper bound and pair bound follow by inclusion in $S'$. The two-sided counting bounds imply $S'_\delta(X/2)\gg S'_\delta(X)$. [Dirichlet's theorem, MIT 18.785, Theorem 18.1](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf)

### Second-moment derivation for the linear exponent

The consequence of Theorem 1.2 used here can also be obtained directly from the two estimates on $A$ and Romanoff's convergence lemma. Fix $G\ge2$, take $H=\lfloor\log_G(X/2)\rfloor$, and count representations $m=a+G^j$ with $a\le X/2$ and $1\le j\le H$. Write $R(m)$ for their number. Their total is $HA(X/2)\gg X\sqrt{\log X}$. The diagonal contribution to $\sum_{m\le X}R(m)^2$ is this same total. Off-diagonal pairs with indices $i<j$ give a shift $G^i(G^{j-i}-1)$. Its totient ratio is at most $G/\varphi(G)$ times the ratio for $G^{j-i}-1$.

For an integer $v\ge1$, the product formula for the totient gives
\[
 \frac v{\varphi(v)}\le\zeta(2)\sum_{d\mid v}\frac{\mu^2(d)}d .
\]
Indeed the ratio of the corresponding factors at a prime $p$ is $(1-p^{-2})^{-1}$. For $d>1$ coprime to $G$, the condition $d\mid G^h-1$ amounts to $\operatorname{ord}_d(G)\mid h$. Romanoff's convergence lemma thus gives
\[
 \sum_{h\le H}\frac{G^h-1}{\varphi(G^h-1)}
 \ \ll\ H\left(1+\sum_{\substack{d>1\\(d,G)=1}}
 \frac{\mu^2(d)}{d\,\operatorname{ord}_d(G)}\right)\ll_G H .
\]
There are at most $H$ pairs of indices for each difference $h$. The pair-count bound for $A$ therefore gives $\sum R(m)^2\ll_G X\log X$. For a sufficiently small fixed $\epsilon>0$, terms with $R(m)<\epsilon\sqrt{\log X}$ contribute at most half the first moment. Cauchy–Schwarz on the remaining terms gives at least $cX$ distinct integers with the stated multiplicity. The [finite moment bound](../../lemmas/SunFiniteMoments.lean) checks this last counting inequality for a list of counts. [Gugg and Ledoan, Lemma 1 and its use in Theorem 1](https://math.colgate.edu/~integers/u63/u63.pdf) · [Primitive-norm counting and shift bounds](https://arxiv.org/pdf/2504.09954v7)

## Every primitive class modulo a power of two and an odd prime power

If $h\equiv1$ or $2\bmod4$, use variable second root $2^{Tj}$. If $h\equiv3\bmod4$, use $5^{Tj}$. Put $G=4^T$ or $25^T$ accordingly. Choose $T>0$ so that $G^2\equiv G\bmod L$. Such a $T$ always exists: the finite sequence of power residues is eventually periodic, so a multiple of its period beyond the preperiod is an idempotent exponent. Consequently $G^j\equiv G\bmod L$ for every $j\ge1$.

Choose a first root $u$ from $\{2,6\}$ when $h\equiv1\bmod4$, and from $\{1,3\}$ otherwise. In each case $\delta=h-G-u^2$ is 1 modulo 4. The two possible first squares differ by 32 or 8. The odd prime $p$ therefore cannot divide both choices of $\delta$. Pick one for which $\delta$ is a unit modulo $L$. This includes $p=3$ and $p=5$.

Apply the analytic input to $A=S'_\delta$. For every resulting $m=a+G^j$, set $n=m+u^2$. Writing $a=x^2+y^2$ yields $n=u^2+(2^{Tj})^2+x^2+y^2$ or $n=u^2+(5^{Tj})^2+x^2+y^2$. All these $n$ lie in the desired class; different $j$ give different second roots. Translating the cutoff by the fixed $u^2$ preserves both bounds after adjusting their constants. No distribution of the exponents across residue classes is assumed.

The same proof allows additional prime-power factors at any primes congruent to 1 modulo 4. Keep at most one distinct odd prime congruent to 3 modulo 4 in the modulus, and use the two choices of $u$ to avoid that prime. Take the least nonnegative representative $\delta$ and put $d=\gcd(\delta,L)$. Its prime factors are all 1 modulo 4. Then $d\equiv1\bmod4$, the reduced class $\delta/d$ is a unit modulo $L/d$, and $dS'_{\delta/d\bmod L/d}\subseteq S'_{\delta\bmod L}$. This gives the needed lower order after a fixed scaling. The upper and pair bounds still follow by inclusion in $S'$.

### Four additional inert primes can be avoided simultaneously

In fact the progression conclusion above holds for every modulus divisible by 4 with **at most four distinct prime divisors $q\equiv3\bmod4$ other than 3**. Any power of 3 and any split-prime factors are allowed. Here the second root varies through a subsequence of powers of 5 multiplied by a fixed factor 1 or 2.

Choose $e=0$ if $h\equiv3\bmod4$ and $e=1$ otherwise. Choose the fixed first root $u$ from $\{2,6\}$ for $h\equiv1\bmod4$ and from $\{1,3\}$ otherwise. The candidate second roots $2^e5^d$ have squares $4^e25^d$. If $3\mid L$, choose $u$ so $3\nmid h-u^2-4^e$: both $4^e$ and $25^d$ are 1 modulo 3 and the two first squares differ by a power of two. Every candidate then leaves a residue 1 modulo 4 and nonzero modulo 3.

For any other inert prime $q\mid L$, call $d$ blocked if $h-u^2-4^e25^d\equiv0\bmod q$. Two blocked indices at distance $j$ force $q\mid25^j-1$. The only inert primes other than 3 that occur for $1\le j\le4$ are 7 and 31, both of order 3 for 25. In detail, the factors of $25^j-1$ at $j=1,2,3,4$ are respectively $2^3\cdot3$, $2^4\cdot3\cdot13$, $2^3\cdot3^2\cdot7\cdot31$, and $2^5\cdot3\cdot13\cdot313$. Also $25^6-1=(25^3-1)\cdot2\cdot13\cdot601$, so the same two inert primes are the only additional possibilities at distance six.

On $0\le d<15$, a prime other than 7 or 31 therefore blocks at most three indices, one per block of five. Each of 7 and 31 blocks at most five indices in one class modulo 3. With at most one of them present, four primes can block at most $5+3+3+3=14$ indices. When both are present, take an unblocked class $t\bmod3$, with $0\le t<3$. On $t,t+3,t+6$ each of the remaining two primes blocks at most one index. At least one index $d$ survives in either case.

Fix this $d$ and write $\lambda=4^e25^d$. Choose $T$ so $G=25^T$ is 1 modulo the prime-power factors of $L$ coprime to 5 and 0 modulo its 5-part when that part is present. Euler's theorem and a sufficiently large multiple of the resulting exponent suffice. Thus $G^j\equiv G\bmod L$ for $j\ge1$. The residue $\delta=h-u^2-\lambda G\bmod L$ is 1 modulo 4 and has no inert prime divisor in common with $L$.

Take a positive representative $r_0$ of $\delta\bmod L$. Its common prime divisors with $\lambda L$ can only be split primes, because $\lambda$ has no prime divisors besides 2 and 5. Applying the split-factor argument above at the modulus $\lambda L$ shows that the increasing sequence
\[
 A=\{Lk:k\ge1,\ r_0+\lambda Lk\in S'\}
\]
has the required counting order. A pair at shift $v$ embeds into a pair of $S'$ with shift $\lambda v$, whose totient ratio increases by at most the fixed factor $\lambda/\varphi(\lambda)$. Hence the pair bound holds as well. For each $m=Lk+G^j$ obtained from the sumset theorem, the output $n=u^2+r_0+\lambda m$ is in the prescribed class, has fixed first root $u$, and has second root $2^e5^{d+Tj}$. The fixed affine map preserves positivity of the lower density and the number of different roots. The [finite covering lemma](../../lemmas/SunFifteenAvoidance.lean) formalizes the two counting cases. For the seven-mod-eight case, the [fifteen-offset assembly](../../lemmas/SunFifteenOffsets.lean) checks the prime divisors of all the differences used here.

## Positive density at exact minimum 250

Use the branch's fixed $C,M$ and its theorem that, for every $n=C+Mt$ with $t\ge0$, any representation with second root below 3125 must have that root equal to 250. Thus it suffices to construct many representations at 250 on the same progression. [Constants](https://github.com/tharunekam/math-work/blob/703d005b0262e78985c9c88cf4a7da6a52d02eb3/lemmas/Channel3125Offsets.lean) · [Uniform exclusion](https://github.com/tharunekam/math-work/blob/703d005b0262e78985c9c88cf4a7da6a52d02eb3/lemmas/Channel3125.lean)

Put $D=M/81$, $Q=M/18$ and $r=(C-62581)/18$. Direct integer arithmetic gives $81D=18Q=M$, $18r+62581=C$, $4\mid Q$, $r\equiv1\bmod4$, $\gcd(r,Q)=1$, and $\gcd(9,D)=1$. Choose $T>0$ with $9^T\equiv1\bmod D$, and set $G=9^T$.

Take the increasing sequence
\[
A=\{Dk:k\ge1,\ r+Qk\in S'\}.
\]
In counting-function notation, $A(X)=S'_r(r+Q\lfloor X/D\rfloor)-S'_r(r)$. The preceding progression argument with modulus $Q$ therefore gives $A(X)\asymp X/\sqrt{\log X}$ and $A(X/2)\gg A(X)$. For a positive shift $d$ not divisible by $D$ there are no pairs. For $D\mid d$, the shift between the underlying elements of $S'$ is $Qd/D=9d/2$. The range for the first member is $O(X)$ with fixed constants. The only prime this change can introduce is 3, so $(9d/2)/\varphi(9d/2)\le(3/2)d/\varphi(d)$. The pair bound required for $A$ follows from the one for $S'$.

Radomskii now gives many $m=Dk+G^j$ with many such indices $j$. Send each $m$ to
\[
 n=C+81(m-1)=250^2+81G^j+18(r+Qk).
\]
This injective affine map preserves positive lower density, with constants allowed to change. Because $m\equiv1\bmod D$, its output lies in the required progression $C+M\mathbb N$. If $r+Qk=x^2+y^2$, the identity $18(x^2+y^2)=[3(x+y)]^2+[3|x-y|]^2$ produces the two free coordinates. The first root is $3^{2+Tj}$ and the second is 250. Distinct $j$ give distinct first roots, while the uniform exclusion proves minimality of 250. Applying the source estimate at $X/162$ for all sufficiently large $X$ keeps the constructed $n$ below $X$ and preserves the order $\sqrt{\log X}$.

At $k=35$ and $j=0$, $n=C+35M$ is an explicit 179-digit member. Its two free coordinates and the lower bound 250 are checked directly in [SunMinimumExample](../../lemmas/SunMinimumExample.lean). [Exact-minimum transfer](../../lemmas/SunMinimum250.lean) · [Distinct roots and density transfer](../../lemmas/SunMinimumMultiplicity.lean) · [Arithmetic for the pair bound](../../lemmas/SunNormSequence.lean)

The analytic estimates in this argument come from the cited literature. The Lean files and kernel receipts in the branch record which finite arithmetic and witness implications have been checked.

## A transfer using the Pan–Zhang theorem

Pan and Zhang's Theorem 1.4 gives positive lower density for $m=x^2+y^2+2^{t^2}$. For every such $m$ with $t^2=2h$, the integer $4m+1$ has restricted roots $1,2^{h+1}$ and free roots $2x,2y$. If $t^2=2h+1$, use $2m+1$ with restricted roots $1,2^{h+1}$ and free roots $x+y,|x-y|$. Each affine map is injective. On any finite set of inputs, one map therefore gives a family of size at least half the number of inputs. The output is at most $4m+1$. [Pan and Zhang, Theorem 1.4](https://www.ams.org/mcom/2011-80-275/S0025-5718-2011-02445-2/S0025-5718-2011-02445-2.pdf)

Multiplying the three coordinates other than the initial 1 by $2^r$ and replacing that 1 by $3^b$ puts all the outputs in the class $9^b\bmod 2^r$. The residue classes $1\bmod8$ are precisely the powers of 9 at each precision $2^r$ for $r\ge3$. This gives a positive lower density in every such class with an explicitly fixed first root and a pure power of two for the second root. [Witness transformations](../../lemmas/SunDensityMap.lean) · [Finite counts and density implication](../../lemmas/SunDensityCount.lean) · [Dyadic generators](../../lemmas/SunDyadicClasses.lean)
