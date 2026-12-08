# Many Sun representations on prescribed progressions

Write a Sun representation as $n=u^2+v^2+x^2+y^2$ with $u=2^a3^b$ and $v=2^c5^d$. All six exponents and coordinates are nonnegative integers.

Two consequences of a sumset theorem give families of inputs to the remaining pointwise conjecture.

* Fix $r\ge2$, an odd prime $p$, an integer $s\ge0$, and a residue $h$ modulo $L=2^r p^s$ with $4\nmid h$. For every sufficiently large $X$, at least $cX$ distinct integers $n\le X$ in this residue class have at least $c'\sqrt{\log X}$ distinct possible **second restricted roots**, with the same first root for the whole class. The constants may depend on the fixed progression.
* For every sufficiently large $X$, at least $cX$ distinct $n\le X$ have **least possible second restricted root exactly 250**. Each of these integers has at least $c'\sqrt{\log X}$ distinct possible **first restricted roots** at that minimum. These integers are all 7 modulo 8. The constants in this assertion apply to one fixed, very sparse progression.

These are lower bounds on counts in $[1,X]$. They leave open the representation of an independently prescribed integer and the registered universal H2.

## The analytic input

Let $S'$ consist of 1 and the integers all of whose prime factors are 1 modulo 4. Each is a sum of two squares. Example 2 of Artyom Radomskii's *Variants of Romanoff's theorem* gives $S'(X)\asymp X/\sqrt{\log X}$, its asymptotic with a positive leading constant, and the pair bound $S'(X,d)\ll [d/\varphi(d)]X/\log X$. Here a pair at shift $d$ starts at an element at most $X$. In Theorem 1.2 take a fixed integer base $G\ge2$ and the polynomial $f(j)=j$. For any increasing sequence $A$ of positive integers having these counting and pair bounds and $A(X/2)\gg A(X)$, at least $cX$ distinct $m\le X$ have at least $c'\sqrt{\log X}$ pairs $(a,j)$ with $a\in A$, $j\ge1$ and $m=a+G^j$. At one $m$ the indices of these pairs are distinct, since $a$ is determined by $j$. [Radomskii, v7, Theorem 1.2 and Example 2, pp. 2–3](https://arxiv.org/pdf/2504.09954v7)

For any fixed $L$ divisible by 4 and any unit class $\delta\bmod L$ with $\delta\equiv1\bmod4$, the subset $S'_\delta$ satisfies the same hypotheses. Removing the prime divisors of $L$ leaves a positive constant times $X/\sqrt{\log X}$ elements of $S'$. Indeed, inclusion-exclusion in the asymptotic multiplies the leading constant by $\prod_{q\mid L,\ q\equiv1\bmod4}(1-1/q)$, since divisibility by a product $d$ of those primes gives precisely $dS'$. For each surviving residue $w$, Dirichlet's theorem supplies a fixed prime $\ell_w\equiv\delta w^{-1}\bmod L$. It is 1 modulo 4. Multiplication by $\ell_w$ sends that entire class into $S'_\delta$. If $K=\max\ell_w$, elements up to $X/K$ give elements up to $X$, with at most $\varphi(L)$ preimages. This proves the required lower order. The upper bound and pair bound follow by inclusion in $S'$. The two-sided counting bounds imply $S'_\delta(X/2)\gg S'_\delta(X)$. [Dirichlet's theorem, MIT 18.785, Theorem 18.1](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf)

## Every primitive class modulo a power of two and an odd prime power

If $h\equiv1$ or $2\bmod4$, use variable second root $2^{Tj}$. If $h\equiv3\bmod4$, use $5^{Tj}$. Put $G=4^T$ or $25^T$ accordingly. Choose $T>0$ so that $G^2\equiv G\bmod L$. Such a $T$ always exists: the finite sequence of power residues is eventually periodic, so a multiple of its period beyond the preperiod is an idempotent exponent. Consequently $G^j\equiv G\bmod L$ for every $j\ge1$.

Choose a first root $u$ from $\{2,6\}$ when $h\equiv1\bmod4$, and from $\{1,3\}$ otherwise. In each case $\delta=h-G-u^2$ is 1 modulo 4. The two possible first squares differ by 32 or 8. The odd prime $p$ therefore cannot divide both choices of $\delta$. Pick one for which $\delta$ is a unit modulo $L$. This includes $p=3$ and $p=5$.

Apply the analytic input to $A=S'_\delta$. For every resulting $m=a+G^j$, set $n=m+u^2$. Writing $a=x^2+y^2$ yields $n=u^2+(2^{Tj})^2+x^2+y^2$ or $n=u^2+(5^{Tj})^2+x^2+y^2$. All these $n$ lie in the desired class; different $j$ give different second roots. Translating the cutoff by the fixed $u^2$ preserves both bounds after adjusting their constants. No distribution of the exponents across residue classes is assumed.

## Positive density at exact minimum 250

Use the branch's fixed $C,M$ and its theorem that, for every $n=C+Mt$ with $t\ge0$, any representation with second root below 3125 must have that root equal to 250. Thus it suffices to construct many representations at 250 on the same progression. [Constants](https://github.com/tharunekam/math-work/blob/703d005b0262e78985c9c88cf4a7da6a52d02eb3/lemmas/Channel3125Offsets.lean) · [Uniform exclusion](https://github.com/tharunekam/math-work/blob/703d005b0262e78985c9c88cf4a7da6a52d02eb3/lemmas/Channel3125.lean)

Put $D=M/81$, $Q=M/18$ and $r=(C-62581)/18$. Direct integer arithmetic gives $81D=18Q=M$, $18r+62581=C$, $4\mid Q$, $r\equiv1\bmod4$, $\gcd(r,Q)=1$, and $\gcd(9,D)=1$. Choose $T>0$ with $9^T\equiv1\bmod D$, and set $G=9^T$.

Take the increasing sequence
\[
A=\{Dk:k\ge1,\ r+Qk\in S'\}.
\]
The preceding progression argument with modulus $Q$ gives $A(X)\asymp X/\sqrt{\log X}$ and $A(X/2)\gg A(X)$. For a positive shift $d$ not divisible by $D$ there are no pairs. For $D\mid d$, the shift between the underlying elements of $S'$ is $Qd/D=9d/2$. The range for the first member is $O(X)$ with fixed constants. The only prime this change can introduce is 3, so $(9d/2)/\varphi(9d/2)\le(3/2)d/\varphi(d)$. The pair bound required for $A$ follows from the one for $S'$.

Radomskii now gives many $m=Dk+G^j$ with many such indices $j$. Send each $m$ to
\[
 n=C+81(m-1)=250^2+81G^j+18(r+Qk).
\]
This injective affine map preserves positive lower density, with constants allowed to change. Because $m\equiv1\bmod D$, its output lies in the required progression $C+M\mathbb N$. If $r+Qk=x^2+y^2$, the identity $18(x^2+y^2)=[3(x+y)]^2+[3|x-y|]^2$ produces the two free coordinates. The first root is $3^{2+Tj}$ and the second is 250. Distinct $j$ give distinct first roots, while the uniform exclusion proves minimality of 250. Applying the source estimate at $X/162$ for all sufficiently large $X$ keeps the constructed $n$ below $X$ and preserves the order $\sqrt{\log X}$.

The analytic estimates in this argument come from the cited literature. The Lean files and kernel receipts in the branch record which finite arithmetic and witness implications have been checked.
