# A uniform bound for triangular output indices in every translated interval

Write $T(j)=j(j+1)/2$. Let $D(m)$ concatenate the absolute differences of adjacent decimal digits. W109 proved that the number of indices $j\le J$ for which $T(j)=D(m)$ for some natural $m$ is $O(J^\alpha)$, where $\alpha=\log_{10}(8.952455)<0.952$. Its argument controls the leading digits of a triangle from its size. The following extension controls arbitrarily far translated intervals through the low digits alone.

**Theorem.** Let $H\ge1$, let $a,c$ be integers, and let $d$ be an integer coprime to ten. At most $C H^\alpha$ integers $0\le r<H$ have $T(a+dr)+c=D(m)$ for some natural $m$. The constant is absolute and independent of the intercept, the output shift and the stride. In particular the set of possible triangular output indices has upper Banach density zero. This restricts the outputs of A087597 even though the theorem allows arbitrary preimages.

The [predecessor's output-language estimate](https://github.com/tharunekam/math-work/blob/6409cbd5198da6b55915efc5a964dddcf1741651/research/math-fleet/workers/w109/runs/a087597/digit-language/OUTPUT_INDICES.md) gives $C_0\lambda^u$ as an upper bound for the number of possible strings of $u$ consecutive difference digits, with $\lambda=8.952455$. It applies to every prefix and suffix, in either direction, by taking the corresponding segment of a digit walk. Padding a whole output with initial zeros preserves its realizability: each such digit repeats the first digit of the original walk. Length zero contributes one empty word.

## Restricting a suffix to a congruence class

Put $q=10^t$. For $1\le M\le q$ and any residue $b\pmod M$, the number of accepted padded $t$-digit values $y<q$ congruent to $b$ is at most

$$C_1 q^\alpha M^{-\alpha}.$$

Take $\ell=\lfloor\log_{10} M\rfloor$. A particular prefix of length $t-\ell$ leaves an interval of length $10^\ell\le M$ for the suffix, containing at most one representative of the specified congruence. There are at most $C_0\lambda^{t-\ell}\le C_0\lambda q^\alpha M^{-\alpha}$ such prefixes. This bound is uniform even when $M$ has many factors in common with ten.

## Pulling the language back under the triangular polynomial

The value of $T(j)\bmod q$ depends only on $j\bmod 2q$. For each admissible $y=(T(j)+c)\bmod q$, count solutions using
$$ (2j+1)^2=8(y-c)+1\pmod {5^t}.$$
Modulo $2^{t+1}$ there are at most two possible residues of $j$: if $k$ is one solution then $2^{t+1}\mid(j-k)(j+k+1)$, and exactly one factor is even. Work modulo $5^t$ for the other part and combine by the Chinese remainder theorem.

First fix $v=v_5(2j+1)$ with $2v<t$. Then $y\equiv c-8^{-1}\pmod{5^{2v}}$, taking the modulus-one condition as empty. For each such $y$ there are at most $2\cdot5^v$ choices modulo $5^t$: divide the square congruence by $5^{2v}$, obtaining at most two roots among units modulo $5^{t-2v}$, with $5^v$ lifts each. The two-root bound follows by factoring the difference of two squares, since their unit roots cannot have both sum and difference divisible by five. The congruence bound on accepted words thus gives at most
$$ 4 C_1 q^\alpha 5^{(1-2\alpha)v} $$
index classes of this valuation.

For the remaining indices $5^{\lceil t/2\rceil}\mid 2j+1$. Now $y\equiv c-8^{-1}\pmod {5^t}$; each $y$ gives at most $2\cdot 5^{\lfloor t/2\rfloor}$ indices modulo $2q$, hence $O(q^\alpha 5^{(1/2-\alpha)t})$ classes. Because $\alpha>1/2$, the sum over the regular valuations is a convergent geometric series and the last bound is also $O(q^\alpha)$.

Choose $t=\lfloor\log_{10}H\rfloor$ for $H\ge10$. Multiplication by $d$ and translation by $a$ permute residues modulo $2q$. The interval in $r$ meets each residue at most five times because $H<10q$. A realized output must have an accepted suffix, so summation gives the theorem. The bounded range of smaller $H$ is absorbed into the absolute constant.

The same proof works for any set of digit strings closed under taking subwords and the required zero padding, whose length-$t$ word count is $O(10^{\alpha t})$ for a fixed $\alpha>1/2$. All analytic estimates in this extension reduce to the finite-state word bound and a geometric series.
