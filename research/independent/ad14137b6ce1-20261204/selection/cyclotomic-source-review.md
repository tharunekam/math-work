# A086811 source review, 3 December 2026

**Gong proved integrality. The general lower bound remains conjectural in the sources reviewed.** The exact divisor formula reduces that question to the lower bound in Möller’s conjecture. The OEIS entry explicitly describes the lower bound itself as unproved. Selecting the conjunction as a known-theorem formalization would leave a mathematical gap.

## Catalog statement

Repository `tharunekam/open-math-agents`, checkout `997e250e2ff63427d0b364ed986f2ab40a5562c9`, path `statements/oeis-a086811.lean`, SHA-256 `c913033fa25d2396fc04528348d4ed86ae546885b39a0201975e8b87459df05d`. The file had no local changes at review time. Lines 27–38 define `M`, `b`, and `OMA.S_oeis_a086811.main`. The declaration quantifies over natural numbers $k,q$, with $k\ge2$, $q$ prime, and $k<q$. It asks jointly for an integer witness for the rational value $b(k,q)$ and $0\le b(k,q)$. The declaration still has a placeholder in this checkout. [Pinned source](https://github.com/tharunekam/open-math-agents/blob/997e250e2ff63427d0b364ed986f2ab40a5562c9/statements/oeis-a086811.lean#L27-L39)

## The exact published mathematics

Let $a_d(k)=[X^k]\Phi_d(X)$, let $M_k=k\prod_{p\le k}p$ with $p$ prime, and write $A(k)$ for the mean of $a_m(k)$ over positive integral $m$. Define $e_k=(\pi^2/6)A(k)$. Moree and Hommerson (2003), §8.3, Theorem 4, p. 29, state the following for every prime $q>k$. Their §4, p. 11 defines the usual monic cyclotomic polynomial and its coefficients. Here we use their result only at $k\ge2$. [Theorem 4](https://arxiv.org/pdf/math/0307352#page=29) · [Coefficient convention](https://arxiv.org/pdf/math/0307352#page=11)

$$
A(k)=\frac{3}{\pi^2\prod_{p\le k}(1+1/p)}
\sum_{d\mid M_k}\frac{a_d(k)+a_{dq}(k)}{d}.
$$

Consequently the precise change of normalization for the catalog is

$$
b(k,q)
= M_k\prod_{p\le k}(1+1/p)\,e_k
=k\prod_{p\le k}(p+1)\,e_k
=f_k .
$$

The factor multiplying $e_k$ is strictly positive on the entire required range. This also shows independence of the choice of $q$. The source’s Table 11 separately gives $e_2=1/2$ and the corresponding scaled value $f_2=3$. [Table 11](https://arxiv.org/pdf/math/0307352#page=43)

Gong (2009) proves that $f_k$ is an integer and, for each positive integer $N$, that $N$ divides all sufficiently late $f_k$. Gallot, Moree and Hommerson’s journal paper (2011) states the product with the factors $p+1$ explicitly when recording Gong’s theorem. Neither integrality nor eventual divisibility bounds the sign. [Gong, J. Number Theory 129 (2009), 2924–2932](https://doi.org/10.1016/j.jnt.2009.04.008) · [2011 journal, remark after §10 P11, p. 204](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf#page=28)

## Lower bound and source discrepancies

- The 2011 journal article, §3, p. 184, distinguishes Möller’s proved rationality of $e_k$ from Conjecture 1, the pair $0\le e_k\le 1/2$ for $k\ge1$. It reports numerical verification through 100. Its §10, problem P5, lists the two-sided bound as open. In the same paper the counterexamples at indices 34, 35, 45, and 94 concern a different conjecture on alternating consecutive differences. [Table 2 and Conjecture 1](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf#page=8) · [P5](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf#page=28)
- The catalog inequality is equivalent to $e_k\ge0$ for $k\ge2$. Table 2 gives $e_1=0$, so the missing first index is automatic for the *mean sequence*. The catalog makes no upper-bound claim. The two-sided question alone would not establish the open status of its lower half. The OEIS comments independently identify the lower half as “an unproved conjecture due to H. Möller (1970) that no term of this sequence is negative.” The entry also still calls integrality conjectural despite listing Gong, so each attribution needs checking. The last revision date presented in the internal entry is 30 May 2026, not a date for a new mathematical assessment. [OEIS A086811 and revision stamp](https://oeis.org/A086811/internal)
- Sanna’s survey reports strict positivity for every $j\ge1$ and attributes it to Möller (1970). Its printed quantifiers contradict $e_1=0$. That conflict does not disprove the catalog’s restricted lower bound at $k\ge2$. The survey provides no separate proof for that restriction, and the primary paper that rederives the mean formula explicitly identifies rationality as Möller’s theorem. No later primary proof or counterexample for the unrestricted lower bound was located in this review. [Survey, §9, p. 14](https://arxiv.org/pdf/2111.04034#page=16) · [Mean and rationality, 2011, pp. 183–184](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf#page=8)
- Springer provides Möller’s bibliographic record and a subscription preview. I did not obtain a legible copy of the 1970 German article through the Göttingen scan or publisher, so the allocation of results within that article is supported here by the independently derived 2003 and 2011 primary papers. [Möller (1970), Math. Ann. 188, 26–38](https://link.springer.com/article/10.1007/BF01435412)

## Definitions needed for a formal transfer

1. Identify the coefficients of the integral monic polynomial with `(Polynomial.cyclotomic d ℚ).coeff k` by coefficient extension. Identify the positive divisors of $M_k$ with `(M k).divisors`, the primorial with the inclusive prime product, and the paper’s integer and real scalars with the rational factor embedded in the reals.
2. The 2003 Theorem 4 already quantifies over every prime $q>k$. For a published-version derivation, the 2011 Theorem 4 uses modified coefficients $a_d^{+}(k),a_d^{-}(k)$. Definition 1 gives the sign exception at $d=1$. For $k\ge2$, the ordinary and modified positive-order coefficients at $d=1$ both vanish. The modified reciprocal at $d=1$ comes from $1/(1-X)$ and has coefficient 1. It matches $[X^k]\Phi_q=1$ throughout $k<q$, including $k=q-1$. For $d>1$ the ordinary positive-order coefficient is $a_d^+(k)$. Lemma 1 identifies $a_{dq}^+(k)=a_d^-(k)$. Its printed auxiliary-prime assumption can be satisfied by choosing any prime larger than $q$ since $d\mid M_k$ has all prime factors at most $k$. [Definition 1 and Lemma 1, p. 179](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf#page=3) · [Theorem 4, p. 192](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf#page=16)
3. The finite normalization above transfers Gong’s integer result to the literal rational witness and transfers the inequality in both directions by positivity of the multiplier. The outstanding mathematical input is the uniform inequality $e_k\ge0$ for every $k\ge2$, or an equivalent proof for the weighted sum. Finite checks and the subresult on integrality leave that question unresolved.

This was a source comparison. No proof code was developed or compiled and no remote research state was changed.
