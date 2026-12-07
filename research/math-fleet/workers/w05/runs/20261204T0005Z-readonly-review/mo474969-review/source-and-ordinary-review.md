# MO 474969 source and mathematical review

**Finding.** The proposed Lean statement faithfully expresses Pablo Spiga’s factorial inequality. The proof in the W03 archive establishes it for every parameter triple in the question. This review covers source fidelity and ordinary mathematics. Catalog admission and official proof acceptance are separate outcomes.

## Source comparison

The question was posted on July 13, 2024. Its conditions on the integers are equivalent to $2\le p\le a_1$ and $0\le a_0\le p-1$. The proposed universal statement uses natural numbers and exactly those bounds. The natural-number domain covers every admissible integer, including zero for $a_0$. Both products run from 1 to $a_1$ inclusively, use the real factorial quotient $(a_0+bp)!/(a_0!\,b!)$, and give it the real exponent $\binom{a_1}{b}p^{-b}(1-1/p)^{a_1-b}$. The right side evaluates that quotient at $b=a_1$ and takes its $1/p$ power. The inequality is $\le$ in both. Lean’s natural subtraction agrees with ordinary subtraction since $p\ge2$ and $b\le a_1$ on the product. The author’s comment about $a_1=1$ falls outside the stated hypotheses. [Original question and author’s comment](https://mathoverflow.net/questions/474969/inequality-involving-factorials) · [Proposed statement, pinned archive](https://github.com/tharunekam/math-work/blob/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/proof/statements/mo-474969.lean).

## Review of the archived proof

Write $a=a_0$, $m=a_1$, $q=1/p$, and $F(k)=(a+pk)!/(a!\,k!)$.

1. In the consecutive block $a+pk+1,\ldots,a+pk+p$, the factor at one-based index $p-a$ is $p(k+1)$. Since $0\le a<p$, that index always exists. Cancelling $k+1$ from the factorial quotient gives
   $$F(k+1)/F(k)=p\prod_{\substack{1\le j\le p\\j\ne p-a}}(a+pk+j).$$
   Every remaining factor is positive and nondecreasing in $k$. For $a=0$ the removed factor is last, and for $a=p-1$ it is first. This matches the zero-based erasure at index $p-a-1$ in the code.
2. Set $g(k)=\log F(k)$. Then $g(0)=0$, and the increments $d(k)=g(k+1)-g(k)$ are nondecreasing by step 1. The proof obtains $m g(b)\le b g(m)$ for $0\le b\le m$. Indeed $g(b)\le b d(m)$ follows by summing the first $b$ increments for $b\le m$. Induction from $m=b$ to $m+1$ gives the claimed inequality by adding that bound to $m g(b)\le b g(m)$. The chord inequality is equality at both $b=0$ and $b=m$.
3. Put $w_b=\binom{m}{b}q^b(1-q)^{m-b}$. Each $w_b$ is nonnegative. The first-moment identity $\sum_{b=1}^m b w_b=mq$ follows from $b\binom{m}{b}=m\binom{m-1}{b-1}$ and the binomial theorem. The omitted $b=0$ term contributes zero to this moment. Multiply the chord inequalities by $w_b$, sum, and divide by $m>0$. This gives $\sum_{b=1}^m w_b\log F(b)\le q\log F(m)$. Positivity of every $F(b)$ makes exponentiation valid and gives the stated real-power inequality.

At the smallest admissible $p=m=2$, the inequality is equivalent to $F(1)^2\le F(2)$. For $a=0$ this is $4\le12$. For $a=1$ it is $36\le60$. The argument also covers arbitrary $a_0=p-1$ and $a_1=p$. The audit found no missing hypothesis, reversed inequality, or boundary counterexample. [Archived proof from stepFactor through OMA.solution](https://github.com/tharunekam/math-work/blob/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/proof/proofs/mo-474969.lean).

## Reviewed bytes

| Source | Bytes | SHA-256 |
| --- | ---: | --- |
| Proposed statement | 979 | 1baf643fad4c12a6c016aa0b14e56e11940be43a61c59263a03467b180b827ac |
| W03 proof | 8,265 | ba9fa537ce5e3b22962dbe714b6d5c6bfe72512a4bfdea3a09b3deba9f0465e8 |
