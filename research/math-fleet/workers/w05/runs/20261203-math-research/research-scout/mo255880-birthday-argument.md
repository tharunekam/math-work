# Finite-sum proof for the registered birthday inequality

**Retired formalization.** This is a paper argument or review of a known result. Existing proof submissions are [PR 179961](https://github.com/lefttosolve2/open-math-agents/pull/179961) and [PR 129036](https://github.com/lefttosolve2/open-math-agents/pull/129036). No Lean submission resulted from this work.

Let $p_i\ge0$ be a finite probability vector, and let $\sigma=\sqrt{\sum_i p_i^2}=2^{-k/2}$. Then $0<\sigma\le1$ and every $p_i\le\sigma$. Let $Q_n$ be the probability that $n$ independent draws from this vector are distinct. The registered finite sum is $Q_{M+m}$.

Fix $n\ge1$ and a label $i$. Let $A_i$ be the probability that the $n$ draws are distinct and omit $i$, and $B_i$ the probability that they are distinct and include $i$. Let $C_i$ be the probability that $n-1$ draws are distinct and omit $i$. Forgetting the last draw gives $A_i\le C_i$. On the event counted by $B_i$, the sole occurrence of $i$ may be in any of $n$ positions. Deleting that occurrence gives $B_i=n p_i C_i$. Hence

$$
n p_i Q_n = n p_i(A_i+B_i)
\le (1+n p_i)B_i
\le (1+n\sigma)B_i.
$$

If the first $n$ draws are distinct and the last repeats a previously drawn label $i$, the probability for that label is $p_iB_i$. These events are disjoint. Multiply the preceding inequality by $p_i$ and sum to obtain

$$
n\sigma^2 Q_n
\le (1+n\sigma)\sum_i p_i B_i
= (1+n\sigma)(Q_n-Q_{n+1}).
$$

Whenever $n\sigma\ge1$, one has $n\sigma^2\ge(\sigma/2)(1+n\sigma)$, so $Q_{n+1}\le(1-\sigma/2)Q_n$. The hypothesis $M\ge2^{k/2}=1/\sigma$ allows $m$ iterations, starting at $M$. Using $Q_M\le1$ and $1-x\le e^{-x}$ gives

$$
Q_{M+m}\le(1-\sigma/2)^m\le\exp(-m\sigma/2).
$$

This is a proof of a known theorem selected as a possible formalization. The two index operations needed for a direct finite-sum development are deletion of the unique occurrence of a label and truncation of the final sample. The equations hold even when $Q_n=0$, since the argument never divides by $Q_n$. This formalization effort was retired after identifying existing proof submissions. [Exact registered statement and earlier references](https://lefttosolve.com/p/mo-255880) · [2016 MathOverflow answer](https://mathoverflow.net/a/257340)
