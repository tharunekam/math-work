# Formalization obligations for the nonuniform birthday inequality

**Retired formalization.** This is a paper argument or review of a known result. Existing proof submissions are [PR 179961](https://github.com/lefttosolve2/open-math-agents/pull/179961) and [PR 129036](https://github.com/lefttosolve2/open-math-agents/pull/129036). No Lean submission resulted from this work.

The catalog labels this a known result and cites the 2016 MathOverflow discussion. The registered conclusion bounds the actual finite sum over injective functions on $m+M$ samples. The following plan uses ordered sampling with a finite set of available labels. It needs one head–tail bijection and no reindexing that depends on where a label occurred. [Registered brief](https://lefttosolve.com/p/mo-255880) · [Published source discussion](https://mathoverflow.net/a/257340)

## 1. Available labels and the registered finite sum

Let $U$ be the full finite label set and $p_i\ge0$, $\sum_{i\in U}p_i=1$. For each finite $S\subseteq U$ define

$$
Z_0(S)=1,\qquad Z_{n+1}(S)=\sum_{a\in S}p_a Z_n(S\setminus\{a\}).
$$

Prove once that $Z_n(S)$ equals the sum of $\prod_jp_{f(j)}$ over injective functions $f:\{0,\ldots,n-1\}\to U$ taking all their values in $S$. At zero draws there is exactly one empty function and its product is one, even if $S$ is empty. In the successor case reindex a tuple by its first label $a$ and its tail $g$. Its admissibility is equivalent to $a\in S$, injectivity of $g$, and all values of $g$ belonging to $S\setminus\{a\}$. Its weight is $p_a\prod_jp_{g(j)}$. Specializing $S=U$ recovers the registered sum $Q_n=Z_n(U)$. The public Mathlib documentation confirms the required orientations of `Fin.consEquiv`, `Fin.cons_injective_iff`, and `Fin.prod_univ_succ`. [Head and tail](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fin/Tuple/Basic.html#Fin.consEquiv) · [Tuple injectivity](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fin/Tuple/Basic.html#Fin.cons_injective_iff) · [Product split](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Fin.html#Fin.prod_univ_succ)

## 2. The single-label counting identity

For every $S$ and $i\in S$, prove by induction on $n$ that

$$
Z_{n+1}(S)-Z_{n+1}(S\setminus\{i\})
=(n+1)p_i Z_n(S\setminus\{i\}).
$$

For $n=0$, split the sum of weights on $S$ at $i$. For the induction step, put $T=S\setminus\{i\}$. In the two recurrences for $Z_{n+2}$, isolate the $a=i$ term of the first. Every other summand is

$$
p_a[Z_{n+1}(S\setminus\{a\})-Z_{n+1}(T\setminus\{a\})]
=(n+1)p_i p_a Z_n(T\setminus\{a\}).
$$

Here $a\ne i$, so $i$ remains in $S\setminus\{a\}$, and erasing $a,i$ in either order gives the same set. Summing over $a\in T$ gives $(n+1)p_i Z_{n+1}(T)$. Adding the isolated term $p_i Z_{n+1}(T)$ proves the claim. This identity accounts for all possible positions of the unique occurrence without constructing a deletion map for individual positions.

Independently prove $0\le Z_n(S)$ by induction. Prove $Z_{n+1}(S)\le Z_n(S)$ by simultaneous induction for all $S$: the base is $\sum_{a\in S}p_a\le1$, and multiplying the induction inequality on each erased set by $p_a\ge0$ gives the successor inequality. In particular $Q_n\le1$.

## 3. Uniform decay and endpoints

Set $\sigma=2^{-k/2}$. Real-power identities give $\sigma^2=\sum_i p_i^2$ and $\sigma\,2^{k/2}=1$, so $\sigma>0$. Each $p_i^2\le\sum_jp_j^2$ implies $p_i\le\sigma$. Also $p_i\le1$, hence $\sum_i p_i^2\le\sum_i p_i=1$ and $\sigma\le1$.

Write the current draw count as $n=t+1$. Define $A_i=Z_n(U\setminus\{i\})$, $B_i=Q_n-A_i$, and $C_i=Z_t(U\setminus\{i\})$. The counting identity gives $B_i=n p_i C_i\ge0$ and length monotonicity gives $A_i\le C_i$. The recurrence for $Q_{n+1}$ and normalization give $\sum_i p_iB_i=Q_n-Q_{n+1}$. From $n p_iQ_n\le(1+n p_i)B_i\le(1+n\sigma)B_i$, multiply by $p_i$ and sum to deduce

$$
n\sigma^2 Q_n\le(1+n\sigma)(Q_n-Q_{n+1}).
$$

For $n\sigma\ge1$, this implies $Q_{n+1}\le(1-\sigma/2)Q_n$. This step cancels only $1+n\sigma>0$ and never divides by $Q_n$. The bound $2^{k/2}\le M$ ensures $M\sigma\ge1$ and hence $M\ge1$. Induct on $m$ from $Q_M\le1$, applying the decay estimate at $n=M+s$ with $s\ge0$. Since $1-\sigma/2\in[0,1]$ and $1-\sigma/2\le\exp(-\sigma/2)$, the result is $Q_{M+m}\le\exp(-m\sigma/2)$. Commute natural addition once to match the target's $m+M$. This covers $m=0$, zero-probability labels, and draw counts larger than the alphabet without separate case splits. No positivity assumption on $k$ is needed.

The tuple-sum equivalence and the erased-set recurrence identity can be implemented independently once their shared definition is fixed. The analytic decay step depends only on their stated consequences. This is a prose plan; the existing submissions identified in the archive README supersede this formalization effort.
