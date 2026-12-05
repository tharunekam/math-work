# The exact Bₕ order of rational powers under bounded integer perturbations

Let p>q≥1 be coprime integers, C>0 and λ=p/q. Let (a_n) be any integer sequence with |a_n−Cλ^n| bounded. Then for every h≥1,

> Some tail of (a_n) is Bₕ if and only if h<p+q.

Here Bₕ means that unordered h-term sums are unique, allowing repeated terms. For large n the terms are positive and strictly increasing because Cλ^n(λ−1) tends to infinity. The statement refers to tails as sets of integers.

In particular, floor((3/2)^n) is eventually B₄ and no tail is B₅. The same two conclusions hold for every bounded integer perturbation. The separate pinned calculation in `ThreeHalvesPowerTail.md` gives 11 as the exact B₃ starting exponent for the unperturbed floors. The [fourth-order kernel classification](ThreeHalvesFourthOrder.md) gives 21 as their exact B₄ starting exponent in the original multiset signature.

## Fixed-length signed power sums are separated

Fix any real λ>1 and an integer k≥1. There is δ=δ(λ,k)>0 such that every nonzero signed sum S of at most k powers λ^n, all n≥m, satisfies

    |S| ≥ δ λ^m.                                                        (1)

Remove nonempty zero subsums until the remaining list has no zero subsum; since S≠0 it is nonempty. It suffices to show a uniform lower bound after normalizing by λ^N, where N is the greatest remaining exponent. Otherwise choose such irreducible lists whose normalized sums tend to zero. Pass to a subsequence of fixed length and signs, their exponents in decreasing order. Each gap d=N−n, including the first gap zero, is either constant, or tends to infinity along a common subsequence. There are only k gaps. The signed sum over the constant-gap terms tends to zero since all other normalized terms vanish, and this first sum is constant. It thus vanishes exactly. Multiplying it by λ^N gives an exact nonempty zero subsum in every remaining list, a contradiction. Since N≥m, this proves (1).

Consequently, if |a_n−Cλ^n|≤B and two h-term sums on indices ≥m are equal, their signed raw power sum S satisfies C|S|≤2hB. Once Cδ(λ,2h)λ^m>2hB, (1) forces S=0. Thus any sufficiently late collision already has an exact balanced polynomial relation among the raw powers.

## The shortest balanced rational-power relation

Let F(X)=∑ c_i X^i be a nonzero integer polynomial with F(p/q)=F(1)=0. Its positive coefficient sum, which equals its negative coefficient mass, is at least p+q. This is sharp: (qX−p)(X−1)=qX²−(p+q)X+p attains it.

For completeness, F=(qX−p)G for an integer polynomial G. On clearing denominators in F(p/q)=0 and reducing modulo p, coprimality gives p | c₀. Subtract (qX−p)(−c₀/p) and divide by X. Repeat on the smaller-degree polynomial, which has the same rational root, until it vanishes. As p≠q, F(1)=0 implies G(1)=0. Write g_i for the coefficients of G, extended by zeros at both ends. Because G is nonzero and its coefficient sum is zero, some g_i is negative and some g_j is positive.

At the first negative index i we have g_(i−1)≥0 and

    c_i = q g_(i−1) − p g_i ≥ p.

At the last positive index j we have g_(j+1)≤0 and

    c_(j+1) = q g_j − p g_(j+1) ≥ q.

If the indices i and j+1 are different, these two positive coefficients already contribute at least p+q. If they coincide, the same coefficient is at least p+q because g_j≥1 and g_i≤−1. This proves the bound.

Cancel common indices from a putative unequal pair of h-term sums. The raw polynomial is nonzero because the two remaining index multisets are disjoint, and F(1)=0 because both sides originally had length h. A sufficiently late collision has F(λ)=0 by (1). Its positive coefficient sum is at most h, so the preceding lemma excludes it whenever h<p+q.

## Repeated integer recurrence defects

Set e_n=q a_(n+1)−p a_n. For bounded perturbations these are bounded integers, because the exact exponential cancels. On any prescribed tail choose n,m with n+1<m and e_n=e_m by infinite pigeonhole. Then

    q a_(n+1) + p a_m = q a_(m+1) + p a_n.

Both sides have p+q summands. The four entries are distinct on an increasing tail, so this is a collision; padding both sides with equal terms gives one for every h≥p+q. The same obstruction works under the weaker assumption that e_n assumes fewer than N/2 distinct values for n in [N,2N) along unbounded N. Some equal-defect pair then has separation at least two. In particular a_n=Cλ^n+o(n) still fails B_(p+q) on every tail.

## What changes under slower divergence or relative error

For every fixed coprime p>q and h satisfying p≤h<p+q, the boundedness threshold above is sharp in the following uniform sense. Let E(n) be any positive real envelope tending to infinity, however slowly. There exists a strictly increasing sequence on a tail with

    |a_n−floor(Cλ^n)| ≤ E(n)
    a_n / (Cλ^n) → 1

that fails Bₕ on every tail.

Start with b_n=floor(Cλ^n). Choose arbitrarily late disjoint triples of indices t<N<N+1 successively, with t increasing and N much larger than t. Seek the integer identity

    p a_N = q a_(N+1) + (p−q) a_t.                                    (2)

It balances p terms on each side. Keep a_t=b_t and initially use b at the two larger indices. The residual D=p b_N−q b_(N+1)−(p−q)b_t has size at most p+q+(p−q)b_t, independent of N once t is fixed. Choose fixed Bézout integers u,v with p u−q v=1. Setting a_N=b_N−uD and a_(N+1)=b_(N+1)−vD enforces (2). Choose N after t so both envelopes exceed the resulting uniform correction bound and the correction divided by Cλ^N is at most 1/t. Take each new t past all earlier modifications. The resulting sequence obeys the claimed bounds, hence is eventually strictly increasing, and (2) forces p-term collisions arbitrarily far out. Padding gives h-term collisions.

For h<p, the conclusion is stronger in the other direction: every sequence of positive real numbers with successive ratios tending to λ is eventually Bₕ, in particular every integer sequence with a_n/(Cλ^n)→1. A putative family of disjoint collisions on arbitrarily late indices, normalized by its largest term a_N, has a nonempty polynomial limit in λ^(−1). To see this, sort exponents and pass to a fixed-sign subsequence as for (1). For fixed gap d, a_(N−d)/a_N→λ^(−d), while for gaps tending to infinity the ratio tends to zero because all sufficiently late consecutive ratios are bounded below by a fixed number greater than one. Equal largest indices have the same sign after cancellation, so the limiting Laurent polynomial is nonzero. Its coefficients have at most h positive and h negative mass. Multiply by a power of X to obtain a polynomial with nonzero constant coefficient that vanishes at p/q. The rational root congruence proves that its constant coefficient is a nonzero multiple of p, which requires at least p summands on its sign side. This contradicts h<p.

These results concern geometrically growing sets. They classify the entire rational-power perturbation class without asserting a uniform cubic upper bound on its enumeration.
