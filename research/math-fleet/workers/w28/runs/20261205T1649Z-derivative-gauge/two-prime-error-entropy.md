# Information in the signed error after deleting the largest two primes

Fix a reduced nonattained rational \(x=A/D\in(0,1)\), and let \(e_m=D\varphi(m)-Am\). The centres \(3/4\) and \(5/8\) are nonattained since any Euler ratio greater than \(1/2\) comes from odd support and has odd reduced denominator.

**Uniform two-prime multiplicity.** For arbitrary squarefree \(n\), integer \(E\), and unordered pairs of distinct primes \(p,q\le H\) coprime to \(n\), the equation \(e_{npq}=E\) has at most \(\exp(O(\log H/\log\log H))\) solutions, uniformly in \(n,E\). In particular there is no upper bound needed on the size of the core.

Put \(C=D\varphi(n)\) and reduce \(C/e_n=l/d\) with \(d>0\); nonattainment ensures \(e_n\ne0\). For a pair,
\[
 e_{npq}=e_n pq-C(p+q-1).
\]
Two different unordered pairs of equal value must have different prime sums; equal sums would give equal products and then equal unordered pairs. Their differences satisfy \(d\,\Delta(pq)=l\,\Delta(p+q)\), so \(d\le2H,\ |l|\le H^2\). For the entire fibre, \((dp-l)(dq-l)=d^2(E-C)/e_n+l^2\) is a single integer of absolute size \(O(H^4)\). It is nonzero since \(dp=l\) would give \(R_{np}=x\). Each signed divisor of this integer gives at most one ordered pair. The elementary divisor bound proves the assertion. When no two pairs collide the bound is immediate. For one removed prime, \(e_{np}=p e_n-C\) is injective given \(n\).

**A signed-numerator entropy inequality.** Suppose \(F_X'(x)=d_0\in(0,\infty)\). Put \(M=\prod_{p\le H}p^{B_p}\) and \(E_H=\{H(R_M-x)\in I\}\) for any fixed bounded interval \(I\) of positive length. Let \(v\ge u\) be the two largest selected prime exponents \(\log p/\log H\), with missing exponents set to zero. Then
\[
 \liminf_{H\to\infty}
 \left[\frac{\operatorname{Ent}(e_M\mid E_H)}{\log H}
       -\mathbb E\{\max(0,2v-1,v+2u-1)\mid E_H\}\right]\ \ge0.          \tag{1}
\]
Here entropy concerns the integer error itself, without recording the prime support.

Choose whether to delete zero, one or two largest primes so as to maximize the respective scores in (1), breaking ties by the smaller number. Record this choice, the dyads of the deleted primes, and the remaining core \(n\). Conditional on these labels and \(E_H\), a permissible tuple has weight proportional to \(\prod_{p\ {\rm deleted}}(p-1)^{-1}\). Call the sum of those weights \(W_n\), with the label understood. If the smallest deleted dyad is \([Q,2Q)\), every permissible \(n\) satisfies \(|R_n-x|\ll_I 1/Q\). Uniformly for \(2\le Q\le H\),
\[
 \sum_{\{|R_n-x|\ll_I1/Q,\ P^+(n)\le H\}}\frac{V(H)}{\varphi(n)}
       \ll_I 1/Q
\]
where the sum is over squarefree \(n\). Indeed the independent post-\(H\) tail moves the ratio by at most \(1/H\) with probability at least \(1/2\) for large \(H\); use the full local derivative upper bound, enlarged for small \(Q\). Thus the total fine-window mass for a given nonempty dyad label on the bad cores \(W_n<H^{-1-\epsilon}Q\) is \(O(H^{-1-\epsilon})\). Summing over \(O((\log H)^2)\) labels and dividing by \(\Pr(E_H)\sim d_0|I|/H\) makes this negligible. This argument includes the score-dependent choice of deleted tuple, which may further restrict the permissible primes.

On the remaining cores, the maximum conditional probability of a single integer error is at most \(H^{o(1)}\prod_{p\ {\rm deleted}}(p-1)^{-1}/W_n\), using dyadic upper weights and the multiplicity bound. Consequently the conditional entropy divided by \(\log H\) is at least the selected score minus \(\epsilon+o(1)\). At zero deletions use nonnegativity. Conditioning on labels and the core only decreases entropy. Let \(\epsilon\downarrow0\) to obtain (1).

The [mixed largest-prime transitions](mixed-prime-ladder.md) yield an explicit consequence. Write \(a=30/43,\ c=15/28\). The first single transition \(v\in(a,1)\) gives expected gain \(G_s=a(1-a)\) and first relative scale expectation \(R_s=(1-a^2)/2\). The disjoint first pair \(c<v<a,\ 1/2<u<v\) gives
\[
 G_p=\int_c^a\!\int_{1/2}^v(v+2u-1)\frac{du\,dv}{v}
    =a^2-c^2-\tfrac32(a-c)+\tfrac14\log(a/c).
\]
After a first single transition, if the next transition is single or paired, its highest relative exponent \(v'>1/2\) identifies the actual second highest exponent \(u=vv'\). The increase over the one-prime score is \(v(2v'-1)\). On a relative paired transition its mean factor is
\[
 G_{p,1}=\int_c^a\!\int_{1/2}^v(2v-1)\frac{du\,dv}{v}
        =a^2-c^2-2(a-c)+\tfrac12\log(a/c).
\]
These disjoint first and second transition choices, bounded continuous minorants and compact exhaustion give from (1)
\[
   \liminf\frac{\operatorname{Ent}(e_M\mid E_H)}{\log H}
     \ \ge G_s+G_p+R_s(G_s+G_{p,1})=0.2899422135580\ldots .
\]
This does not give an upper bound on the entropy of a rational numerator in a thin window.
