# Logarithmic Hausdorff gains below dimension one

Let μ be the Euler totient-ratio law and fix 0<s<1. Choose b=2/s, any integer R≥max(16,16b), and δ_s=1/(64R log R). Write

    L_s(x)=liminf_{h↓0} μ([x−h,x+h])/h^s,
    g_s(h)=h^s (log(1/h))^δ_s.

The set of interior points with L_s(x)>0 is σ-finite for Hausdorff g_s-measure, and the set with L_s(x)=∞ has Hausdorff g_s-measure zero. At s=1 the one-sided critical logarithmic gauge result gives the larger exponent 1. The gain δ_s here uses only the ordinary prime number theorem and Mertens' theorem. It need not be optimal.

## A quantitative neighborhood bound

Let r_d=φ(d)/d for squarefree d. Apart from a g_s-null set, every interior point belongs to some closed set D_n on which |x−r_d|≥d^(−b)/n for all squarefree d. Indeed the attained ratios are countable. The infinitely-often approximation intervals of radius d^(−b) have summable g_s cost since bs=2. Absorb the finitely many remaining exceptions into n.

For any fixed C and n we claim that

    μ({z: dist(z,D_n)≤C/H}) ≪_{s,n,C} (log H)^(−δ_s).

Under the independent Bernoulli model put D_P=∏_{p≤P}p^B_p, S_P=log D_P, and X=∏_p(1−1/p)^B_p. Form consecutive blocks (P,P^R] starting at P₀=log H and ending before the right endpoint exceeds H. There are N=floor(log_R(log H/log P₀)) such blocks. For every block, except on a set of probability O(P^(−R/2)), the full tail after P^R decreases the ratio by at most P^(−R/2), by Markov and ∑_{p>P^R}1/p²≪P^(−R). The union of bad-tail events has probability O(P₀^(−R/2)).

Suppose X lies within C/H of D_n and no bad-tail event occurs. On every block for which S_P≤4 log P, there must be a selected prime in (P,P^R]. Otherwise r_{D_P} would lie within P^(−R/2)+C/H of a point of D_n. This is strictly smaller than P^(−4b)/n≤D_P^(−b)/n for large H: R/2>4b and P^R≤H. Call a block allowed if S_P>4 log P or it contains a selected prime. Its definition uses no future coordinates.

## Decay of the probability that all blocks are allowed

Set Z=S_P/log P, e=1/(16R), and V(Z)=1+eZ. At the end of the block write Z'=S_(P^R)/(R log P). Independence and the weighted prime number theorem give E[Z' | past]≤Z/R+2 for large P. By Mertens the probability of an empty block is at least 1/(2R), independently of the past.

If Z≤4, an empty block is disallowed and V≥1. Hence

    E[V(Z') 1_allowed | past] ≤ V(Z)+2e−1/(2R) ≤ (1−e/2)V(Z).

If Z>4, then V(Z)−E[V(Z') | past]≥e[(1−1/R)Z−2]≥eZ/4≥(e/2)V(Z), giving the same contraction. Since E V(S_(P₀)/log P₀)=O(1), iteration gives a bound O((1−e/2)^N) for the probability all N blocks are allowed. This is O((log H/log log H)^(−1/(32R log R))) and hence O((log H)^(−δ_s)). The bad-tail union is smaller, proving the neighborhood estimate without imposing a condition on a random future multiplier.

## Hausdorff measure

On D_n fix M>0 and require μ([x−h,x+h])≥M h^s at all 0<h<1/k. At any sufficiently small common scale h=1/H, a maximal separated family has disjoint h-balls, all inside the h-neighborhood of D_n. Its enlarged balls cover the set. The neighborhood estimate bounds its total g_s cost by O_{s,n}(1/M), uniformly in k. The classes are Borel since μ is atomless; continuity from below over k preserves the bound. Taking M=1/j gives σ-finiteness on L_s>0. Taking all M→∞ gives nullity on L_s=∞. Finally take the countable union over n and add the previously removed g_s-null set.

This controls logarithmic refinements at each prescribed local power. It does not decide whether the CDF has a positive finite ordinary derivative.
