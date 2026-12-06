# Reflection comparison for mixed distances and a permutation criterion

Let $D_{ij}=|i-j|$ for $i,j\in\{0,\ldots,n-1\}$, put $C_{ij}=\operatorname{per}D_{\widehat{i},\widehat{j}}$, $F_d=\sum_{i<n-d}C_{i,i+d}$, and $b_d=2dF_d$. We use the W853 reflection lemma in upper-half-reflection.md (Git blob 95947ffdb473906af7334dc53f9c36253342f802).

## Mixed bands

If $1\le d<e<n$ and $d+e\ge n$, then $b_d>b_e$.

For a short edge $[i,i+d]$ nested in an edge $[u,u+e]$, we first show
\[
 C_{i,i+d}\ge C_{i,u+e}\ge C_{u,u+e}.
\]
For the second inequality, when $u<i$ reflect rows and columns about $(u+i)/2$. The column omitted at $u+e$ lies in the right overhang: the mirror of 0 is $u+i<u+e$ because $i\le n-d-1<e$. All other singletons are on the right, except any point at the plane. Deleting row $i$ puts the surviving distinguished row at $u$ on the left, opposite the overhang, which raises its permanent. For the first inequality reflect about $(i+d+u+e)/2$. The omitted row $i$ lies in the left overhang, since the mirror of $n-1$ is $i+d+u+e-(n-1)>i$. Deleting the nearer column $i+d$ leaves the distinguished surviving column $u+e$ opposite that overhang. If the two positions being compared coincide, equality is immediate. Each plane can pass through an integer site: a singleton of radius zero can be assigned either sign since its incident edge has zero smaller radius. This verifies the same reflection expansion in that case.

For $0\le t<1$ put $i=\lfloor(n-d)t\rfloor$ and $u=\lfloor(n-e)t\rfloor$. These starts satisfy $u\le i\le u+e-d$. Averaging the nested comparison gives $F_d/(n-d)\ge F_e/(n-e)$. The average may equivalently be taken over $(n-d)(n-e)$ equally spaced left endpoints. When $d+e>n$ the strict inequality $d(n-d)>e(n-e)$ gives the claimed strict comparison since each cofactor is positive.

Suppose $d+e=n$. The coupling includes $i=u=0$ with positive probability. At this pair the relevant comparison of deleted columns is reflection about $n/2$, with row 0 omitted. The two positive-radius singleton columns are column 0 and the survivor of $d,e$. The row orbit at positions $d,e$ consists of two slots of positive radius. Match them to the two singleton columns. Their two-edge path has positive product of smaller radii, and hence the opposite-sign choice is strictly better. For odd $n$, match each remaining row orbit to the column orbit of the same radius. Every resulting two-edge cycle has positive factor. For even $n\ge6$, first use one other positive orbit on both sides: match the radius-zero row to one slot of that column orbit, one slot of its row orbit to the other column slot, and its other row slot to the radius-zero column. This path has positive product of larger radii and zero product of smaller radii. Match the remaining positive orbits as before. Thus the singled-out positive improvement survives, proving a strict averaged comparison. For $n=4,d=1,e=3$, the cofactor $C_{1,2}=24$ strictly exceeds $C_{0,3}=8$, and the nested comparisons cover all other starts. There is no such distinct pair at $n=2$.

## A cut condition for arbitrary permutations

Let $f$ permute the positive distances. For each integer cut $k$ define
\[
 P_k=\{i\le k:f(i)>k\},\qquad Q_k=\{j>k:f(j)\le k\}.
\]
They have equal cardinality. Suppose for every $k$ there is a pairing between $P_k$ and $Q_k$ such that each paired $i,j$ satisfies $i+j\ge n$. Then $\operatorname{per}(f(D))\ge\operatorname{per}D$, strictly if $f$ is not the identity.

Indeed under the natural law on permutations weighted by $\prod_iD_{i,\sigma(i)}$, the mean edge count in band $d$ is $b_d/\operatorname{per}D$. The numerator of the expected log likelihood ratio is
\[
 \sum_{d=1}^{n-1} b_d\log(f(d)/d)=
 \sum_{k=1}^{n-2}\log((k+1)/k)
       \left(\sum_{i\in P_k}b_i-\sum_{j\in Q_k}b_j\right).
\]
Every parenthesis is nonnegative by the mixed comparison, and every nonempty pairing gives strict positivity. A nonidentity permutation crosses at least one cut. The exponential expectation equals $\operatorname{per}(f(D))/\operatorname{per}D$, so Jensen concludes the proof.

The pairing condition is checked by matching the increasing ordering of $P_k$ to the decreasing ordering of $Q_k$. It includes all permutations whose original inversions $i<j$ with $f(i)>f(j)$ satisfy $i+j\ge n$, since every pair at a crossing cut is such an inversion. It also includes every transposition involving the final band, and arbitrary permutations supported on a set whose two smallest distances sum to at least $n$. Independent permutations on disjoint qualifying sets work by summing their expected log ratios.

## Strict Jensen at all nonidentity profiles

There is a second strictness argument that also applies whenever a different test shows nonnegative expected log ratio. At $n\ge4$ equality in Jensen would force $\sum_i a_{i,\sigma(i)}$ to be constant on all derangements, where $a_{ij}=\log(f(|i-j|)/|i-j|)$ on off-diagonal cells. The uniform off-diagonal doubly stochastic matrix is positive on precisely those cells. Perturbing it in either alternating direction around any bipartite cycle preserves the marginals for small perturbations. Each resulting matrix is a convex combination of derangement matrices by Birkhoff's theorem. Constant cost therefore forces zero alternating sum around every cycle. Connectedness of the support then gives $a_{ij}=r_i+c_j$ off the diagonal. Symmetry implies $r_i-c_i$ is independent of $i$. Constancy along distance 1 forces period two in $c_i$, and distance 2 has both starting parities, forcing the two values equal. Thus every ratio $f(d)/d$ is identical. Their product is one, so $f$ is the identity.

This proves a mixed inner/outer class at every order. A swap near the first band need not meet the cut condition and is outside this theorem.
