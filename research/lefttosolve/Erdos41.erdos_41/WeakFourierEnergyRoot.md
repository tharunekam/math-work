# Fourth and sixth energies of six-distinct weak B₃ sets

Let $A\subset\mathbb Z$ be finite, $n=|A|$, with no two triples of six distinct elements having the same sum ($B_3^*$). Put
\[
 E_j(A)=\int_0^1\left|\sum_{a\in A} e^{2\pi iat}\right|^{2j}\,dt .
\]
Write $r(s)$ for the number of distinct unordered two-element subsets with sum $s$. Take as classes all symmetric pair families of common sum $s$ with $r(s)\ge5$ and all translated pair families of a common positive gap $h$ with at least 16 edges. Let $m_C$ count the pairs in class $C$, and $p_C=2m_C/n$. Then
\[
 \frac{E_2(A)}{n^2}=2+\sum_C p_C^2+O(1/n),\qquad
 \frac{E_3(A)}{n^3}=6+9\sum_C p_C^2+O(1/n).
\]
In particular the two sharp asymptotic upper constants are $3$ and $15$, respectively, and the two normalized moments satisfy $E_3/n^3=9E_2/n^2-12+O(1/n)$. All error constants are absolute. These are unweighted asymptotic estimates. The finite weak set $\{0,\ldots,5\}$ already gives $E_2=146$ and $E_3=4332$; six distinct integers from that set cannot split equally since their total is odd.

## A common matching for the two kinds of classes

The translated pair supports are disjoint for different rich gaps, and within each such class every pair is disjoint from the others. Also $2h$ is not an old gap when $h$ is rich. These facts and $\sum_{s:r(s)\ge3}r(s)\le9n/2$ were proved in [SharpWeakRestrictedTripleSupport.md](SharpWeakRestrictedTripleSupport.md).

Two different rich symmetric classes cannot share an endpoint $x$. If its two partners are $b,c$, choose a further pair $P$ of the first sum avoiding $b,c$, and a pair $Q$ of the second avoiding $b,c$ and both members of $P$. This is possible since each sum has at least five disjoint pairs. The equality $\sum P+c=\sum Q+b$ uses six distinct vertices.

If a rich gap class and rich symmetric class share $x$, their partners must agree. Write $y=x+h$ for the gap partner (using the signed orientation at $x$), and $b=s-x$ for the symmetric partner. If $b\ne y$, choose a different symmetric pair $\{u,v\}$ avoiding $y$; it already avoids $x,b$. Choose another gap edge $z,z+h$ avoiding all five of $x,y,b,u,v$. Then
\[
                       u+v+(z+h)=y+z+b
\]
uses six distinct vertices. It follows that all the distinct pairs appearing anywhere among these classes form a single matching when a common pair is counted once. Call each such pair an arm. A symmetric and a translated class have at most one arm in common, since an unordered integer pair is determined by its sum and its unsigned gap. Every arm belongs to at most two classes, one of each kind. Thus, writing $k\le n/2$ for the number of arms,
\[
     \sum_Cm_C\le2k\le n,\qquad
     \sum_C\binom{m_C}2\le\binom{k}2 .
\]

## Proper and diagonal pair relations

Let $K_4$ count unordered nontrivial pair identities on four different vertices, and $K_3$ the corresponding identities with a diagonal on one side. Each pair of arms of a symmetric class yields one proper relation; two arms of a translated class do too. None of these relations is counted twice. For different classes of the same kind the vertex pools are disjoint. If a relation came from a class of each kind, all four vertices would belong to their intersection, contrary to the single-arm intersection bound. Hence
\[
       0\le K_4-\sum_C\binom{m_C}2\le\tfrac{77}{4}n .
\]
For the upper bound, relations of pair-sum multiplicity at least five already belong to symmetric classes. Sums of multiplicity three or four contribute at most $\frac32\sum_{s:r(s)\ge3}r(s)\le27n/4$. For sums of multiplicity two the noncanonical pair exchange bound in [WeakTripleTwinStability.md](WeakTripleTwinStability.md) leaves at most $25n/2$ supports which are not a rectangle of a rich translated class. Finally
$K_3=\sum_{x\in A}r(2x)\le(13/2)n$, separating sums of multiplicity at most two from the nine-class incidence bound.

The exact identity $E_2=2n^2-n+8K_4+4K_3$ follows by permutations of the representing pairs.

## Disjoint triple collisions with a repetition

Equal ordered triples with the same underlying multiset contribute $6n^3-9n^2+4n$ to $E_3$. A nontrivial equal pair of unordered triples which share a value has a unique common occurrence, since two common entries force the multisets to coincide. Removing it leaves a proper or diagonal pair relation. Thus all these collisions contribute $72(n-2)K_4+(36n-60)K_3$, as counted in [SharpIntersectingFourierMoments.md](SharpIntersectingFourierMoments.md). The weak assumption permits disjoint collisions only when at least one triple has a repeated entry. Their number is $O(n^2)$, as follows.

For two repeated triples $2a+b=2c+d$ which differ, $a\ne c$. If $e(t)=|\{(x,y)\in A^2:x-y=t\}|$, the number of such ordered choices is at most $\sum_{t\ne0}e(t)e(2t)$. Whenever $e(2t)>0$, the gap $|t|$ cannot be rich, so $e(t)\le15$. Since doubling on $\mathbb Z$ is injective, the bound is $15n^2$.

For one repeated and one proper triple, write the former as $2a+b$. The proper triples representing this sum either have multiplicity at most four, or all share a center $x$; every centerless fiber has at most four representations, as proved in the restricted support note. The first case gives at most $4n^2$ unordered choices. In the second case of multiplicity above four, $s=2a+b-x$ has $r(s)\ge5$ and each allowed $(a,b,x)$ contributes at most $r(s)$ proper representations. At fixed $s$, the number of such triples of parameters is at most
\[
         \sum_{a\in A}e(2a-s)\le 17n .
\]
The zero argument occurs at most once, contributing $n$. Nonzero nonrich arguments contribute at most $15n$, and the sum over all signed rich arguments is at most $n$ by the disjointness of the rich translated matchings. The rich symmetric classes likewise have disjoint endpoints, so $\sum_{s:r(s)\ge5}r(s)\le n/2$. This bounds the second case by $17n^2/2$. Multiplying by a constant for orderings preserves $O(n^2)$.

Since $K_4=\frac12\sum_Cm_C^2+O(n)$ and $K_3=O(n)$, these estimates prove the stated expansions. From the arm matching bound $\sum_C m_C^2\le k^2+O(n)\le n^2/4+O(n)$. Sharpness follows from one growing symmetric or translated component of the integer $B_3^+$ examples in the companion note.

## Stability and an equivalent form of Erdős 41

One also has $\sum_Cp_C^2\le \max_C p_C+O(n^{-1/3})$, with maximum zero if there are no classes. To see this, split at $p_C=n^{-1/3}$. The smaller terms have total square mass at most $2n^{-1/3}$ because $\sum p_C\le2$. There are at most $2n^{1/3}$ larger classes, with at most two shared vertices per pair. The sum of their support sizes is at most $n+O(n^{2/3})$, by the union bound with pairwise intersection correction. Their square mass is therefore at most $\max_Cp_C\,(1+O(n^{-1/3}))$. In particular, approaching either sharp energy constant forces one class to cover $n-o(n)$ vertices.

An ordinary $B_3$ counterexample with positive lower cubic growth exists if and only if there exists an infinite six-distinct weak set $A\subset\mathbb N$ of positive lower cubic growth satisfying
\[
      \liminf_{N\to\infty}
        \frac{E_3(A\cap[0,N])}{|A\cap[0,N]|^3}
                     >\frac{21}{2}.
\]
The equivalent fourth-moment condition replaces this with $\liminf E_2/|A\cap[0,N]|^2>5/2$. More strongly the forward implication realizes limits $15$ and $3$. Given an ordinary candidate $B$, use the complete two-sheet set $\{4b,4b+1:b\in B\}$ from [WeakSupportGapRootEquivalence.md](WeakSupportGapRootEquivalence.md). Its gap-one matching covers all but at most one vertex of every large prefix. Both asymptotic expansions then attain their maxima.

Conversely a strict excess above the indicated threshold gives, in every sufficiently large rank prefix of $A$, a class covering at least $(1/2+\eta)n$ vertices for a fixed $\eta>0$. Classes rich in any prefix are also rich in the entire infinite set. The disjointness and mixed intersection bounds for the global classes still hold since any violation and the required richness have finite witnesses. Consecutive majority classes must be identical for large $n$: within the larger prefix their two covered vertex sets would otherwise overlap in more than two vertices. Thus a single class dominates all sufficiently large prefixes. A fixed sum in $\mathbb N$ has only finitely many pairs, so it is a fixed positive gap $h$. The low endpoints of its completed pairs have positive lower cubic growth. The ordinary $B_3$ extraction for a single fixed rich direction in the cited root-equivalence note now applies. The stricter thresholds cannot be weakened to non-strict thresholds in the step forcing one direction: the alternating two-gap construction of [the finite-palette endpoint example](WeakTwinFinitePalettes.md) has proportions passing from nearly zero to nearly one and back, crossing $1/2$ at arbitrarily large ranks. It gives lower limits $5/2$ and $21/2$ while neither gap has positive lower endpoint share. Using a lower-cubic ordinary base for that example is conditional on such a base existing.

The criterion retains the unrestricted positive-liminf question. It does not decide whether a witness of either kind exists.
