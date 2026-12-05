# Prescribing an initial row inside an unscaled B₃ set

Let P be any finite nonempty B₃ set of nonnegative integers, m=|P| and M=max P. Let T be any infinite B₃ set of nonnegative integers. For every real
\[
                  0<w<1/(4m^2+5m)
\]
there exists S⊂T∩(3M,∞) such that P∪S is B₃ and
\[
              \lim_{x\to\infty}\frac{|S\cap[0,x]|}{|T\cap[0,x]|}=w .
\]
In particular the new late terms are taken from the given sequence at their original numerical values. If t_j enumerates T and limsup t_j/j³=C<∞, the union starting with P has limsup a_j/j³≤C/w³. Thus arbitrarily prescribed finite B₃ initial data can be imposed inside every putative counterexample with a cubic loss O(m⁶), independent of M.

## Simultaneous circle constraints

Write ||z|| for distance to the nearest integer. Choose θ,v independently uniform on the circle ℝ/ℤ. Provisionally select t∈T∩(3M,∞) when ||θt−v||≤w/2. Impose three families of strict separation constraints:
\[
\begin{aligned}
 \|\theta(p-p')\|&>2w &&(p,p'\in P,\ p<p'),\\
 \|v-\theta p\|&>5w/2 &&(p\in P),\\
 \|2v-\theta(p+p')\|&>2w &&(p,p'\in P,\ p\le p').
\end{aligned}
\]
For each nonzero difference p−p', θ(p−p') is uniform. Each expression in the other families is uniform by integration over v. The probability that any constraint fails is at most
\[
       4w\binom m2+5wm+4w\binom{m+1}{2}=(4m^2+5m)w<1.
\]
Thus the jointly good parameter pairs have positive measure.

Consider an equality between two unordered triples of the proposed union. An all-old triple cannot meet a mixed triple, since the latter contains a term exceeding 3M. Two-tail versus two-tail equality with different old points contradicts the first constraint, since each tail pair lies within w of 2v after applying θ. Three-tail versus two-tail equality contradicts the second constraint, by subtracting the two tail sums and bounding their combined error by 5w/2. Three-tail versus one-tail equality contradicts the third constraint since the projected residual must be within 2w of 2v. Three-tail equalities on both sides and harmless cases with identical old entries are already handled by B₃ or Sidon within T.

The remaining collision types cost finitely many deletions. Write h=binom(m+1,2). One-tail versus one-tail equality with unequal old-pair sums would force one of at most binom(h,2) positive ordinary differences in T. Every such difference has at most one pair of endpoints by Sidon. Remove both endpoints when present. One-tail versus two-tail equality requires y+z−x=p+q−u for p,q,u∈P. Because x,y,z>3M and p+q−u≤2M, x cannot equal y or z. An uncancelled signed triple in T with fixed value has at most one representation with its positive pair unordered: comparing two gives {y,z,x'}={y',z',x} by B₃, forcing x=x' and then the same positive pair. Remove the ≤3 vertices for each of at most hm fixed targets. This costs at most
\[
                        E_m=2\binom h2+3hm
\]
deletions altogether. All remaining triple sums in P∪S are unique.

## Retaining the stated frequency

For distinct integers t,u, the pair (θt−v,θu−v) is uniform on the product torus. For example, the corresponding nonzero integer determinant u−t makes this map a surjective continuous group endomorphism, preserving Haar probability. Equivalently, its joint Fourier coefficient at (k,l) vanishes unless kt+lu=k+l=0, which forces k=l=0.

Along the increasing enumeration of T∩(3M,∞), selection indicators are therefore pairwise independent with mean w. If X_j counts the first j selected candidates, then Var(X_j)=jw(1−w). Chebyshev and Borel–Cantelli along j=k² give X_{k²}/k²→w almost surely. Monotonicity and (k+1)²/k²→1 yield X_j/j→w for every j along almost every parameter pair. Intersect this full-measure event with the positive-measure good parameter set above. Finite removals, including the initial cutoff, preserve limiting relative density. If s_i is the ith survivor, its index in T is (1+o(1))i/w, proving the claimed growth comparison.

## Simultaneous finite-prefix estimate

Choose w=1/(2(4m²+5m)) and J₀=ceil(32/w). For any finite T, delete its initial elements up to 3M. If R of them were deleted, then binom(R+2,3)≤9M+1 by counting old triple sums, giving R³≤54M+6. On the remaining finite list, require X_j≥wj/2 for all j=2^k J₀ within the list. Chebyshev and the union bound show failure has probability at most
\[
                      \sum_{k\ge0}4/(w 2^k J₀)\le1/4.
\]
The circle-separation failure has probability at most 1/2. A parameter pair exists satisfying both requirements. Every prefix of length j≥J₀ then contains at least wj/4 provisionally selected integers, by using the preceding dyadic length. After the E_m further deletions, its i-th survivor is no later than the original T-index
\[
       R+\max\{J₀,\lceil4(i+E_m)/w\rceil\}
\]
whenever that index is available. This finite statement keeps all deadlines simultaneously and uses one pair of parameters for the entire row.

The theorem excludes a proposed obstruction based solely on the impossibility of adjoining particular finite configurations without rescaling. It does not decide whether a cubic-bounded infinite B₃ sequence exists.

## Higher-order analogue

The same distinction between low and high numbers of tail summands applies to every order h≥2. If P,T are B_h sets and |P|=m≥1, one can prescribe P as the initial row of P∪S for an actual subset S⊂T of any relative density w<1/(2h³ m^(h−1)).

Keep only tail values exceeding h max(P). Compare two h-term representations with k,l≥1 tail entries. Let a,b be their old-part sums. When k+l>h, exclude the circle condition
\[
           \|(k-l)v+\theta(a-b)\|\le(k+l)w/2
\]
unless k=l and a=b. In that exceptional case B_h in P already identifies the old multisets, and B_h in T identifies the remaining terms. For each of the at most h² choices of k,l there are at most m^(2h−k−l)≤m^(h−1) ordered old patterns. The expression in the norm is uniform as soon as k≠l or a≠b. The total bad measure is at most 2h³ m^(h−1)w. If the two h-term representations are equal in the integers, their projections would violate precisely this condition.

When k+l≤h, remove equal tail terms appearing on opposite sides. For each fixed old pattern and each possible number of cancellations there is at most one residual signed tail representation of the fixed old-sum difference, with positive and negative multisets disjoint. Indeed, two such representations give equality of two positive multisets of cardinality at most k+l≤h after cross-multiplication of signs. Pad to h terms and apply B_h. Uniqueness of the positive and negative parts of a reduced integer multiplicity vector then identifies the two signed labels. Remove the finitely many vertices of all nonempty residual representations. An empty residual leaves equality within P and the already-cancelled common tail, which was harmless. The circle sampling argument is unchanged.
