# One-point extensions of regular odd polygons and a restriction at sixteen points

Let Δ(X) denote the set of positive squared distances between distinct points of a finite set X in the Euclidean plane. No ordering of the distances is assumed.

## Extension lemma

Let m≥5 be odd, let h=(m−1)/2, and let V be the vertices of a regular m-gon with center O. If X contains V and |Δ(X)|≤h+1, then X is contained in V∪{O}.

**Proof.** Normalize the circumradius to one and identify the plane with the complex numbers, with O=0. Put ζ=exp(2πi/m), V={ζ^t}, and
$$
 C=\{c_j=2-\zeta^j-\zeta^{-j}:1\le j\le h\},\qquad T=C\cup\{0\}.
$$
The h numbers in C are strictly increasing with j because cosine is strictly decreasing on (0,π). They are exactly the nonzero squared chord lengths.

Suppose P is a point of X outside V∪{O}. All m squared distances from P to V are positive. At most h+1 are distinct, with h+1<m, so two coincide. Their perpendicular bisector is a reflection axis of V and contains O. Every reflection axis of a regular odd polygon passes through a vertex: for endpoints ζ^u,ζ^v, its angular direction modulo π is π(u+v)/m and one solves 2t≡u+v modulo odd m. A rotation preserving V therefore puts P on the real axis. Write P=r for a signed real r≠0. Its squared distances to V form
$$
 a+rT,\qquad a=(1-r)^2,
$$
since |r−ζ^t|²=(1−r)²+r(2−ζ^t−ζ^(−t)). The affine map is injective and gives h+1 values. The total budget therefore forces C⊆a+rT.

Let K=Q(ζ+ζ^(-1)) and L=Q(ζ). Every element of T is in K, by the recurrence for ζ^j+ζ^(−j). At least two distinct members of C exist since m≥5. Their distinct preimages under t↦a+rt are in T, so their difference quotient shows r∈K.

No c_j is a square in K. Write η=exp(πi/m)=−ζ^((m+1)/2), which is in L since m is odd. The nonzero element w=η^j−η^(−j) satisfies w²=−c_j. If u²=c_j for u∈K, then (w/u)²=−1, putting i in L. But Q(ζ,i)=Q(ζ_(4m)) since gcd(4,m)=1, and [Q(ζ_(4m)):Q]=φ(4m)=2φ(m)=2[L:Q]. This contradiction proves the nonsquare assertion.

There is also a direct norm proof for an odd prime m=p. The conjugates of c_j in K are precisely C since the embeddings correspond to multiplication by a nonzero residue modulo p up to sign. Thus
$$
 N_{K/\mathbb Q}(c_j)=\prod_{s=1}^{(p-1)/2}(1-\zeta^s)(1-\zeta^{-s})
 =\prod_{s=1}^{p-1}(1-\zeta^s)=\Phi_p(1)=p.
$$
A square in K has a rational square as its field norm.

Because a=(1−r)² is a K-square, it is not in C. Every member of C must therefore come from a+rC, and the cardinalities are equal, giving C=a+rC. The diameter of the nonconstant finite set C is multiplied by |r|, so r=1 or r=−1. For r=−1 we have a=4; the claimed equality would give ∑C=4h−∑C. Yet ∑C=m by ∑_(s=1)^(m−1)ζ^s=−1, and 4h−m=m−2. This is impossible. For r=1, P=1 is already in V. This proves the lemma. The center itself introduces at most one new distance.

## Consequence for a 16-point set

Suppose X consists of 16 points with no three collinear and |Δ(X)|≤7. For every distance color d∈Δ(X), form its graph on X by joining the pairs of squared distance d. The graph has vertex-cover number at least four.

Indeed, a cover of size at most three can be enlarged to three vertices. Removing those three leaves 13 general-position points with at most six squared distances. Erdős and Fishburn established the planar maxima 3,5,7,9,12 for exactly 1,2,3,4,5 distances. Hence the remaining 13 points have exactly six distances. Szöllősi and Östergård's Theorem 16 classifies the 13-point configurations with six distances. A regular dodecagon or regular hexagram with its center contains three collinear points. The remaining possibility is a regular 13-gon. The extension lemma with m=13 says a set containing it and having at most seven distances has at most 14 points, a contradiction.

The need for two vertex-disjoint edges of diameter follows even without this stronger result. After removing the endpoints of any one diameter edge, 14 points remain, and they must still realize the diameter. Otherwise they would have at most six distances. This would contradict the planar six-distance maximum 13, proved by Wei's Theorems 18 and 19, together with the smaller maxima.

The argument above is a restriction on a potential counterexample. It leaves the general question open.

## Sources

- P. Erdős and P. Fishburn, *Maximum planar sets that determine k distances*, Discrete Mathematics 160 (1996), 115–125, Theorem 1. https://doi.org/10.1016/0012-365X(95)00153-N
- Wei Xianglin, *A Proof of Erdős–Fishburn's Conjecture for g(6)=13*, Electronic Journal of Combinatorics 19(4) (2012), P38, Theorems 18–19. https://doi.org/10.37236/2917
- F. Szöllősi and P. R. J. Östergård, *Constructions of Maximum Few-Distance Sets in Euclidean Spaces*, Electronic Journal of Combinatorics 27(1) (2020), P1.23, Theorem 16. https://doi.org/10.37236/8565
