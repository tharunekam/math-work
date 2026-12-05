# Polynomially many terminal vertices forced by a nearly flat projective comparison and a long translation

Let n range over odd principal levels, let F,P be the diameter-D and diameter-(D−1) spheres of Q=SL₂(ℤ/n)/{±I}, and put α=((3+√13)/2)^(1/4), φ=(1+√5)/2. The following concerns the original registered marking. Suppose every connected right predecessor component on F and P has at least as many lower vertices as high vertices (isolated lower vertices count separately). A full projective right predecessor matching is sufficient. So is the entirely local condition that each right terminal component has at most twelve high vertices, for all sufficiently large n, by the finite contour theorem.

If the final signed sphere in G is larger than the preceding signed sphere, then

    |F| ≥ n^(log(φ)/(2 log(α)) − o(1)).

The exponent is approximately 0.8055. More precisely the conclusion holds for the number of high vertices in the connected component of the two-sided top layers containing t^(D−1), with high-to-high and high-to-low edges from either side and no low-to-low edges. Thus either a terminal right component has negative surplus, or a purported small signed reversal at an otherwise decreasing projective endpoint requires polynomially many linked high vertices. No numerical assumption on the number of small right components is made.

## The two exceptional signs

A larger signed diameter already forces strong signed descent. For coincident diameters, the two-spike correction derived in actual-signed-terminal-reduction.md forces (i) projective surplus at most one and (ii) B=D−1, where B is the last exponent with positive translation sign delay. Thus p=t^k and p′=t^(−k) are genuine projective vertices in P, with k=D−1. By the component hypothesis every component has nonnegative surplus, so at most one point of P has no high RIGHT neighbor. If it exists, the marking automorphism ι=conjugation by diag(1,−1) fixes that point. Since ι exchanges p and p′, neither is isolated on the right.

We show that for a long interval of word radii this unique obstruction cannot be reached by any sequence of short left and right words from p. A signed-failure hypothesis is used only to produce p and the at-most-one obstruction.

## Arithmetic separation of the two patches

The classical congruence expansion bound gives k=O(log n). The established all-level rational translation lower bound in this run (geometry at commit 96df1c62688f8dc2a1282335403a59d66a4ae07c) gives k≥(2/log α)log n−O(1); signed and projective diameters differ by at most two. Below it is enough that 4r+O(1)<k. For each fixed ε>0 choose

    r = floor((1/(2 log α) − ε) log n).

The uniform integral word norm estimate ||W||≤C α^length(W) from the original modular marking applies also to any projective word by choosing a signed lift. All integer matrix entries of u T^(±k) v, with |u|≤r and |v|≤r+2, have magnitude at most C′(k+1)α^(2r+2)=o(n). Consequently equality of two such expressions in Q implies exact equality up to sign in the integral projective group. The matrices themselves are compared; no congruence of their more expensive expanded quotients is needed.

Let Γ=PSL₂ℤ=C₂*C₃ and use the Bass–Serre tree with the midpoint o of its base edge on the axis of t. The element t=ab, with a,b the free factors' standard generators, translates by two edges. Each marked letter has tree displacement at o at most two. Suppose two products u t^k v and u′ t^(±k) v′ are equal, with the short-word bounds above. Set h=u′⁻¹u. Then d(o,ho)≤4r and d(t^(±k)o,h t^k o)≤4r+8. The image under h of the oriented segment [o,t^k o] therefore shares the central segment of [o,t^(±k)o] of length at least 2k−8r−8, in the indicated orientation. This follows from the uniqueness of tree paths by trimming each end by the corresponding displacement bound. On an interior edge of an overlap of length at least six, h t h⁻¹ agrees with t or t⁻¹, respectively, since both move two edges in the determined direction. Edge stabilizers are trivial, so equality on that edge is equality of group elements. In Γ the centralizer of t is exactly ⟨t⟩, and t is not conjugate to t⁻¹: an integral determinant-one representing matrix fixing the unique rational cusp of t is upper triangular with diagonal entries both ±1 and thus commutes with t.

It follows that (1) the plus and minus patches are disjoint, and (2) equality inside the plus patch forces u and u′ to represent the same left coset of the subgroup ⟨t⟩ (elements u⟨t⟩). All constants allow r+O(1) variations. The two patches are exchanged by ι. Hence a globally unique, ι-fixed right-isolated P vertex is absent from both.

## Propagation and counting

Choose a high vertex one right step from p, writing it p v₀ with |v₀|=1. Let u be any marked word of length at most r, applied one letter at a time by LEFT multiplication (in reverse word-writing order). If the current high is x and the next letter is a, then ax has distance D or D−1. In the first case continue with ax. In the second case ax lies in the plus patch, is not the possible isolated P vertex, and has a right high neighbor ax b for a single marked b. Continue there. By induction the obtained endpoint is high and is u p v_u with |v_u|≤|u|+1. Every intermediate correction uses an edge in the same two-sided terminal component.

Choose representatives u for the cosets of ⟨t⟩ reached in the Γ ball of radius r. Their high endpoints are all distinct by the arithmetic separation lemma. The integral marked projective ball has size ≍φ^r (the standard modular normal form). Each coset intersects the ball in at most 4r+1 elements: ratios within it are t^j of length ≤2r, and the tree translation distance 2|j| gives |t^j|≥|j|. Thus that one actual component has at least c φ^r/(4r+1) high vertices. Letting ε decrease gives the exponent claimed. With only the elementary order bound and the integral ball size (no sharp rational translation result) one may use k≥(3/log φ)log n−O(1); the identical proof then gives every exponent below 3/4.

In particular if all right terminal components have at most twelve high vertices and the whole projective last sphere (or the indicated two-sided component) is smaller than n^β for some fixed β<log(φ)/(2 log(α)), then the actual signed terminal comparison holds at every sufficiently large such level. Independently the projective terminal comparison already follows from the component hypothesis. Neither a bound on the number of farthest vertices valid for every level nor a classification of large negative right components is assumed here.

## Positive normal forms improve the exponent to 0.86005

Take distinct left words in the positive free monoid on L=t and R=s t⁻¹ s. Alternate maximal positive runs of lengths K, sampled from Pr(K=j)=φ^{−j−1} for j≥1. For m runs, the explicit marked spelling uses one letter per positive L or R step and two rotations per R-run, hence length r=Σ(K+1)+O(1). Its free-product syllable length is exactly 2ΣK: with a=s and b=st, the positive generators L,R are a b, a b⁻¹, respectively, so the syllables never cancel. A partial suffix of the explicit marked spelling differs by at most two rotation letters from a positive suffix. Its Bass–Serre displacement is at most 2ΣK+O(1), and its Euclidean operator norm is at most a constant times that of the full word. The latter follows by writing the suffix positively up to endpoint rotations and observing that left multiplication by the nonnegative generators only adds rows; the Euclidean operator norm is monotone under entrywise comparison of nonnegative matrices. These estimates for suffixes suffice since the propagation builds the words by left multiplication.

The mean run cost is 3+φ⁻¹. The positive run Lyapunov estimate already certified in this run gives the typical log operator norm per unit marked cost μ≤0.260820635. The law of large numbers and the Lyapunov limit give exp((log φ−o(1))r) distinct words with marked cost within o(r) of r, log norm at most (μ+o(1))r, and tree displacement at most (s+o(1))r, where s=2(1−1/(3+φ⁻¹))=1.447213596…. For clarity, each ordered run list of a specified total cost r has probability exactly φ^(−r); a set of probability tending to one in the stated cost window must have exp((log φ−o(1))r) outcomes. Right multiplication by t^j identifies at most O(r) of them in one coset. The earlier integer enclosure source SHA-256 is a43395d899eb17d03843797291a24d549d679e14e07fc393b141769b44da28ff; its rigorous letter-exponent interval is [0.260800968,0.260820635].

For these chosen representatives and any allowed right correction (still bounded only by Cα^r), arithmetic separation now requires (μ+log α)r<(1−ε)log n. The left endpoint displacement bound in the tree comparison drops from 4r to (2s+o(1))r, while the right endpoint bound remains 4r+O(1). Hence the axis comparison needs k>(s+2+o(1))r. The allowable r/ log n is the smaller of 1/(μ+log α)≥1.78727355 and (2/log α)/(s+2)=1.94240572…. Marking reflection preserves Euclidean norms. On a=s and b=st it is the factor-preserving automorphism b↦b⁻¹, a↦a composed with conjugation by a, so tree displacements change by at most an absolute constant. Applying the previous separation argument to the chosen prefix/suffix family, including its reflection, yields

    |F| ≥ n^(log(φ)/(μ+log(α)) − o(1)) ≥ n^(0.86005716 − o(1)).

Even the elementary volume lower bound k≥(3/log φ)log n−O(1) suffices for this refinement: its tree threshold is (3/log φ)/(s+2)≈1.8085, still larger than 1.7873. Thus the improved exponent does not require the separate sharp rational lower bound for diameter.

## The same bound at every radius of the actual upper tail

For arbitrary d≥4, let F=L_d(Q), P=L_{d−1}(Q), and U_d={x:|x|≥d}. Suppose each right predecessor component of F and P has nonnegative surplus, and the signed comparison at this radius instead satisfies h_G(d)>h_G(d−1). Then

    |U_d| ≥ n^(0.86005716 − o(1)).

This applies to the whole descending side, including interior layers. The hypothesis on components already implies h_Q(d−1)≥h_Q(d). If h_Q(d−1)−h_Q(d)≥2 there cannot be a signed reversal by the two-spike formula. In the remaining case at most one P vertex lacks a right F neighbor. Also B≥d−1: a spike at d must come from B+1 or A+2. When A+2=d with B<d−1 we have B=A=d−2, and the spike B+1 at d−1 exactly offsets the one at d, inconsistent with a signed reversal.

Thus p=t^(d−1), p′=t^(−(d−1)) are delayed, and the same marking symmetry deals with the possible unique isolated low. Start from a right F neighbor of p. Left multiplying an element of U_d by one generator either stays in U_d or enters P; in the latter case the right correction returns to F⊂U_d. The very same representatives give distinct elements of U_d within one two-sided component accessible by these moves. If |U_d|≥|Q|/2 the lower bound is already immediate. Otherwise the projective ball of radius d−1 has at least |Q|/2≫n³ vertices (the principal SL₂ order formula and its Euler product are uniform). The integral modular ball bound therefore gives k=d−1≥(3/log φ)log n−O(1), while k=O(log n) follows from congruence expansion. These are precisely the upper and lower bounds used for the 0.86005716 exponent. In particular this version uses neither information on the location of the global mode nor an independent translation-distance lower bound.
