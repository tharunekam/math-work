# General-position Eisenstein sets on twenty-six and twenty-seven sites

Let K=Q(√−3) embedded in the complex plane. Every 26-site subset of K with no three collinear determines at least 13 positive Euclidean distances. Deleting one arbitrary site gives the same bound for 27 sites. This is a field- and cardinality-specific, computer-assisted result; it supplies neither a full solution nor a Lean proof of Erdős problem 1082(i).

The previously checked result through 25 sites and the eight-site five-distance W≥25 certificate are used as base cases. Write W for the number of unordered equal-distance pairs of rays at a pin, summed over all pins. The ramified-prime reduction in eisenstein-twenty-six-reduction.md forces a hypothetical counterexample into residue classes of sizes 9,9,8 with six within-class and six cross-class positive squared distances. The analysis in nine-subresidue-reduction.md splits either nine-class into three classes of three sites. It leaves one within- and five cross-subclass labels or two within- and four cross-subclass labels, and W≤21. In the first case the three triangles are equilateral and the exact argument in nine-equilateral-exclusion.md excludes them.

In the second case each triangle is genuinely isosceles. Each pin sees all four cross-subclass squared distances with multiplicities 2,2,1,1. Each nine-class has exactly 21 internal witnesses, leaving 51 of its 72 bisector-incidence slots to the seventeen exterior sites. All seventeen achieve all six first-level cross distances to that class. They lie on the boundary of the strictly convex intersection of the disks centered there with radius equal to the largest first-level cross distance. In particular the *other* nine-class is in convex position. Applying this to both nine-classes makes each convex.

The two nested squared distances are identical across the three isosceles triangles. By the elementary two-isogeny descent in isosceles-ratio-descent.md two genuine triangles cannot interchange the roles of base and leg while preserving both squared lengths. Hence all three in a nine-class are congruent. The remaining calculation rules out such a convex nine-class.

## Coordinates and congruent pairs

Write ordinary Cartesian coordinates for the next formulas. A K-similarity normalizes the first base endpoints to (−1,0),(1,0); its apex is (0,√h), where h=3r² with nonzero rational r, h≠3. Reflection or swapping the base endpoints makes r positive. Label all three triangles in the same direct orientation by their ordered base endpoints 0,1 and apex 2. The rotation taking any triangle to any other has nonzero real part, since its unit multiplier belongs to K and ±i do not.

For a pair, label its distinct cross squared distances U+V cₖ, V≠0 and U,V rational. Set the first two distinct cₖ to 0,1 by an affine normalization of the palette. The other two at most are rational variables. Let cᵢⱼ denote the indicated normalized cross label. Define

$$
S_j=c_{0j}-c_{1j},\qquad T_j=c_{0j}+c_{1j}-2c_{2j},\qquad
d=S_1-S_0,\quad t=T_1-T_0,\quad n=2T_2-T_0-T_1.
$$

Subtracting squared distance equations gives the j-th site of the second triangle in Cartesian coordinates as

$$
\left(\frac{V S_j}{4},\,\frac{V T_j+2h-2}{4\sqrt h}\right).
$$

Its base difference vector is (Vd/4,Vt/(4√h)). The displacement from its base midpoint to its apex equals √h/2 times that vector rotated by +90°. It follows that

$$
2S_2-S_0-S_1+t=0,\qquad h=n/d,\qquad
V^2(d^2 n+t^2d)=64n.
$$

Here d is nonzero from the relative-rotation observation. Denote d²n+t²d by Q. Subtracting the squared distances from (−1,0) to sites j and 0 gives VMⱼ=Lⱼ for j=1,2, where

$$
M_j=n(S_j^2-S_0^2)+d(T_j^2-T_0^2),\qquad
L_j=16n(c_{0j}-c_{00})-8n(S_j-S_0)-4(n-d)(T_j-T_0).
$$

Thus M₁L₂−M₂L₁ and both QLⱼ²−64nMⱼ² vanish, even if a coefficient is zero.

The program nine_isosceles_pairs.py enumerates 2006 restricted-growth 3×3 words with two to four actual colors, without a monochromatic row or column. It divides by transposition and simultaneous swapping of both base endpoints, then relabels colors by first occurrence. Simultaneous endpoint reversal can also be obtained by reflecting the full configuration, so it preserves the direct-orientation convention after relabeling. A monochromatic row or column would violate the six-target pattern 2,2,1,1.

After the first linear orientation relation, there are zero, one or two free variables. Dividing out factors of n,d,n−3d,Q and differences between distinct indicated colors only removes parameters already impossible for a genuine realization. In one variable, rational roots of the common polynomial gcd suffice; identically zero systems are retained in full. For two variables take the gcd of all nonzero equations and retain every irreducible factor as an unrestricted curve. Off that gcd locus two coprime linear combinations of the remaining polynomials give nonzero resultants in each coordinate. Their rational roots give every candidate, tested by exact reconstruction, including both rational signs of V. If all polynomials vanish the whole plane is retained; if the residual ideal contains a constant it contributes no points. No geometric assumption about the real or rational points of a retained curve is needed.

This retains 62 words. There are 69 positive-dimensional components or uncensored affine parameter spaces across them, plus one isolated admissible parameter in the zero-dimensional checks. The entire word is retained when it has even one unresolved component or admitted point. This overcount permits the next step to work entirely with discrete patterns without silently discarding parts of a curve.

## Joining three pairs

Fix the first pair AB in canonical form and use its colors as part of the common four-color labeling. For AC and BC, all permutations of the common colors and the ordering symmetries yield 2856 possible labeled arrays. Their complete combination is generated by nine_isosceles_glue.cpp. All three orientation conventions remain globally consistent, and canonicalizing AB can rename its two triangles, simultaneously reverse the base ordering after reflection, and permute the four shared colors. The other two words are allowed all possibilities. For every pin its six cross targets must have the four-color multiplicities 2,2,1,1. There are 88,409 ordered rooted triples meeting this condition. General position allows at most two apices equidistant from the two sites of any base. Applying this condition to all pairs of the labeled nine sites leaves 45,955 rooted candidates.

## Exact cubic constraints

Take the four cross labels to be U,U+Vz₁,U+Vz₂,U+Vz₃. The vector (z₁,z₂,z₃) has three distinct, nonzero rational entries; it is considered projectively. The symbols S,T,d,t,n above are homogeneous linear forms in this vector. For each pair, its linear orientation relation multiplied by all six quadratic monomials provides cubics. Equality of h across pairs gives n₁d₂−n₂d₁=0, multiplied by each coordinate to give cubics. Equality of their four-unit-squared base lengths gives

$$
n_1(d_1^2-d_2^2)+d_1(t_1^2-t_2^2)=0.
$$

Finally root the description at A, expressing B and C by their trilateration coordinates. When BC cells (i,j),(k,l) have equal labels, the corresponding values

$$
n_A(S_i^B-S_j^C)^2+d_A(T_i^B-T_j^C)^2
$$

are equal; here n_A,d_A come from the ordered AB pair. Repeat these constraints using each triangle as root.

The resulting integer cubics have ten coefficients. nine_isosceles_cubics.cpp calculates their row rank modulo 1009, a lower bound on their rational row rank. Full rank excludes a nonzero projective direction. In other cases it searches primitive, integral directions of height at most three with two of the four putative labels equal and checks all cubic evaluations over the integers. If k independent cubic monomial vectors from such exact zeros, as witnessed modulo 1009, meet an observed row rank 10−k, they span the full rational kernel. If a product of at most three label differences vanishes at every such direction, it can be turned into a homogeneous cubic by repeating a factor. The cubic functional then vanishes on the kernel but is nonzero at every four-distinct-label monomial vector, ruling out the pattern. A failed finite search for qualifying kernel directions only passes the pattern to the next stage.

Of the 45,955 candidates, 44,623 have full modular row rank. The additional rank-and-product test excludes 1200, leaving 132. nine_isosceles_final.py checks the last systems over Q with the affine normalization z₁=1,z₂=x,z₃=y. It uses the same necessary equations including the distance-difference relations for each root, and divides out only already forbidden factors. In 128 cases it obtains a unit ideal or nonzero constant immediately. In each remaining case the reduced basis is x+1,y−2. At this parameter both n and d of the first pair vanish. It would require the base to point in an orthogonal direction to the reference base, impossible in K. The exact reconstruction therefore returns zero admissible nine-site sets. This excludes the final branch.
