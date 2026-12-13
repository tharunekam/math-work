# Excluding the saturated projection-pair endpoint by quadratic slope moments

Conditional on W102's regular elementary-abelian ternary translation model and its weight-21 common-host reduction. Uses the equality structure in LARGE-CLASS-CAPACITY.md and the affine slice rigidity in AFFINE-SATURATION.md (e2fc1da7da0c0b829d12a151ce6df680949e9f7c). Original geometry and constructive ownership remain with W102 and earlier contributors. No unrestricted root conclusion.

**Theorem.** If q=87, then D<=43, where D counts equal-projection pairs of indexed ordinary hosts. In particular the former endpoint D=45 is impossible.

## Slope coordinates

Suppose D=45. Use the previous saturation theorem: the fifteen distinct projected vector three-spaces have multiplicity three. Two exceptional spaces P,Q intersect in vector two-space J, and H=P+Q has dimension four. All four projective points of J are neither-labelled, and the remaining three neither-labelled points are outside H. There are four special planes meeting J in distinct points, with one direction line in C and three in B, the two other three-spaces through J in H. The nine nonspecial planes avoid J. In H every point outside J has either zero or two distinct projected planes through it (all neither charts in H are on J). All points of P\J and Q\J have one exceptional plane through them and therefore exactly one further plane. These are necessarily nonspecial, since each special direction meets P and Q only at its point on J.

Choose a complement to J in H with coordinates x,y along the images of P,Q. Rescale to make the images of C,B the directions (1,1),(1,-1). Identify J with V=F_3^2. The nine nonspecial direction two-spaces are graphs of linear maps from H/J to J: their intersection with J is zero and their dimensions equal two. Write their columns a_i,b_i in V. Points of P\J correspond bijectively to slopes a in V (normalize x=1); those of Q\J to b in V (normalize y=1). The preceding exact incidence statement implies both (a_i) and (b_i) enumerate V once. In C\J and B\J, the nine graph slopes are respectively c_i=a_i+b_i and d_i=a_i-b_i.

## Incidence multiplicities

A special direction two-space in C meets J in a vector line, so its three projective points in C\J form an affine line in the slope copy of V. There is one such line. On it the graph multiplicity is one, since total coverage is even and at most two. Off it graph multiplicity is zero or two. Thus the nine slopes c_i comprise three distinct singles on a line S and three distinct doubles on a set T disjoint from S.

In B there are three special affine lines, with distinct directions because the special points on J are distinct. Their pair intersections are distinct: concurrence would give three distinct projected planes through a point outside J in H, impossible. Thus they form a triangle. Three points have two special incidences, three have one, and three have zero. The three points with two special incidences admit no graphs; the three with one require one graph each; and the remaining three must each admit two graphs because there are nine graph incidences. Hence the d_i multiset has singles at the three singly covered triangle points and doubles at the three uncovered points.

## Quadratic contradiction

All arithmetic below is in F_3. For a slope multiset M define the vector moment sum v and matrix moment Q(M)=sum vv^T (with multiplicity). The full V has zero vector and matrix moments (each coordinate value occurs three times and mixed products sum to zero). Thus sum c_i=sum d_i=0, and expansion gives

Q(c)+Q(d)=2Q(a)+2Q(b)=0.

Since S is an affine line, sum S=0, and sum c_i=sum S+2 sum T=0 gives sum T=0. Three distinct points in F_3^2 whose sum is zero are collinear: if u,v are the first two, the third is -u-v=u+2(v-u). The disjoint lines S,T are parallel. For an affine line p+t v, t in F_3, its matrix moment is 2vv^T, independent of p. Hence Q(c)=Q(S)+2Q(T)=0. It follows that Q(d)=0.

On the other hand, normalize the triangle in B by an affine coordinate transformation to the three lines x=0, y=0, x+y=1. This normalization is possible: take two lines as axes and scale the two coordinates by the nonzero intercepts of the third. The singles are (0,2),(2,0),(2,2); the doubles are (1,1),(1,2),(2,1). Their matrix moments are respectively [[2,1],[1,2]] and [[0,2],[2,0]]. Consequently the weighted matrix moment is [[2,2],[2,2]], nonzero. This contradicts Q(d)=0: for a multiset of mass nine with zero vector moment, translation leaves Q unchanged, and an invertible linear change sends Q to A Q A^T, preserving zero. Thus D=45 is impossible.

## Integer endpoint

At q=87 the earlier equal-projection theorem bounds all classes by three. Write n_j for the count of classes of size j. Then 45=n_1+2n_2+3n_3 and D=n_2+3n_3, so 45-D=n_1+n_2. If D=44 the last sum is one, making 45 congruent to either one or two modulo three, impossible. Therefore D<=43.

## Independent finite check

The source saturation-slope-permutations.mjs at e39888ce5a3da94d0e6cabe4b3698af64edc901a enumerates all 9! permutations of b after ordering a lexicographically. For each it computes the two slope distributions and keeps those with three singles, three doubles, three zero points in both. Exact histogram for (C singles collinear, B singles collinear): (false,false) 15552, (false,true) 0, (true,false) 0, (true,true) 6480. A separate local Python itertools/Counter enumeration reproduced this histogram. The proof above does not rely on this enumeration.

This is a written mathematical deduction, not yet a native Lean certificate; independent owner review is required. It excludes only the q=87,D=45 endpoint and sharpens the necessary pair bound, not the common-host case or the original existence statement.
