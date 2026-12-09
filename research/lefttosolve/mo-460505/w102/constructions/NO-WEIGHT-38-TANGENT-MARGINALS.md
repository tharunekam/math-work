# No weight-38 four-dimensional section: tangent marginal obstruction

Scope: every hypothetical regular elementary-abelian translation witness at (v,k,m)=(2187,3,27). This is independent of the Bose catalogue and of extra symmetries. It is not the registered unrestricted existence theorem.

**Theorem.** Every four-dimensional vector section has weight at most 37. Thus the third generalized Hamming weight of the rank-seven ternary code of length 108 is at least 71.

## Hypotheses from the earlier section theorems

Assume a four-dimensional section U has weight 38. SMALL-SECTION-FULL-PACKING.md, SECANT-MATCHING.md and SATURATED-SOLID-EXTERIOR.md give exactly ten short directions O in U, fifteen crossing hosts meeting U in a two-dimensional vector subspace with two shorts, and 94 singleton hosts meeting U at one short. Every host meets U. Every projective plane of U meets O in one or four points; exactly ten are tangent, one at each point of O.

The thirteen five-dimensional vector spaces E containing U are indexed by the projective directions of V/U. They partition the projective points outside U. In each E, the affine chart E minus U consists of 81 points of F_3^4. Let M=W(E)-38 be the total weight of its exterior shorts, h the number of crossing hosts contained in E, and L the number of singleton hosts meeting E in dimension two. Their respective exterior intersections are affine planes of size 9 and affine lines of size 3. All other hosts have no exterior intersection in E. The nonshort directions each belong to exactly one host, while a short of weight w belongs to 1+3w hosts. Counting with multiplicity gives

    81+3M=9h+3L, or L=M+27-3h.

The earlier exterior theorem gives M<=9 and the sum of (w-1) over positive-weight exterior points is at most two. Indeed either a weight-three point occurs and every other weight is at most one, or at most two points have weight two and the rest have weight at most one. The positive support is an affine cap, with every pair difference outside O: otherwise that pair and the short direction at infinity would make a collinear triple.

## Exact tangent marginals

For s in O choose a nonzero linear functional a_s on U with kernel the unique tangent plane at s. Write L_s for the number of the L singleton lines parallel to s, and L_s(j) for the number of these lines in the affine hyperplane a_s(x)=j, j in F_3. Let M_s(j) be the total exterior weight in this hyperplane. Each crossing plane meets the hyperplane in exactly three points: its two-dimensional direction contains two shorts, so cannot be contained in the tangent kernel. Every singleton line not parallel to s meets it in exactly one point; a singleton line parallel to s either lies in it or is disjoint. The 27 points of the hyperplane, counted with host multiplicities, therefore satisfy

    27+3 M_s(j) = 3h + L-L_s + 3 L_s(j)
    M_s(j) = (M-L_s)/3 + L_s(j).

In particular L_s=M modulo three, and L_s >= M-3 min_j M_s(j). Sum over all ten tangent points (the singleton lines have directions in O, so sum L_s=L). With T=sum_s min_j M_s(j), obtain the necessary inequality

    10 M - 3T <= L = M+27-3h,
    h <= 9-3M+T.                         (1)

This uses exact affine marginal counts, not just the projected secant-pair bounds. It does not assume a particular assignment of singleton hosts.

## Exhaustive small weighted-cap census

For M from 0 through 9, enumerate every possible positive support of size k from max(1,M-2) to M (empty when M=0), giving each point positive integer weight and distributing at most two additional weight units. For k<=1 the score T is zero. For larger k it suffices to work with the explicit ten-cap

    1000 0100 0010 0001 0111 1011 1102 1120 1212 1221

in projective ternary coordinates. To see the normalization is exhaustive, choose four independent shorts as coordinate axes; the ten-cap must span, since a projective plane cap has at most four points. The first verifier exhausts all 24 normalized ten-caps and checks they form one signed-coordinate-permutation orbit of the displayed cap. It enumerates the 2880 invertible linear self-maps of this cap (images of the axes must be four signed cap vectors), and confirms that the orbit of the nonshort physical vector 0011 consists of all 60 nonshort nonzero physical vectors. By translating a support point to zero and mapping a second to 0011, every support of size >=2 has a normalized representative containing that pair. The score is unchanged by these operations, as tangent normals and their three affine bins are permuted.

The JS verifier recursively extends that pair by higher-index available points, retaining only nonshort pair differences and excluding every triple whose vector sum is zero. The latter is precisely affine collinearity of three distinct ternary points. At each support it checks the unweighted case, every choice of one extra weight unit, and every unordered choice with repetition of two extra units, subject to M<=9. It calculates T directly from the ten tangent forms. The independent C++ verifier instead fixes only zero, uses physical coordinate arithmetic, a bitset compatibility graph, and removes the third affine point of each selected pair. It does not use the pair transitivity to restrict the enumeration. Its full histograms, multiplied by (k-1)/60, agree exactly with the JS pair-normalized histograms: double counting a nonzero selected point justifies that ratio since all 60 possible second points have the same counts.

| M | max T over all permitted supports | upper bound on h from (1) |
|---:|---:|---:|
|0|0|9|
|1|0|6|
|2|0|3|
|3|2|2|
|4|4|1|
|5|6|0|
|6|9|0|
|7|10|-2|
|8|12|-3|
|9|13|-5|

The support sizes 2 through 9 give 1,44,690,4916,16897,27720,20384,6264 normalized-pair subsets; the independent fixed-zero subsets number 60,1320,13800,73740,202764,277200,174720,46980. All 21 weighted score histogram rows agree. The programs are exact finite exhaustive searches, not randomized sampling or a heuristic optimization.

## Global contradiction

In every exterior slice M<=6 (M>=7 would make h negative). The table gives 2h <= 3(6-M) for each allowed M. Every one of the fifteen crossing hosts projects onto a unique direction of V/U and hence is counted in exactly one h. Since the total weight is 108 and U has weight 38,

    sum_E h = 15,
    sum_E M = 70,
    30 = 2 sum_E h <= 3(13*6 - 70) = 24,

a contradiction. Thus weight 38 is impossible. The earlier bound was 38, so all four-dimensional sections have weight <=37. In the length-108 rank-seven code, the common kernel of three independent linear forms is a four-space; their union of supports consequently has size at least 108-37=71.

## Receipts

* ovoid-tangent-marginals.mjs, commit e65d7d264efff83ba5e6a33958cea2897b6ec7de, Git blob 201fe53bbaa2a3d45447993b36b42057f9c588f5. Executed main() returned all 21 histograms, 24 normalized caps, 2880 linear maps and orbit size 60; published bytes read back exactly.
* ovoid-tangent-independent.cpp, commit 61c5b359480bc060ac6aade476a473a0aec58f4e, Git blob 3e7e047428c264cf93d14ed9ebf2650b72af7928, SHA-256 23b8c2906006dd2fb2996b5d991a137959c2c4dfc3e1c5a3d61909f829e6e56f. Executed g++ -O3 -std=c++20 and executable, exit zero; all maxima confirmed, histograms agree with the first implementation. Published blob equals the locally executed source blob exactly.

No Lean-kernel verdict, unrestricted existence resolution, or upstream submission is asserted. No constructive reservation is changed.
