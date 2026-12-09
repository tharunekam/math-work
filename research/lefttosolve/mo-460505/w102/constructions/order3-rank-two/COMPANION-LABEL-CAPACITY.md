# Simultaneous affine-companion label capacity excludes the 3+2+2+1 pattern

Scope: regular ternary translation geometry (2187,3,27), residual Jordan type (3,3,1), q=0 and U=8 in AFFINE-COMPANION-PLANE-ORBITS.md. This does not settle the unrestricted MO 460505 statement. We use the earlier NO-TWO-DISTINCT-LABEL-TRIPLE-PACKS.md at 14cf1df3d0d42fc4b2563c63f81c3977e622d634, which leaves multiplicity partitions 3+2+2+1 and 2+2+2+2.

**Theorem.** The first of those partitions is impossible. In the second, the signed leading-label count matrix belongs to exactly 32 possibilities in the normalized square chart under the necessary constraints below. Each of those count matrices has a unique decomposition into unordered triples of distinct labels at each stabilizer. These are necessary label patterns, not realizations.

## Simultaneous covers

Use the coordinates V=H+J+T from CHART-NORMAL-FORM.md, with g(h,j,t)=(h+iota(j),j+t,t), H=ker N, E=ker N^2 and F=im N^2. Identify J,T,F with F3^2 via iota. Let b=(0,0,1) in H. Since q=0, all four short directions in H have unique representatives b+iota(f_s), for four vectors f_s in F3^2. The four vectors are an affine cap: three distinct collinear vectors would yield three collinear projective short directions. The independent finite replay enumerates all 54 affine four-caps and checks that each is an affine image of the square (0,0),(1,0),(0,1),(1,1). An affine change of f_s is effected by a change of b and a common linear coordinate change on F,J,T, so the square is a valid normalization.

At U=8 all exterior point orbits of each g_i=g+i*b, i=0,1,2, are in the invariant stabilized nonvector planes, by the three exact orbit equations. For an invariant plane P at stabilizer s, the nine points of P/s project injectively into V/H, as established in DISTINCT-STABILIZER-CROSS-CORRELATION.md. Each g_i-invariant translation orbit supplies nine invariant translates, differing by H modulo s. Choose a g_0-invariant representative P. Its g_i-invariant translates P+x satisfy Nx+i*b in s, hence Nx=i*iota(f_s). Consequently the image of P+x in V/H is the image of P shifted in the J-coordinate by i*f_s. The nine translates cover the full inverse image of that nine-point image in V/H: each fiber contains the s-line in P, and translating it by H/s yields the nine disjoint s-lines of the fiber.

For each i the eight nine-point images therefore partition the 72 exterior points of V/H. Indeed every exterior g_i-point orbit generates a unique invariant plane, and no two distinct such planes may share any exterior point: its entire orbit would be shared and is a noncollinear geometric triangle. In the quotient V/H, g acts by (j,t)->(j+t,t); each nonzero leading label l in T has exactly three point-orbit slots j mod <l>. Each P contributes three distinct leading labels, since all eight quotients at U=8 have e=0 by the earlier result.

For a given signed nonzero l, exactly three occurrences of l exist across the eight planes. Write their slots for i=0 as c_1,c_2,c_3 in J/<l>. They are distinct. If the stabilizers are s_1,s_2,s_3, their slots for g_i are c_a+i*f_{s_a} mod <l>. All three slots must remain distinct for all i in F3. Two affine functions over F3 with different slopes coincide at some i. Thus the three f_{s_a} have equal image in J/<l>. Because the four f_s are an affine cap, at most two different stabilizers can occur for this label; if two occur then f_s-f_t lies in <l>.

## Signed and unsigned capacities

Let n_s(l) count the planes at stabilizer s whose three distinct leading labels include l. We obtain
- 0<=n_s(l)<=U_s and sum_s n_s(l)=3 for each of the eight signed nonzero l;
- sum_l n_s(l)=3 U_s;
- the nonzero entries in each signed column have support of size one, or size two with difference f_s-f_t parallel to l.

There is a further independent projective-direction capacity at a single stabilizer. The three pairs of a g-point orbit of label l inside the quotient V/s have directions in E/s with J-coordinate +/-l. The directions constitute one orbit of length three under g, because the three distinct pair directions of a Sidon set cannot be fixed under an order-three permutation. In E/s, for a fixed projective nonzero J-coordinate [l], normalize the J-coordinate to l. The remaining H/s-coordinate ranges over nine possibilities; g adds the image of iota(l), which is nonzero since s is outside F. Thus there are exactly three available direction orbits. All pair directions of different planes at the same stabilizer are disjoint by STABILIZED-PROJECTION.md, and each individual quotient is Sidon. Hence
    n_s(l)+n_s(-l)<=3.
This counts only pairs within point orbits, not all pairs of the Sidon set.

Finally, in the 3+2+2+1 pattern, each plane at the three smaller groups sees a triple pack at a different stabilizer. The earlier triple-pack theorem forces every such plane to have quotient class 1 or 2, hence to have an opposite pair among its distinct leading labels. The group of size three need not satisfy this extra condition.

## Exact finite census

Encode a vector (x,y) by x+3y in {0,...,8}, and use square stabilizers in order 0,1,3,4. By square symmetries the size-three group can be placed at the first vertex. Include all three positions of the singleton. The first verifier enumerates signed columns, prunes only impossible row sums, tests the unsigned capacity, and counts all decompositions into unordered multisets of three-label subsets. The second independently enumerates physical assignments of the three slots, deduplicates count vectors, joins opposite columns, and uses a precomputed map of all possible triple multisets. It also verifies the square classification.

| group sizes | signed column constraints | plus unsigned capacity | decomposable with required opposite pairs | total decompositions |
|---|---:|---:|---:|---:|
|3,2,2,1|48|0|0|0|
|3,2,1,2|46|16|0|0|
|3,1,2,2|46|16|0|0|
|2,2,2,2|80|32|32|32|

Both implementations executed and agreed in every cell. Every row counted in the third column is an assignment of signed label counts, not a geometric witness. The fourth row has 32 count patterns and 32 decompositions, so all retained count patterns have a unique unordered triple decomposition. The first three rows prove the stated exclusion.

## Receipts and limits

- companion-label-census.js: source commit 818efb905ffa52890b9c718abd7205feeb1c57d3; Git blob 99a27edffdd2476c340f26874a16f0b19667d46f.
- companion-label-replay.js: source commit ae5f174b2cf237dc0cee11827f6fb8165d0dc017; Git blob 3dd91f31215fc466475c0c3177a487fc08956bed.

Both exact standard-JavaScript implementations executed in the tool runtime, and the published source was read back byte-identically. Node.js can replay each file directly. Neither relies on floating-point approximation, an external solver or a random search. The next obstruction is to reconcile the remaining 32 patterns with simultaneous lifted quotient compatibility at all four stabilizers. No reserved Bose interval or W124 scope was touched. No Lean-kernel verdict, complete root proof or upstream submission is claimed.
