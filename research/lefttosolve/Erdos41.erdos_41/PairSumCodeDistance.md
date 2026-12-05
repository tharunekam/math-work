# Exact minimum distance of the B₃ pair-sum encoding at every cardinality

For every n≥2 the minimum symmetric-difference distance between the unordered pair-sum sets A+A and B+B of distinct n-element integer B₃ sets is **exactly 2(n−1)**. For n=1 the distance is 2. Pairs allow repetitions. When n≥2 is known, the optimal guaranteed unique-decoding radius is n−2 arbitrary insertions or deletions. A finite search decodes even when the vertices have either sign.

Write S=A+A, T=B+B, and k=|S∖T|=|T∖S|. To prove the lower bound assume k≤n−2. Call a pair site of A good if it belongs to T.

## A shared star aligns the two sets

For distinct a,b∈A let H_ab={x∈A:a+x,b+x∈T}. If a−b is a nonzero B-difference, write it u−v with u,v∈B. The exact readout of true pair-shift records forces H_ab⊂(u−a)+B. In particular, if both a and b belong to H_ab, the three observed sites 2b,a+b,2a form the unique progression at this true difference. They must be 2v,u+v,2u, so u=a, v=b and H_ab⊂B. More generally if |H_ab|(|H_ab|+1)/2−k>n then this translate must be the identity: the H_ab pair sites all belong to S and to 2(u−a)+T, and all but at most k belong to T. A nonzero shift of T overlaps T in at most n sites. See [PairSumRectangles.lean](PairSumRectangles.lean) and [PairSumShiftGap.lean](PairSumShiftGap.lean) for the kernel-checked readouts and bounds.

For n≥8 at least two A vertices a,b are each incident to at most one missing pair site. Indeed the sum of missing incidences is at most 2k≤2n−4; with at most one vertex of degree ≤1 it would be at least 2(n−1). Thus |H_ab|≥n−2. This exceeds the off-difference cap (2n+1)/3, so a−b is a true B-difference. Since (n−2)(n−1)/2−(n−2)>n, the translate is the identity. Hence A,B share at least n−2 original vertices.

## Common vertices and one replacement

Let C=A∩B with m=|C| and d=n−m. For each x∈A∖B at most one c∈C can have x+c∈T. If two such equalities give x=b₁+b₂−c=b₃+b₄−c', no positive summand equals its corresponding negative summand since x∉B. Equating b₁+b₂+c'=b₃+b₄+c and applying B₃ gives c=c'. Therefore the dm distinct sites x+c suffer at least d(m−1) deletions. For n≥8 the preceding m≥n−2 rules out d=2 by 2(n−3)>n−2. More generally m≥3 rules out d≥2 for every n≥5: with 2≤d≤n−3, the concave quantity d(n−d−1) is at least 2(n−3).

Now let d=1 with A=C∪{x}, B=C∪{y}, and δ=x−y≠0. Outside C+C the two sets have n pair sites each. Their intersection can contain at most one site of each of the following three types:

1. x+c_i=y+c_j for c_i,c_j∈C, unique by the nonzero-difference property of C.
2. 2x=y+c, which requires c=x+δ∈C.
3. 2y=x+c, which requires c=x−2δ∈C.

At most one type can occur. Types 1 and 2 together give x+c_j=(x+δ)+c_i, impossible by B₂ in A since x∉C. Types 1 and 3 are excluded analogously in B. Types 2 and 3 together give 3x=(x−2δ)+2(x+δ), contradicting B₃ in A. Thus k≥n−1 if d=1. This contradicts k≤n−2 and completes the proof for n≥8.

## Complete finite certificate for n=3,…,7

For a potential counterexample, finding |H_ab|≥3 in the correct absolute position suffices for n≥4 (at n=4 this leaves at most one replacement). At n=3 two shared vertices suffice. One can check the remaining sizes without an assumed bound on the integer coordinates. Index the n abstract vertices and enumerate every mask of at most n−2 missing unordered pair sites, including loops.

For each pair i≠j use a Boolean variable specifying whether the directed difference of its A values is a B-difference. Its sign does not matter. The following implications are necessary for any realization:

* If x,y∈H_ij with x≠y then the variables for {i,j} and {x,y} coincide: the four good crossed sums give a parallelogram in T, and it cannot have one true side and one off side.
* If 3|H_ij|>2n+1 the variable must be true by the off-difference cap.
* If the size of H_ij suffices for the shared-vertex contradiction above, and either both endpoints lie in H_ij or its triangular pair count minus k exceeds n, the variable must be false in a counterexample by the true-star alignment.

Compute the equivalence classes of the variables, reject inconsistent classes, and let e_max be the total sizes of all classes not ruled false. A final integer inequality is forced by convolution. Write g for the number of good A loops, N=n(n+1)/2, and r(z)=#{(a,b)∈A×B:a−b=z}. Then

    4(N−k)−2(g+n) ≤ Σ_z r(z)r(−z) ≤ Σ_z r(z)² = n²+2e ≤ n²+2e_max.

For the left inequality count ordered pair representations on both sides of each good pair-sum site: it supplies four ordered choices, minus at most two per doubled representation belonging to A or B. The middle inequality follows by Cauchy–Schwarz. For the equality, matching nonzero A and B differences have a unique directed representation on each side by B₂, and e counts matching positive differences. All tests depend only on the finite mask.

[verify_pair_sum_code_small_sizes.js](verify_pair_sum_code_small_sizes.js) enumerates exactly these masks. Its counts are independent of the actual coordinates:

| n | Missing masks tested | Surviving masks | Survivors missing a loop |
|---|---:|---:|---:|
| 3 | 7 | 3 | 0 |
| 4 | 56 | 15 | 0 |
| 5 | 576 | 0 | 0 |
| 6 | 7,547 | 0 | 0 |
| 7 | 122,438 | 0 | 0 |

For n=3,4 the same check after interchanging A,B shows all doubled sites of each set lie in the other pair-sum set. Consequently their minima and maxima coincide, by comparing the smallest and largest pair sites. This settles n=3 by the one-replacement result.

For n=4, assume only the extrema coincide, since any third shared vertex already suffices. Affinely normalize these to 0 and 1. Each of the four remaining vertices is a midpoint of a pair of distinct vertices in the other set. There are exactly 6⁴=1,296 choices of these midpoint relations. For any valid strictly ordered assignment its interior linear system is nonsingular: every closed set of interior dependencies would contain a smallest vertex equal to the average of two distinct members no smaller than itself. Thus each interior vertex has a path of dependencies to one of the fixed boundary values. The maximum principle applied to a homogeneous solution with zero boundary then gives zero throughout. The same executable solves the four-variable systems by integer determinants and tests the scaled integer coordinates. Of the 1,296 systems 1,295 are nonsingular, 132 have strictly ordered disjoint interiors, four yield two B₃ sets, and none of those four has k≤2.

For n=2 the smallest and largest pair sites determine the two original vertices, giving k≥1 for distinct sets. For equality at n=2 use {0,1} and {0,2}. For n≥3 take any (n−1)-element positive B₃ set C with distinct c,d and choose x so large that x and y=x−(d−c) both exceed 3 max C. Both C∪{x} and C∪{y} are B₃ because their triple sums first determine the number of new summands. They share x+c=y+d, and the one-replacement calculation excludes any other new common pair site, attaining k=n−1.

## Decoding on the full integer line

If an observed finite set U has |U△S|≤n−2, every original vertex a satisfies either 2a∈U or 2a=s+t−u for some three observed sites. In the latter case the loop 2a is absent. Let D consist of the other vertices b with a+b observed. At least two such neighbors remain, since at most n−2 of the n incident sites were deleted. Writing e=|D|, n−e deletions were already spent on the incident sites, leaving at most e−2 deletions. The e(e−1)/2 sums b+c of distinct vertices in D are pairwise distinct and disjoint from all incident sites by B₂, and their number exceeds e−2. Some b+c survives, giving 2a=(a+b)+(a+c)−(b+c).

Form the finite candidate list of all integer halves of observed sites and all integer halves of s+t−u over U. Among its n-element B₃ subsets, exactly one has pair-sum distance ≤n−2 from U by the distance theorem. This gives a finite decoder, with no efficiency claim. Conversely the two extremizers have a common pair-sum intersection at distance n−1 from each, so n−1 errors cannot guarantee uniqueness. The known-cardinality assumption matters: the adjacent codeword obtained simply by removing one vertex changes only n pair sites.

[verify_pair_sum_code_distance.js](verify_pair_sum_code_distance.js) additionally checks 586,591 realized comparisons of small B₃ sets, 17,737 one-vertex changes, sharp examples up to n=96, and 455 deletion patterns for the triangle decoder. The special small-size part of the distance proof is an exhaustive finite combinatorial calculation, and the main proof is a paper result; the unrestricted infinite Erdős 41 theorem remains open.
