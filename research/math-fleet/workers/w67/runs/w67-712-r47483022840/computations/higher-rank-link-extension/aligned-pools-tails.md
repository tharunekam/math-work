# Reciprocal pool alignment with arbitrary singleton tails

Independent continuation of aligned-pools.md (31bed3296c45ba2b03abc110101abd81ee1bc359). All statements below are lower-bound construction results, not exact density evaluations. No new external certificate or finite marked/SDP upper bound is used.

## Setup and two-root outside-only tails

Use the same balanced type maps and disjoint groups as aligned-pools.md. Fix multiplicity a>=2, rank r>=2a, k>r, q=k-a-1, n-1=qH+c with 0<=c<q. For a group of h>=3 sources, reserve h-1 disjoint pools of L>=a types, each with H whole outside colours, under h-1<=c and (h-1)(L-1)<=q-c. The remaining outside type weights are unchanged. Clone population t is divisible by L. Row permutations assigning partners to pools preserve all single-repeat counts by the complete-choice argument. For two repeated roots i,j, let A,B be their chosen a-subsets of labels. At source i the partner j uses B; at j the partner i uses A. Write b=r-2a. The b singleton companions in this subsection all lie outside the group, in distinct colours.

Let W be the multiset of weights after removing two of the equal-sized pools from the common outside map; in the aligned case the second removed pool is an arbitrary other pool. Let E_b denote the elementary symmetric polynomial, with E_0=1 and E_b=0 beyond the list length.

If the reciprocal slots differ, exactly a types are blocked in each of two pools. The coefficient for the number of physical edges, after dividing by t^r, is

  C^2/L^(2a) * E_b(W + H repeated (2L-2a) times), where C=choose(L,a).

If the reciprocal slots agree, the forbidden union has size 2a-j where j=|A intersect B|. The other pool is free. For each j there are C*choose(a,j)*choose(L-a,a-j) ordered label choices (choose(L,a) choices of A, then j labels inside A and a-j outside). Thus the coefficient is exactly

  C/L^(2a) * sum_j choose(a,j)*choose(L-a,a-j) *
       E_b(W + H repeated (2L-2a+j) times).

Here j ranges max(0,2a-L)..a. Every weight is nonnegative. For fixed A,B the aligned weight multiset has j more H entries than the unaligned multiset, so the aligned count never decreases, for every b. For H>0, b>=1 and b <= |W|+2L-a, with all W positive, the gain is strict: take B=A and select a new H type together with b-1 other available types. If W includes zeros, replace |W| by its number of positive entries. With b=0 the gain is zero. This recovers the singleton formula of aligned-pools.md for b=1 and extends it to every feasible tail size. Maximizing the number of aligned pairs among the row permutations is therefore optimal for this outside-only class, with (h-1)floor(h/2) as in that note.

## Three-source groups: an inside singleton and arbitrary outside tail

Now let h=3 and fix repeated pair i,j with a vertices each, plus one physical vertex of the remaining group colour x, of label z. The outside tail has size b=r-2a-1. At either root, the other repeated source and x use distinct pools. If the reciprocal pair aligns, the other slots also align, so the two pools exclude A union B and {z}. If the reciprocal pair does not align, the two pools exclude A union {z} and B union {z} (possibly swapped).

For every A,B,z,

  |A union B|+1 <= |A union {z}|+|B union {z}|.

Indeed the union of the two right-hand sets contains A union B and their intersection contains z; sum their cardinalities by inclusion-exclusion. More generally the same inequality holds with any common set C replacing {z}, with |C| in place of 1. Thus for each fixed label tuple, alignment leaves at least as many outside types as the unaligned arrangement. The nonpool weights are unchanged. The coefficient of t^r for this class is exactly the sum, over A,B and z, of E_b of the available weights, divided by L^(2a+1). It is pointwise monotone under reciprocal alignment. Strict gains are possible, for example when A=B and a>=2 and enough positive outside types remain.

The two classes are disjoint and recover their repeated pair, inside singleton (if present), outside colours and chosen labels from the physical edge. Type transversality at every repeated root implies membership in the physical family of PhysicalMultiplicityLink. The full-fibre clique proof is unchanged: a mixed k-clique with a full repeated fibre of size s<=r-2 forces a (k-s)-clique in a (k-s-1)-type link; size >=r-1 gives a forbidden r-edge with one companion. Base and internal monochromatic cliques are excluded separately. This applies to arbitrary k>r with the stated parameters. It does not require the unproved marked-face or stationary bounds. For h=3 the two alignment gains add; all other edge classes need separate counting and are not claimed monotone.

## A concrete even-rank comparison

Take n=k=10, r=6, a=2, h=L=3. Then q=7,H=1,c=2, and each group has seven outside colours in seven distinct types (two size-three pools plus one nonpool type). There are three groups and one ungrouped source. For each repeated pair, the counts in units of t^6 are:

| class | unaligned | aligned |
|---|---:|---:|
| two repeats, two outside singletons | 9/27 | 22/27 |
| two repeats, one inside singleton and one outside | 7/27 | 10/27 |

For the first row, there are 9 choices of A,B and three safe types in the unaligned case; alignment leaves four safe types in six choices and five safe types in three choices. Hence 27 and 66 outside-colour codes, divided by 3^4=81. For the second row there are 27 choices A,B,z; the exact outside counts are 63 and 90 respectively, divided by 3^5=243. For three repeats (2,2,2) every group admits all 3^3 label-set choices, giving t^6/27, unchanged by row permutations. The odd-order slot construction aligns two of the three pairs. The total of these designated additional classes is (2*32+16+1)/27=3 per group, rather than (3*16+1)/27=49/27 for cyclic offset rows.

For the single-repeat terms at multiplicities s=2,3,4 the balanced type-list elementary coefficients are respectively 85,63,32, independent of these row changes. Use ordinary balanced type links for other multiplicities and for the ungrouped source. The base on ten colours omits one 6-edge, so has 209 edges and no 10-clique. Recursive internal families on the ten fibres supply 10 e(t,6,10). The exact finite lower bound thus contains the base term 209t^6, the single-repeat terms 10 sum_s choose(t,s)t^(6-s) B_s, these designated 9t^6 extra edges, and the recursive internal contribution. All classes disjoint. Taking the existing density limit along t divisible by 3 and multiplying by 6! gives

  (10^6-10)d(10,6) >= 720*209+10*(360*85+120*63+30*32)+6480
                     = 548160.

Hence d(10,6)>=548160/999990=18272/33333. The aligned gain over the same restricted cyclic construction is 2560/999990. This is not claimed to exceed the best global lower bound, nor does it establish equality. The omitted mixed-multiplicity classes could improve either construction.

## Reproducibility and formal scope

The companion executable aligned-pools-tails-replay.js was run directly as a JS function. It verifies the hypergeometric identity, both pointwise monotonicities, explicit distinct-colour subset counts and the rank-six numerator, using exact integers within JS safe range. Its genuine output is recorded separately. The physical signature already has mixed_type_mem and add_encoded_bound in PhysicalTypePatternCount.lean (pending official compilation). The accompanying cardinal uncrossing candidate is a small abstract sublemma, not the full formal count. No compiler success or original theorem is claimed.
