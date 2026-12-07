# Align reciprocal type pools for two repeats and one singleton

Independent extension of partial-cyclic-groups.md (8f748aeb20ba5da598526c0dce871da295e89de5). This is a constructive lower bound and not an exact density evaluation. The clique exclusion is the full-physical-fibre argument in PhysicalMultiplicityLink; this note introduces no replacement for the marked-face, stationary, or simplex upper bounds.

Let r=2a+1, a>=2, k>r, q=k-a-1, n-1=qH+c, 0<=c<q. As before take h>=2, L>=a, h-1<=c, (h-1)(L-1)<=q-c, and disjoint groups of h colours. Each group source i assigns its h-1 partners bijectively to h-1 distinct pools of L types. Write p_i(j) for the slot of j at i. The outside-colour type assignment is common to all sources of the group; each pool type contains H whole outside colours. Nonpool types have the same balanced occupancies as in partial-cyclic-groups.md. Each partner contributes one uniformly chosen label to a complete transversal of the base colours, so changing the row permutations p_i does not change the single-repeat count. Take t divisible by L for clone populations.

## Two repeats and one singleton

Fix distinct sources i,j of one group. Choose an a-subset A of labels in i and B in j, and one physical vertex of some third colour x. Put C=binom(L,a), D=binom(L-1,a-1). There are (t/L)^(2a) physical choices for the two repeated fibres for each A,B. The singleton is legal at source i precisely when its type avoids the labels B in pool p_i(j), and analogously at source j. A third group colour always uses a different pool at both sources and is legal for every label choice. A third outside colour conflicts at i only if its type lies in p_i(j). There are exactly LH such outside colours and t vertices per colour. For any one such singleton the number of forbidden B is D, independent of the choice A. The two forbidden sets of singleton colours are either identical (p_i(j)=p_j(i)) or disjoint (otherwise), since the outside assignment is shared. In the identical case the number of pairs A,B forbidden at both ends is D^2 per singleton, even if the types at the two sources bear the same label, since A,B are independently selected.

Consequently the exact number of legal (a,a,1) physical edges on repeated pair {i,j} is

    (t/L)^(2a) t [ C^2 (n-2) - 2LH CD
                      + LH D^2 1_{p_i(j)=p_j(i)} ].

Equivalently the coefficient of t^r is

    (C^2 / L^(2a)) [ n-2 - 2aH + (a^2 H/L) 1_{p_i(j)=p_j(i)} ].

The physical family recovers its two repeated colours and singleton; thus these counts add without duplication. They are disjoint from the all-distinct, single-repeat, monochromatic and two-support classes. At each repeated source its entire companion is an injective type transversal, so these edges belong to the existing physical family. That family excludes a k-clique: in a nonmonochromatic clique a full repeated fibre of size s<=r-2 would force a (k-s)-clique in a link on k-s-1 types; a larger fibre gives the forbidden one-companion edge. All-distinct and monochromatic cliques are excluded by the original base and internal families. The row permutations have no effect on this proof.

## Optimal alignment of the pools

For any given slot the unordered aligned pairs form a matching: a row assigns that slot to at most one partner. Thus the number of aligned pairs is at most M=(h-1) floor(h/2). This maximum is achievable for every h.

For h even, index h-1 sources by Z/(h-1) and the final source by infinity. Assign the edge between finite sources i,j the slot i+j modulo h-1 at both endpoints, and the edge from i to infinity slot 2i modulo h-1. Each finite row covers every slot once; the infinity row is a bijection since h-1 is odd. Every pair aligns.

For h odd, index sources by Z/h, and use nonzero residues as the h-1 slots. For pair i,j with i+j nonzero assign i+j at both ends. If i+j=0 and i!=j, assign 2i at i and 2j at j. At nonzero source i the missing nonzero residue from its other edges is precisely 2i, so each row is bijective. The zero source has no exceptional edge. There are (h-1)/2 exceptional pairs, none aligned; all other pairs align. This attains M.

Hence the total coefficient of t^r for this class per group, optimized among row permutations, is exactly

    C^2/L^(2a) [ binom(h,2)(n-2-2aH) + M a^2 H/L ].

The old cyclic offset rows align only the antipodal pairs (h/2 if even, zero if odd); the gain is strictly positive for H>0, h>=3. This is an optimality claim only for this specified group/slot model and class of edges. The result is valid for every odd rank r=2a+1>=5, with any admissible parameters, and the same physical family still admits the independently selected other multiplicities. No assertion that all other mixed-repeat classes have simultaneously optimal counts is made.

## Rank-five improvement

At the previous example r=5,k=n=9,a=2,h=L=3,H=1 there are three groups. In each group the old contribution of the (2,2,1) class is 1 times t^5, while alignment gives 35/27 times t^5 (two aligned pairs). In both models the (2,3) two-support contribution can still use the independent balanced multiplicity-3 link described in partial-cyclic-groups.md: the row permutations do not change the numbers of distinct labels in the pools. Hence its numerator bonus 20 is unchanged.

The base and single-repeat numerator terms remain 120*125 + 9*(60*44+20*25). The (2,2,1) bonus becomes 3*120*35/27=1400/3 rather than 360. The recursive internal term is unchanged. Dividing by 9^5-9 gives

    d(9,5) >= (43640 + 320/3) / 59040 = 131240/177120.

This improves the preceding same-base cyclic construction by 320/(3*59040), not necessarily the global literature bound.

The executable aligned-pool-replay.js and aligned-pool-receipt.json (source 9cb98fa307700489fd1b1e304623457a3e291773, receipt 2de0744c1a31a5b27cbc8bc22da85b0aa860da83) check 384 parameter cases and 4696 repeated pairs, explicitly testing 37228386 physical singleton/label choices. This is an exact finite regression, not an official Lean proof or verification of the root. The remaining formal work is the physical label-set count, the inclusion-exclusion identity and optimal slot assignment, followed by the already developed limiting transport.
