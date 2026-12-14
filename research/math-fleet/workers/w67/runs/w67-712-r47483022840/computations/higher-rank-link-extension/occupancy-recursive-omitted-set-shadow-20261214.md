# Omitted-set shadow compression (all ranks r >= 4)

Take q=r+t, t>=2, equal fibres and the previous recursively completed clock construction. In addition to the fixed mandatory/optional missing profiles (not including the distinct or one-doubleton profiles), mark precisely the distinct children whose omitted t-set belongs to H, a t-uniform hypergraph on q labels. Put Sh(H)={F: |F|=t-1, F subset of some H-edge}.

Only the distinct and one-doubleton child profiles are affected. Indeed, a parent that contains a distinct child has either all distinct labels or one doubleton. For a surviving distinct child with omitted set O, adding an occupied label makes a one-doubleton parent whose sole distinct child is itself, so no extra precoverage occurs. Adding a missing label i makes an all-distinct parent, precovered exactly when O minus {i} is in Sh(H). For a one-doubleton child with omitted (t+1)-set O, adding a missing label i produces a one-doubleton parent whose unique distinct child omits O minus {i}. Adding an occupied label cannot produce a parent with a distinct child. Thus only the absent-label clock factors are removed; all unremoved parent competitor lists are unchanged.

Write n_j for unmarked t-sets with exactly j faces in Sh(H), and b_j for (t+1)-sets containing j edges of H. Write f_j for the distinct-child clock integral with j absent-label factors removed, g_j for the analogous one-doubleton integral. Their ordered-word masses per omitted set are r! and (r-1)r!/2 respectively (choose the doubled label among the r-1 occupied labels). Consequently the exact completed expected density is

(C + r! sum_j n_j f_j + (r-1)r!/2 sum_j b_j g_j)/(q^r-q),

where C is the unchanged mass times survival contribution of all other eligible profiles. Each integral is a finite signed rational sum for positive integer rates by the preceding independent exponential-clock proof. The recursive completion and existing capacity-join lower bridge apply unchanged. This is a lower construction, not an unrestricted optimum.

## Disjoint blocks, t>=3
For m pairwise disjoint marked t-sets, an unmarked t-set can contain at most one (t-1)-face of any block: two faces of one block force the block itself; two of distinct blocks require 2(t-1)>t labels. Each block has t faces, each extends to q-t unmarked t-sets outside that block. Thus n_1=mt(q-t), n_0=choose(q,t)-m-n_1 and all other n_j=0. A (t+1)-set can contain at most one block since 2t>t+1; b_1=m(q-t), b_0=choose(q,t+1)-b_1. For fixed rates and q the density is affine in m, hence a maximizing disjoint-block cardinality is an endpoint 0 or floor(q/t). This is an exact restricted optimization for every t>=3.

## Steiner shadow cover
If H is an S(t-1,t,q) design, its shadow is complete and m=choose(q,t-1)/t. Two different blocks cannot lie in a (t+1)-set because their intersection would have t-1 elements. Hence n_t=choose(q,t)-m, b_1=m(q-t), b_0=choose(q,t+1)-b_1; all remaining counts vanish. This gives a closed exact rational construction at every admissible design parameter. The q=9,t=3 certificate is a Steiner triple system (12 blocks, all 36 pairs covered once), with 72 unmarked triples and 72 four-sets containing one block. For general t=3, arbitrary shadow covers are allowed, not just packings.

## Exact replay
The standalone JS replay includes the pinned profile-rate rows, previous certified upper endpoints, and four explicit candidate families. It verifies the two histogram formulas for disjoint blocks, and all four new lower endpoints strictly exceed the preceding restricted graph-construction upper endpoints. These are not claims of new full catalogue records or rate/graph global optimality. Exploratory deterministic greedy pair-packings and single-triple toggles were used to select candidates; the replay certifies the selected witnesses rather than the search optimality. The complete 3-uniform family at r=11 is intentionally included as a deterministic endpoint.
