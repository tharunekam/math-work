# Unequal-multiplicity companions as weighted bipartite matchings

Independent continuation of aligned-pools-tails.md (918659d8ee5bf7c24be70c4ca5498d515715d380). This is an all-rank counting construction, not a solution of the exact limiting value. The general clique exclusion is unchanged.

## Two different multiplicities

Fix k>r, distinct a,b>=2 with a+b<=r, a group of h sources, and two distinct roots i,j with multiplicities a,b respectively. For the a-link at every group source choose the balanced type map of the preceding notes with L_a labels per partner pool, and for the b-link independently choose the corresponding map with L_b labels. The respective admissibility inequalities are h-1<=c_s and (h-1)(L_s-1)<=q_s-c_s, where q_s=k-s-1 and n-1=q_s H_s+c_s. Choose L_a>=b and L_b>=a. These maps can coexist: use clone vertices with independent coordinates in [L_a] and [L_b], and take t divisible by L_a L_b. Any one link sees the uniform marginal label distribution. Thus every single-repeat coefficient B_s remains the same balanced elementary symmetric sum. The row permutations at the two multiplicities need not agree.

Fix u inside-group singleton colours, with u<=h-2 and d=r-a-b-u>=0. Choose a subset of a distinct b-link labels for the i-fibre, and a subset of b distinct a-link labels for the j-fibre. Choose both label coordinates for every inside singleton. At each repeated root all the other chosen group colours use distinct pools; within each such colour its required label choices are distinct. Let X,Y be the occupied sets of types at i's a-link and j's b-link respectively.

Every outside colour x has a fixed pair of type images (f(x),g(x)) in those two links. Define the nonnegative integer matrix W on the two type sets by W[p,q]=number of outside colours with image (p,q), setting a cell to zero if p is in X or q is in Y. The exact number of legal outside d-colour choices is the weighted matching coefficient

    M_d(W) = sum_{D: d-edge matching in the bipartite type graph} product_{(p,q) in D} W[p,q].

Indeed, simultaneous injectivity of both maps means that the selected type pairs have no shared endpoints. For each matching edge choose one of the W[p,q] original colours in its cell. Different cells are disjoint, so choices are automatically distinct. Conversely the physical outside colour set recovers the matching and every chosen original colour. No factorial multiplier is present. This works even when the two links have different numbers of types and differently weighted outside partitions. It specializes to the elementary symmetric coefficient if the two maps agree on outside colours.

The contribution for fixed ordered roots and inside singleton roster is exactly

    t^r / (L_b^a L_a^b (L_a L_b)^u) *
      sum over the specified label-set and singleton-label choices M_d(W).

The factors count independent physical representatives of each chosen label, each inside singleton's two labels, and each outside colour. The outside vertices have t choices each. The full physical edge recovers its ordered roots by their different multiplicities, every label choice, and all singleton colours. Distinct choices and different patterns are therefore disjoint. Type injectivity at the two full repeated fibres proves membership in the physical family of PhysicalMultiplicityLink; as before this family forbids a k-clique by the full-fibre argument. Summing the new coefficients across groups and across admissible distinct multiplicity pairs, with the smaller multiplicity first, adds genuine nonnegative terms to the finite extremal inequality. It can be combined with the equal-multiplicity and other independent classes since the multiplicity patterns are disjoint. Taking the existing limit along a common clone divisibility progression adds r! times the new coefficients to the numerator over n^r-n. No density evaluation is claimed.

## Improved explicit rank-six construction

Take n=k=10, r=6. Keep all the contributions of aligned-pools-tails.md, whose numerator was 548160 over 999990. At s=2 the three-source groups use two pools of size 3 with H_2=1, and one nonpool type of size 1. At s=3 we have q_3=6, H_3=1, c_3=3. Use the same three-source groups and the same row permutations, now with two pools of size 2, each of the two pools using a subset of the corresponding three outside colours of the s=2 pool. The remaining three outside colours are assigned to the two nonpool types with weights 2,1. For example label the seven outside colours 0,...,6, use pools (0,1,2) and (3,4,5) at s=2, and (0,1) and (3,4) at s=3, and put 2,5 in one nonpool type and 6 in the other. All balanced single-repeat terms survive unchanged by uniformity of the chosen labels. All previously counted equal-repeat classes depend only on the s=2 links; they also remain unchanged.

Use row slots p_0(1)=p_1(0)=0, p_0(2)=p_2(0)=1, p_1(2)=1, p_2(1)=0. There are four aligned ordered pairs and two crossed ones. For the new pattern (2,3,1), the 3-fibre must choose all three distinct labels at the 2-link, and the 2-fibre both distinct labels at the 3-link. Hence their physical choice coefficient is 1/(3^3*2^2)=1/108. The remaining inside-group colour is always legal as a singleton. In the aligned case the two blocked outside colours are included in the three blocked outside colours at the other root, leaving 4 outside plus 1 inside colour. In the crossed case the blocked sets are disjoint, leaving 2 outside plus 1 inside colour. Thus the group coefficient is (4*5+2*3)/108=26/108. There are three disjoint groups, for a limiting numerator bonus of 6!*3*26/108=520. This yields

    (10^6-10) d(10,6) >= 548160+520 = 548680,
    d(10,6) >= 54868/99999.

The improvement over the earlier same-base bound is 52/99999. Neither bound is asserted to be globally best. The regression source and receipt at 4dfa19aabe6c539556618ec8fbf837d4323f0e05 test the weighted matching count against explicit original-colour subsets and enumerate all physical (2,3,1) choices at t=6, yielding 2160 for each aligned orientation and 1296 for each crossed orientation. This is finite arithmetic evidence, not a Lean verdict. PhysicalCompanionMatching.lean supplies the abstract pair-image membership bridge as candidate source; weighted matching count and official replay remain pending.
