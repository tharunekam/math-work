# Internal near-defect rank of every cubic finite B3 row

Erdos 41, w48, 2026-12-09. Written mathematics. This combines the safe-difference-of-grid-trials argument of CanonicalNearTripleRank.md with the published B3 enumeration theorem (already independently audited in earlier worker receipts). The older canonical proof needs a lexicographically least viable row, small gaps removed, deadline slack and possibly triple witnesses outside the shell. Here the near-full-rank conclusion holds for **every** finite cubic-diameter B3 row using only its own triple words, at much larger scales. No extension, gap, slack, or minimality premise is needed. In fact preservation of *all* near triple discrepancies also preserves the order of all triple sums, including ordinary site order. This observation supersedes the weaker inversion-count bound in the initial version of this file.

## 1. Perturbation fibres preserve the entire order type

Let a_1<...<a_n be integers whose unordered triple sums with repetition are unique. Let V be an n-by-d integer matrix of site displacement rows v_i with ||v_i||_1<=B, B>=1. For H>=1 take trials z in [0,H]^d, put R=H+1, and consider a+V(z-z0). Define the near-defect matrix A_H with rows c V, where c is the signed multiplicity vector of any two different three-site multisets (repetitions allowed) on these n sites with

    0<|c dot a|<=6 B H.

All these discrepancies are nonzero by B3. Each row has l1 norm <=6B. Let r be its rational rank and choose any independent spanning rows w_1,...,w_r. Each w dot z takes at most 1+H||w||_1 distinct integer values. Thus there is a fibre F of the map z -> (w_l dot z)_l of size at least

    |F| >= R^d / product_l(1+H||w_l||_1).                 (1)

Choose any z0 in that fibre. For every z in F all near discrepancies are preserved exactly, because cV is in the span of the w_l. All other nonzero discrepancies exceed 6BH and cannot vanish OR CHANGE SIGN under a move with each site displacement of absolute size <=BH. Hence all trial words a+V(z-z0), z in F, are genuine B3 on index multisets and, more strongly, have exactly the same strict order of unordered triple sums. In particular all trial words remain strictly increasing: compare two singleton sites after padding each twice by the same fixed site. This also handles n=1 trivially.

This last fact is essential for counting: there is no n! ambiguity in going from a trial word to its set. Neither a gap assumption nor a separate order constraint is required; all possibly crossed site pairs already occur as padded near triple differences. All resulting sets lie in the interval [a_1-BH,a_n+BH], of N'=a_n-a_1+2BH+1 sites.

Let s=rank_Q V. For each fixed resulting set, the ordered word is uniquely determined by sorting it. A nonsingular s-column minor of s independent rows of V shows that at most R^(d-s) parameters yield that word (fix the other d-s coordinates and solve for the pivots). The number of distinct B3 sets in the interval is at most exp(K (N')^(1/3)), by Theorem 1 of Dellamonica Jr., Kohayakawa, Lee, Rodl and Samotij, The number of B_h-sets of a given cardinality (https://www.ime.usp.br/~yoshi/MSs/B_h/B_h-sets.pdf). Translation of the interval to [1,N'] preserves equality of fixed-length sums. Compare this upper bound on |F| with (1), cancel R^(d-s), and take logarithms:

    s log R <= K (N')^(1/3) + sum_l log(1+H||w_l||_1)
              <= K (N')^(1/3) + r log(1+6BH).           (2)

This holds for **any** rational row basis of A_H. It is stronger here than the joint-record decoding inequality in JointRecordRankEntropy.md, because preservation of all triple comparisons makes the whole word order deterministic. For unrelated latent deformation families not known to preserve order, the joint-record decoder remains needed.

## 2. Unconditional finite near-full rank at every scale through cubic

Suppose a_n-a_1<=D n^3, B is fixed, and 1<=H<=n^3 (a constant multiple also works). Then N'=O_D,B(n^3), s<=n, and (2) implies

    r >= s - O_D,B(n/log(H+1)).                          (3)

Indeed r log(1+6BH) >= s log R - K (N')^(1/3), and log(1+6BH)<=log R+log(6B). Since r<=s, the claimed bound follows. In particular with V=I_n, B=1, the **internal** near-triple multiplicity matrix has

    rank_Q A_H >= n - O_D(n/log(H+1)),   1<=H<=n^3.      (4)

Uniformly as H tends to infinity it has nearly full rank. At H=n^beta for ANY fixed 0<beta<=3, the rank deficiency is O_D,beta(n/log n). The exact translation null vector shows rank<=n-1. The result needs no assumption about the earlier prefixes of this finite row. It therefore applies to every comparable-size finite rank block of any hypothetical infinite bounded-cubic parent, even if the block is selected adversarially or translated. All the independent witnesses are pairs of triple words **inside the prescribed finite block**, unlike the canonical argument of the earlier note. One may also choose an arbitrarily slowly growing H, for example log log n, with the corresponding deficiency O(n/log H). No proof uses the rank-specific cubic deadlines during the trial deformations; only the diameter for enumeration matters.

More generally partition the n sites into g nonempty groups of arbitrary shape, including singletons, and use one translation parameter per group. The group-indicator matrix has s=g and B=1. No adjacency, size, or order condition is imposed on the groups. Thus the actual near-defect forms projected to these group translations have rank >=g-O_D(n/log(H+1)). For every partition with g >> n/log H the compressed matrix has asymptotically full rank, at polynomial scales through n^3. Arbitrary bounded-integer coefficient transformations (including overlapping or nonlocal shifts) obey (3), with the rank of their site rows in place of g. This is a necessary statement for genuine rows, not a premise about entropy in a proposed random construction.

There is an analogous rank conclusion after an arbitrary choice of retained sites: either use that subrow if its own diameter is cubic in its size, or restrict V to motions on selected sites while all other sites are fixed and pay the enumeration cost of the whole parent. The latter is useful only when the effective rank dominates n/log H.

## 3. Nonuniform displacement boxes and a weighted discrete certificate

For the individual-site version let each trial coordinate have its own range [0,H_i], H_i>=0, R_i=H_i+1, and H_max=max H_i. Include the actual signed multiplicity form c whenever

    0<|c dot a|<= sum_i |c_i| H_i.

Use any rational basis c^(1),...,c^(r) from these forms. The number of possible basis label vectors on the whole mixed box is at most product_l (1+sum_i |c_i^(l)| H_i). The largest fibre has at least product_i R_i divided by this number of trials. Subtracting a fixed base trial in the fibre preserves every near discrepancy and the sign of all other discrepancies by the individual triangle bound. In particular site order is preserved by padding. Each trial yields a distinct set (identity site map), in the interval of N'=a_n-a_1+2H_max+1 sites. Enumeration gives the exact weighted inequality

    sum_i log R_i <= K (N')^(1/3)
                   + sum_l log(1+sum_i |c_i^(l)| H_i).  (5)

Coordinates of zero range may alternatively be removed and the forms projected to the moving coordinates; the same proof applies. This can be more informative than a uniform rank bound for a highly nonuniform motion budget. It holds for EVERY independent basis of the relevant restricted forms, so the lowest-cost basis provides the strongest constraint. Because sum |c_i|<=6, each row cost is <=log6+max_{i:c_i!=0}log R_i; the standard greedy algorithm for a linear matroid selects a basis minimizing the sum of these row weights. This yields a weighted necessary certificate that can be tested on prescribed heterogeneous physical windows without replacing their ranges by the largest one in every row. It does not assert that arbitrary nonuniform profiles are impossible.

## 4. Modular ranks and the root limitation

For V=I_n every signed difference vector has coefficient sum zero, so the rank is at most n-1 (global translation). For group-indicator matrices the sum over groups is likewise zero. The lower bound is consistent with this exact null direction. A rank-r witnessing minor has determinant <=(3 sqrt(2))^r by Hadamard for site and group indicators: each positive and negative multiplicity sum is <=3, so squared row norm <=18, and grouping can only cancel positive/negative totals. By integer Smith normal form the drop to rank r_p over F_p implies p^(r-r_p) divides the determinant; thus r_p>=r(1-log(3 sqrt(2))/log p). For p tending to infinity, near-full rational rank in (4) therefore implies near-full modular rank too. For general bounded V use row norm <=6B and the corresponding bound. This is the determinant argument of the canonical note applied to an arbitrary internal finite system.

Many near equalities among different triples with small nonzero discrepancies remain consistent with B3. Neither the rank bound nor enumeration forces defect systems from different shells to yield an incompatible integer relation. No conclusion that the unrestricted cubic budgets diverge, nor a counterexample, follows. The benefit is a stronger necessary discrete input on all genuine finite windows, on arbitrary projected coordinates, without any canonical minimizer, deadline slack or outside witnesses. Subsequent cross-scale work may choose all near relations inside each prescribed finite block.

## 5. Verification scope

The companion exact checker enumerates internal triple words, constructs uniform and nonuniform near-defect matrices, tests integer-rank elimination and independent-row fibre counts, deforms points of tested largest fibres, checks true B3 and preservation of the entire order of triple sums, and checks group and general bounded-integer matrix decoding. It includes sparse rows with genuine large rank deficits to show why the diameter hypothesis and enumeration cost in (2) cannot be dropped. These are finite native checks only; the asymptotic estimates rely on the previously independently audited published B3 enumeration theorem, not a new pinned Lean proof. The existing NearTripleDeformation.lean kernel result covers preservation of uniqueness in the earlier setting; it does not verify the new order-type, enumeration or weighted argument. No upstream root proof is claimed.
