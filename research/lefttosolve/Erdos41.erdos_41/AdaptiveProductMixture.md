# Strong converse for adaptive digit-cut product mixtures

Written mathematical result, not a kernel certificate. This strengthens the fixed-middle-cut mutual-information/entropy-continuity argument in ScatteredDigitInformation.md: arbitrary error below one is allowed, the factor partition can change between mixture components, and the proof uses integer collision packing rather than entropy continuity. In particular the necessary complexity bound holds for arbitrary critical-size integer B3 subsets, not just algebraic clouds or regular sequences.

## A finite overlap theorem, independent of B3

Let F have m>0 distinct words, P its uniform law, and let G different bipartitions of the word coordinates be used by a mixture Q of R product probability laws, with arbitrary nonnegative weights totaling one. Within partition g each word corresponds injectively to a pair (l_g,r_g); the factors of each component may be arbitrary probability distributions, including on projected words not used by F. Let R_g>0 be the number of components using partition g, so sum R_g=R. Let C_Lg=sum_l P(l_g=l)^2 and C_Rg=sum_r P(r_g=r)^2. Put eta=sum_x min(P(x),Q(x))=1-TV(P,Q), and B=max_g C_Lg C_Rg. Then

    eta^4 <= 64 G^2 R m B.                                      (1)

In fact the right side can be replaced by 64 m [sum_g (R_g C_Lg C_Rg)^(1/3)]^3. Thus (1) is a strong converse: if R m G^2 B tends to zero, total variation tends to one. No condition on the mixture weights or support is required.

Proof for eta>0 (the zero case is trivial). For each partition choose a positive degree cutoff D_g and a positive row-probability cutoff tau_g. Call a word bad if, for any g, its right fiber in F has more than D_g words. The P mass of bad words is at most sum_g m C_Rg/D_g, by summing the squared right degrees. For each g let U_g be the union, over its R_g components, of left symbols whose factor probability exceeds tau_g. Its cardinality is at most R_g/tau_g, so the P mass of all words with l_g in U_g is at most sqrt(C_Lg R_g/tau_g) by Cauchy--Schwarz. Outside all bad and high-row words, each fixed right symbol of a component using g has at most D_g admissible left symbols, each with left probability at most tau_g. The Q-component probability of the remaining part of F is at most D_g tau_g. Consequently

    eta <= sum_g m C_Rg/D_g
           + sum_g sqrt(C_Lg R_g/tau_g)
           + max_g D_g tau_g.                                  (2)

Choose D_g=4G m C_Rg/eta and tau_g=eta/(4D_g). The first and last terms of (2) are each at most eta/4. Cauchy--Schwarz on the middle sum gives eta/2 <= 4G sqrt(m R B)/eta, proving (1). The real cutoffs need not be integers. More precisely set a_g=R_g C_Lg C_Rg>0, S=sum_g a_g^(1/3), delta_g=eta a_g^(1/3)/(4S), D_g=m C_Rg/delta_g, and tau_g=eta/(4D_g). Again the first and last terms are at most eta/4, and the middle sum is 4 sqrt(m) S^(3/2)/eta. This gives the sharper assertion and recovers (1) via S^3 <= G^2 sum_g a_g. This argument allows adaptive selection of the partitions and the components after observing F.

## Arithmetic input for scattered digits

Use the collision inequality in ScatteredDigitInformation.md, recalled here to make the precise dependence explicit. Fix base b>=2, M=b^d, F subset [0,M) an integer B3 set, |F|=m>=c M^(1/3). For a digit subset J with s maximal contiguous blocks and projection alphabet size r=b^|J|, let n_t be its fiber sizes, T=sum_t n_t(n_t-1), u=max n_t. In a maximal fiber choose the anchor a; choose distinct x,y in a common fiber and require y different from both positives. Unordered positive pairs are counted once. As detailed in the cited note this gives at least u T/2 distinct signed labels a+x-y, lying in [-M,2M) and in at most 3^s possible projected fibers by Euclidean carry inclusion. Each projected fiber has exactly M/r preimages per period M. Hence u T<=2*3^(s+1) M/r. Since T<=mu, we obtain

    C_J=1/m+T/m^2 <= 1/m+sqrt(2*3^(s+1) M/(r m^3)).            (3)

Integer triple counting also gives m<= (18M)^(1/3). If d/3<=|J|<=2d/3, the same holds for the complement and r<=M^(2/3), so (3) bounds C_J by C_c 3^(s/2) r^(-1/2). If J and its complement each have at most s+1 runs then C_J C_Jc <= C_c 3^(s+1) M^(-1/2).

Suppose a mixture is allowed *any* balanced partition with at most s runs on one side (complement at most s+1), and s=s(d)=o(d). The number G of distinct cuts used is at most 2 sum_{j<=2s} binom(d-1,j), as a subset is determined by its first bit of membership and the positions of its changes. This bound is exp(o(d)): for 2s<(d-1)/2 the sum is bounded by (2s+1)(e(d-1)/(2s))^(2s) for s>=1. It follows from (1) that for every fixed overlap eta>0,

    R >= c_(c,eta) M^(1/6-o(1)).                                 (4)

For a fixed number of runs the losses are only polylogarithmic. If R<=M^(1/6-epsilon) for any fixed epsilon>0, overlap tends to zero uniformly in the chosen factor partitions, weights and factor laws. This is a necessary condition for every critical-size B3 set, even after arbitrary deletion preserving the size lower bound. It is not just a count of exact rectangles or deterministic automaton states: false-positive mass and randomized, changing cuts are allowed.

## Old-prefix amplification at the physical middle cut

Assume A has positive lower cubic density. Let F be any critical-size subset of A intersect [gamma M,M) with fixed gamma>0. Use the low digits below h and the high quotient, with H=b^h near sqrt(M). Take old anchors P0=A intersect [0,H), of cardinality p>=c0 H^(1/3), disjoint from F for large M. For any ordered pair of distinct F vertices y,z in the same high quotient, their difference has absolute value less than H. The p choices of a in P0 give globally distinct integer labels a+y-z in (-H,2H), by B3 and disjointness. Therefore if T_R counts these pairs,

    p T_R <= 3H,    C_R <= 1/m+3H/(p m^2).

At h=floor(d/2), H^2/3=O(M^1/3), so C_R=O(1/m). For the low projection, (3) gives C_L=O(M^(-1/4)). Thus m C_L C_R=O(M^(-1/4)), and (1) with G=1 proves

    TV(P,Q) >= 1 - O((R/M^(1/4))^(1/4)).                          (5)

In particular every fixed error below one requires Omega(M^(1/4)) components. The same conclusion for a full prefix follows from the overlapping old-anchor version (5) of ScatteredDigitInformation.md, with its larger absolute constant. The earlier entropy-continuity result lost an exponent proportional to the approximation error; (5) eliminates this loss.

Moreover a mixture can change its physical cut h between components, as long as |h-d/2|<=w(d)=o(d). Uniformly on that band, (3) gives C_L<=M^(-1/4+o(1)), the old-anchor bound gives m C_R<=M^o(1), and G<=2w+2=M^o(1). Thus any fixed overlap requires R>=M^(1/4-o(1)), even when cuts are chosen adaptively. These estimates use the actual old integer prefix, not a stationary continuum approximation.

## Regression and audit

The deterministic integer-only audit verify_adaptive_product_mixture.js (b7b0836e330f271e0ab810f20ed9c396fc22e019) passed 39 B3 rows including the depth-15 witness, 32 arbitrary word sets, 2485 mixtures, 26040 overlap cells, 17976 threshold group checks, 12294 component checks, 2485 exact fourth-power bounds, and 6662 scattered-digit collision inequalities. The mixtures included multiple different masks and arbitrary factor probabilities with integer numerators. The test checks the actual overlap, degree truncation, high-row mass and retained product mass, not entropy approximations. It is regression evidence, not formal verification.

Read current STATE, six changes since bffcc084 (including four/five/six-site classification, rank certificates and ProjectiveChartHostSampling), earlier scattered-digit, approximate-product, digit-program, decomposable-circuit, marked recurrence, rank-loss graft, stationary tangent, Sidon countermodel and diagonal-free gap notes. Broader comparison was capped, so historical novelty is relative to the inspected material. Official desk still open and zero active agents. All four original depth15 range receipts independently reconcile (opening 33608892 plus 1420726015, 1520066998, 952479364, 1508493540) to 5435374809 visits over all 38690 seeds, with matching source and binary hashes; all five jobs in 47496292885 succeeded. Independent strict receipt gives 2884997469 visits and zero terminal rows. The depth15 witness receipt at e9fb6f00415505378aea3cb6d80b1437a3a3a3fe has exit zero at the pinned formal-conjectures source; global lower bound remains computational. No repeated enumeration.

Workflow 47638255910 completed with failure: job 146089295798 logs show the primitive mass and degree modules compile but were rejected for unused simp arguments. The current PrimitiveQuarticMass source already differs and removes redundant simp terms; no new successful kernel verdict for the concurrent warning cleanup is inferred.

Remaining gap: neither critical lower density nor marked recurrence forces a low-component mixture representation across digit cuts, and arbitrarily complex dependence is not excluded. The unrestricted cubic-budget root is open. No exact solution/disproof, upstream root filing, or reassignment is claimed.
