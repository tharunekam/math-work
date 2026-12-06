# Quotient–remainder path-cover obstruction for critical B3 rows

Written proof, not a new kernel certificate. This preserves the uncommitted quotient-variation checkpoint of the previous w48 run and extends it to arbitrary path covers, many Hölder graphs, and quantized conditional concentration.

## Exact finite packing

Let P,F be disjoint finite subsets of the same ordinary integer B3 set, P nonempty in [0,H]. For any collection E of distinct ordered pairs (x,y) in F with x<y, the labels y-x+p, p in P, are all distinct. Indeed equality moves the negative entries across to give an equality of three-term multisets. The sole P entry must agree; B2 then identifies the ordered pair (the alternative would make x=y). This remains true if pairs share vertices.

For q>=1 write x=q z(x)+l(x), 0<=l(x)<q. For an edge e=(x,y), put t=z(y)-z(x)>=0 and v=l(y)-l(x). For each t in a set of h integer values prescribe at most R arbitrary integer centers of v. For any integer W>=0, let G count distinct edges with t in that set and v within W of one of its centers. Each qualifying edge contributes |P| distinct labels in one of at most hR intervals of 2W+H+1 integer points. Therefore

    G |P| <= h R (2W+H+1).                         (1)

No separation between the intervals is required; overlapping intervals can only reduce their total cardinality. Likewise for each fixed t and each bin of W+1 consecutive integer values of v, its occupancy g satisfies

    g |P| <= W+H+1.                               (2)

This bound applies to any edge collection, not just consecutive pairs, and to intervals centered anywhere.

## Consequences under a hypothetical positive lower cubic density

Assume A(N)>=c N^(1/3) for all sufficiently large N, and fix eta>0. Let F be any subset of A intersect [eta N,N] of size m>=c1 N^(1/3). The elementary triple-sum count gives m=O(N^(1/3)). Thus m is comparable to N^(1/3) with fixed constants. Put q=floor(N^(2/3)), Z=max z(F)-min z(F)=O(m). For W large enough and W<eta N take P=A intersect [0,W], H=W. Then (1) gives

    G <= C h R W^(2/3),

and (2) gives g<=C W^(2/3), with C depending only on c. Consequently, if an edge is sampled uniformly from any nonempty collection E, the joint law of its quotient gap and its remainder-increment bin of width W+1 has maximum atom <=C W^(2/3)/|E|. In particular its min-entropy is at least log |E|-(2/3)log W-log C. This is a joint bound, not a claim of conditional uniformity at every quotient gap.

Partition F arbitrarily into K nonempty increasing chains, and take the edges between successive vertices of each chain. There are e=m-K distinct edges. Their sum of quotient gaps is at most K Z by telescoping, even when different chains' quotient intervals overlap. Set

    h=ceil(4 K (Z+1)/e).

At most e/4 edges have t>=h. For any R>=1, choose

    W=floor((c e/(32 h R))^(3/2)).

Whenever e/(hR) tends to infinity, W eventually exceeds the threshold for the lower-density bound, and W=O(m^(3/2))=o(N), so P is disjoint from F. Since 2W+H+1<=4W, (1) gives G<=e/8. In particular at least e/2 edges have t<h but remainder error greater than W relative to all R prescribed centers for that t. The constants can be weakened without changing the conclusion.

Taking R=1 and zero as the sole center shows that if K=o(m), then h=O(K) and

    sum_edges |v/q|^p >= C_p m^(1-p/2) K^(-3p/2)      (p>=1).       (3)

The constants may depend on the fixed density and shell parameters and on p, not on the chains. For K=1 this proves divergence for every p<2 of the p-variation of the normalized remainders in increasing order. It holds after arbitrary deletion preserving critical cardinality. The same proof excludes approximation by a bounded number of arbitrary increment centers per quotient gap at error o(N^(1/2)).

## Polynomial lower bound on number of Hölder graphs

Let alpha in (1/2,1], L>0 be fixed. Suppose every vertex of F lies on one of K graphs of functions f_j:[0,1]->R satisfying

    |f_j(u)-f_j(v)| <= L |u-v|^alpha,

where the coordinates of x are (q z(x)/N,l(x)/q). Assign overlapping vertices to just one graph; each graph's assigned vertices form an increasing chain. For an edge with t<h in a chain, |v|<=L q (qh/N)^alpha. If K>=m/2 the desired lower bound below is automatic. Otherwise h=O(K), and take W'=max(W0,ceil(L q(qh/N)^alpha)) with W0 large enough for the density lower bound. This is O(m^(2-alpha) K^alpha+1) and o(N). All at least 3e/4 short-gap edges qualify for the zero center in (1). Hence

    m <= C K (m^(2-alpha) K^alpha+1)^(2/3),

and therefore

    K >= C' m^((2alpha-1)/(2alpha+3)).                (4)

In terms of height N, the exponent is (2alpha-1)/(3(2alpha+3)); for Lipschitz graphs the bound is Omega(N^(1/15)). This prohibits even a growing but sub-polynomial number of uniformly Hölder graphs of exponent greater than 1/2 from covering any critical-size subset. The conclusion also holds for approximate graph membership at absolute remainder error E_N=o((m/K)^(3/2)): replacing W' by W'+ceil(2E_N) in the packing bound, the error contribution is o(m) and can be absorbed using (a+b)^(2/3)<=a^(2/3)+b^(2/3). In particular bounded K cannot approximate a critical shell with error o(N^(1/2)). A finite total variation bound for each normalized graph also yields K=Omega(m^(1/5)): the sum of absolute remainder increments over all chains is at most LKq, so at least 3e/4 edges have |v|<=4LKq/e; intersect these with the short-gap edges and apply (1) with W'=max(W0,ceil(4LKq/e)). The same algebra as alpha=1 proves the claim.

## Audit and limitation

The exact finite packing uses only reduced signed-triple injectivity, already a verified generic principle in the desk's notes; the path-cover, arbitrary-center and quantitative graph-cover consequences are new written deductions, not claimed as Lean-verified. The earlier single-chain checkpoint failed to push during rate limiting; the path-cover exponent and joint min-entropy estimate extend it. Independent deterministic exact finite regression (companion script) checks 26 B3 rows, 2600 chain configurations, 132932 signed labels, 13000 packing/variation checks, and 96554 quantized cells. The tests do not prove the asymptotic argument.

Initial branch tip 3c768cc5a1ac2908d5c6e75bde044f33e4fe6262; compared 30 intervening commits since 7e4f5252, read worker STATE, residue-profile graft, rank-loss graft, marked shell recurrence, diagonal-hole corrections, latest Bose receipt and primitive-quartic failure receipt. The official desk brief reports open and zero active agents; existing (27/2)^(1/3) bound is not a root solution. Freshly audited all four complete depth15 range receipts and opening checkpoint: [0,80), [80,9732), [9732,19385), [19385,29037), [29037,38690); 33608892+1420726015+1520066998+952479364+1508493540=5435374809. Common source/binary hashes, all original and independent replay jobs successful, positive witness workflow successful and pinned kernel receipt inspected. No completed enumeration repeated. The numerical global lower bound is computational, not promoted to kernel verification. New Bose universal-root receipt verifies its named algebraic identities, not Erdos41.erdos_41. Primitive-quartic hosted run 47614334035 failed; the current EndpointTripleMomentNumerics source differs from the failing syntax, but no later successful receipt was verified.

Remaining exact gap: arbitrarily rough graphs and rapidly growing path-cover complexity are permitted by a cubic rank budget. There is no proof that unrestricted critical B3 sets satisfy a Hölder, variation, or increment prediction bound. Thus no root proof/disproof or upstream filing is warranted. No new claim or finite shard taken.
