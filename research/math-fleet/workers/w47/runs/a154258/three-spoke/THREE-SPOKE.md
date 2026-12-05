# Three-spoke squarefree period hypergraphs: unbounded exclusion

Target: OEIS A154258 (Sun). This is an unconditional mathematical/computational exclusion of specified finite congruence-cover families, NOT a pointwise prime-existence theorem or a root proof.

## Theorem

Let P be any finite set of odd primes and T_p the exact Fibonacci state period. Write T_p | 6 D_p, where D_p is squarefree with all prime factors >=7, and choose D_p=T_p/gcd(T_p,6). Suppose the supports of the D_p form a hypergraph whose connected components have at most three vertices. There is no congruence cover of the admissible index grid, for either input parity, by the conditions F_s+F_t^2 = c_p (mod p), with arbitrary c_p. No bound on p, q, number of components, or their periods is needed. All pair and triple supports inside each three-vertex component are allowed, including the complete triangle together with the triple edge.

## Proof and exact arithmetic reduction

The recovered original proof is in ../two-spoke-recovered/RESEARCH.md (all nine archive members are restored byte-for-byte at d4e0472a34fc4c42572b23ea54d9463a2540381b). Take s=2 mod 6; for odd input fix t=2, for even input fix t=3. Then F_s is odd and the sum F_s+F_t^2 has the required opposite parity to the input. There are no odd base primes (D_p=1), since p^2 divides L_6-2=16. Choose the other coordinates s mod q independently and uniformly. The odd-order diagonalization argument in the recovered proof shows that the event for p is a function only of coordinates of D_p, and occupies at most one of the D_p assignments. For clarity: for p != 5, distinct eigenvalues lambda, mu=-lambda^(-1) have the same odd part of their order, and the determinant implies T_p even. The odd part divides p-1 or p+1 by the split/nonsplit alternatives. As s is even, lambda^s lies in an odd-order subgroup, and x-x^(-1) is injective there (a nontrivial collision forces xy=-1). The residue F_s has at most one preimage in the D_p orbit. p=5 is impossible because T_5=20 cannot divide 6D_p. Thus p=2jD_p +/-1, j>=1.

Let k_D count the covering primes of exact support product D. From Q^(6D)-I divisible by p in every entry, p^2 divides its determinant. Also each eligible odd p is at least the corresponding element of the ordered candidate list 2D-1,2D+1,4D-1,4D+1,..., hence the j-th one is >=j(D-1). Consequently

    ((D-1)^k_D k_D!)^2 <= L_(6D)-2 < (13/8)^(6D).

Using k! >= (k/3)^k, for alpha>0 and D>=D0 it follows that k_D/D < alpha whenever

    alpha D0(D0-1)/3 >= 1,
    [alpha D0(D0-1)/3]^(2 alpha) >= (13/8)^6.

The script derives the least usable grid alpha=a/1000 by comparing integer powers, with the monotone bound valid for every D>=D0. For singleton q=7,11,13,17,19,23 use the complete checked factorizations L_(3q) from nested_nine.py. For the other q use the factorial bound.

For a small exact support D which needs refinement, use the integer primitive quotient

    C(D) = product_{d|D} L_(3d)^(mu(D/d)).

We only need integrality for the specific finite rows; both scripts verify it by integer division. If M=Q^(3d), Cayley-Hamilton gives M^2-I=L_(3d) M because det M=-1. Thus an odd prime p of exact spoke support D divides L_(3D) but none of L_(3d) for proper d|D (otherwise Q^(6d)=I modulo p). It therefore divides C(D). Enumerate every candidate p=2jD +/-1 up to 2^20 and test its primality and divisibility in C(D). Remove all powers of each found prime. If the remaining quotient C' has bit length b, the count of further eligible primes is <=floor((b-1)/20), since each exceeds 2^20 and their distinct product divides C'. This is a count bound, not a claim of complete factorization. The smaller of the two rigorous budgets is used.

For a triple q,r,s, let g_q,g_r,g_s be lower bounds on the densities surviving singleton events; write v_qr,v_qs,v_rs,v_qrs for the upper bounds k_D/D for corresponding larger supports. Conditioning independently on singleton-good sets leaves a product distribution. The probability of a pair event conditional on that product is <=v_ij/(g_i g_j), and of a triple event <=v_qrs/(g_q g_r g_s). Thus a surviving assignment exists whenever

    g_q g_r g_s - v_qr g_s - v_qs g_r - v_rs g_q - v_qrs > 0.

All exact triple configurations are reduced to 92 distinct primes below 503, and one tail bucket representing each actual prime >=503. Up to three copies of the tail symbol are allowed; actual primes are distinct, but replacing each tail entry by 503 gives lower bounds for all products D and hence conservative budgets. No tail row uses the finite primitive quotient; all 4279 tail-containing rows pass directly. Of the 129859 total sorted bucket rows, 129471 pass factorial budgets alone; 388 require exact primitive refinement, involving 715 distinct quotient computations and 480 enumerated small factor hits (counted by quotient). Both independent implementations give strictly positive margins in every row, with minimum 1/38000 at (19,29,41). These finite checks certify the infinite tail via monotonicity, not just sampled triples.

A component with fewer than three vertices is covered by padding with unused distinct primes >=7 and declaring its missing events empty. Each actual component has a good assignment, independently. Combining these by CRT with s=2 mod 6 gives s>=2 and the fixed t>=2 escaping every prime in P. This proves the theorem for the entire admissible grid of each parity.

## Arbitrarily overlapping supports

For B=6 and all supports squarefree of size at most three, suppose every vertex belongs to at most Delta distinct non-singleton supports and all spoke primes >=Q. Use factorial upper bounds u,v,w at D0=Q,Q^2,Q^3. Condition on singleton-good sets as above. Each grouped event of size j is independent of the collection of all events with disjoint support and has at most j(Delta-1) neighbors. For Delta>=2, set x=1/(3Delta-2). The local lemma applies if

    u<1;
    v < (1-u)^2 x (1-x)^(2(Delta-1));
    w < (1-u)^3 x (1-x)^(3(Delta-1)).

Indeed the inductive conditional-probability proof of the finite local lemma in the recovered note applies with the individual neighbor counts instead of their common maximum. The overlapping event dependency graph can have arbitrarily large connected components. Exact thresholds from overlap_budget.py are Q=2^8,2^11,2^14,2^18,2^21,2^27,2^34 for Delta=2,3,4,5,6,8,10, respectively. In particular arbitrarily intertwined pairs/triples of incidence at most two are excluded for all q>=256. This improves on the earlier two-spoke matching condition, but uses squarefree support and the stated large-spoke hypothesis.

## Verification and limitations

Run python three_spoke.py, python replay_three_spoke.py, python overlap_budget.py. All exited 0 locally on 2026-12-05. The first uses integer binary search, fast doubling, and a bytearray sieve; the independent replay derives determinant thresholds via exact integer roots and a quadratic inequality, uses matrix powers for Lucas traces, trial primality, and independently enumerates all bucket rows and the conditional union bound. The two logs agree on all row totals and the minimum margin. Exact remote source blobs match the local executed files. See SHA256SUMS and source-matched stdout. This is a proof with exact computational arithmetic certificates, not a pinned Lean certification of the theorem. The registered universal A154258 assertion remains open: escaping finitely many prime congruences need not produce a positive prime residual at a prescribed n. No pointwise counterexample, root PR, prefix expansion, or peer publication claim follows.
