# Two-ring cyclotomic distance partitions

Research-only evidence for W50, 2026-12-05; parent 539d35d84f34ec9fc059c7750979835807878893; logical owner w50-erdos132-20261204, generation 1. Separate branch avoids writing to the advancing W50 integration branch. Exact computational audit, not a Lean proof; both unrestricted assertions of OMA.S_erdos_132.main remain open (2 root obligations, no submitted Lean file here).

Scope: finite subsets of two concentric regular m-gons of the same order, distinct arbitrary positive radii and arbitrary relative phase, optionally including the center. All real radii/phases at n=9,10 for m=6,8,9,10,12,15,16,18,20,24 are covered, conditional on the following elementary reduction and exact partition generation. Single occupied rings and equal radii use the elementary circle argument.

Scale the inner radius to 1, outer radius r>1. For relative phase in (pi/m)Z, reindex to phase 0 or pi/m. All squared lengths are polynomials in r over K=Q(2cos(pi/m)): C_k, r² C_k, r²+1-2r cos(k*pi/m), 1, r², where C_k=2-2cos(2pi*k/m). The generic equality partition is by identical polynomials. Any nongeneric equality gives a nonzero difference polynomial vanishing at r. Factor every such polynomial; evaluation at r induces an injection from K[r]/(q) for its minimal irreducible factor q. Thus comparison of polynomial remainders modulo each possible q covers all partitions, including possible nonreal factors as a harmless over-cover. Factors forcing r=0,+/-1 or a zero squared separation are impossible at r>1. The exact factor products and rotational invariance are asserted in all_ratios.py.

For other phases phi, the m different angular offsets give distinct cross lengths (equality of cosines would force phi in (pi/m)Z). Each cross class is a matching. Each internal length class has degree at most two. Without center pairs, a class cannot be abundant (>n pairs) unless it occurs internally on both rings and across them: otherwise the cross matching count is bounded by occupancy on the ring missing the internal class. If the center is included, only the two radius lengths are exceptions to that argument. At n>=8 an alleged counterexample (at most one rare length) must have an abundant non-radius class when both rings and center are occupied: otherwise it has at most three lengths, but a fixed point on the smaller occupied ring has at least four distinct cross lengths. With no center, an abundant class must exist since no planar set of four or more distinct points is equidistant. If only one circle is occupied, every chord class has at most the number of ring sites edges, and at most one chord class gains center pairs; a fixed site sees at least ceil((n-2)/2) chord lengths, sufficient at n>=8. Same argument handles equal radii.

The necessary triple equality has outer chord index i and inner j with 1<=i<j<=floor(m/2), rho=r²=C_j/C_i, and after reindexing cross offset zero a=2r cos(phi)=rho+1-C_j. Let theta=2pi/m and B=2r sin(phi) sin(theta). Then B²=(4rho-a²)sin²(theta). Cross squared lengths are rho+1-a*T_k/2+B*U_k where T_k=2cos(k theta), U_k=sin(k theta)/sin(theta), computed by recurrence in K. Factor the quadratic for B; equality of remainders over each factor gives the finite partition over-cover. This is arbitrary_phase.py.

Search: if E=n(n-1)/2 and at most one realized class is rare, the number of realized classes is <=1+floor((E-1)/(n+1)). This applies to any partial subset. Rotation invariance lets every subset containing outer sites rotate to one containing outer index zero, otherwise to one containing inner index zero. palette_replay.cpp uses only the class-count pruning and independently recounts all leaves. brute10.cpp enumerates all n-subsets for m<=10 with no pruning or symmetry reduction. Counts include repeated subsets under distinct algebraic palettes; not unique real configurations.

## Replay commands

    python all_ratios.py --orders 6 8 9 10 12 --out all-ratios.txt
    python all_ratios.py --orders 15 16 18 20 --out all-ratios-large.txt
    python all_ratios.py --orders 24 --out all-ratios-24.txt
    python arbitrary_phase.py --orders 6 8 9 10 12 15 16 18 20 24 --out arbitrary-phase.txt
    g++ -O3 -std=c++17 palette_replay.cpp -o replay
    g++ -O3 -std=c++17 brute10.cpp -o brute10
    for k in all-ratios all-ratios-large all-ratios-24 arbitrary-phase; do ./replay "$k.txt" 9 10 > "$k-replay-9-10.csv"; done
    ./brute10 all-ratios.txt > brute10-aligned.csv
    ./brute10 arbitrary-phase.txt > brute10-arbitrary.csv

The 2026-12-05 independent replay used the original generated matrices, reproduced all four archived palette-only CSVs byte for byte, and extended the unpruned enumeration from orders 6,8 to 9,10. See receipt.json. Re-generation of the matrices is possible from the included exact sources but was not repeated during this replay. No root proof or public filing is claimed. Earlier larger-cardinality search used additional deficit pruning; order 24 was not completed for n=11–16.
