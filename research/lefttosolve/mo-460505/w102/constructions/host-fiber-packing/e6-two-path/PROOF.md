# Q428: exclude three two-path shapes and the common-direction 4+4 shape

Conditional ternary translation host model only, under histogram (8,4,20,5) and all hypotheses/reductions in W102 commit bc1dc6fc7ef63054ff07de7f6cb5e67b2be57c3d, Q428-FIVE-SPACE-AND-SIX-EDGE.md. In particular the five weight-four universal marks A are independent, the eight weight-one marks L lie outside U=span(A), and the compulsory L-edge graph has six edges. Each of the ten pair labels is used by exactly one two-A residual host containing at least one L. All residual A-X secants for positive nonanchor X are compulsory; both nonshort endpoints belong to that host. Different hosts share at most one projective point, which must be short.

**Result:** if the graph has two path components, their lengths in vertices must be (4,4), and they must project to distinct directions in V/U. The (5-cycle, edge, singleton) alternative is not treated here. No complete construction or unrestricted MO proof follows.

## Exhaustive normalization

An edge xy in quotient direction z gives difference y-x in exactly two A coordinates when both quotient representatives equal z. Its support is the pair label. Nonedges in the same direction have Hamming distance at least three; distance zero repeats a point, distance one violates the cap, and distance two forces an edge by compulsory secant collisions. Adjacent labels are disjoint because each L has exactly two pair hosts and one single-A host covering all five A. All six edge labels are different. Every other pair label belongs to a path endpoint (two labels for a singleton), disjoint from the incident edge label or the other singleton label. Thus all ten labels are assigned, and the four extra labels are enumerated as permutations with these restrictions. Ordering a longest path first, its first two edges have disjoint labels. Signed permutation of A and a shear along U normalize its first three affine coordinates to 0,e1+e2,e1+e2+e3+e4. Extend both paths by every signed increment on an unused pair label, rejecting adjacent labels that intersect, nonedge distances below three, and affine zero-sum triples. Start the second relative path at 0. If its quotient direction differs, a basis change of V/U and shear independently normalize both starts to zero and directions to the two coordinate axes. If it agrees, the second path has every one of 243 possible relative offsets; apply the same nonedge and cap tests across components. This covers every configuration without requiring the normalization to be unique.

## Rank and ten-host obstruction

As in the pinned preceding note the symmetric matrix M=diag(I5,0,0)+sum_{l in L} ll^t equals sum_{y in Y} yy^t in F3, where Y is the set of four weight-two marks. Y is a cap, so its column rank is 3 or 4. If rank 3 the sole column relation has all entries nonzero and squared norm 4=1 in F3; the row space is therefore nondegenerate. If rank 4 the row space is full. In either case rank(M) is 3 or 4 and im(M)=span(Y).

For a pair label {i,j} assigned to L point l, the entire host is H=span(A_i,A_j,l). When its second L is known, the short roster S is complete; otherwise the three known shorts are independent, and the fourth short lies among the four projective points having all three coefficients nonzero in that basis. Let C be this fourth-point candidate set, or empty for a full roster. Check H intersects the known A/L set in precisely S. If two H intersect in more than one projective point, reject. If they intersect in one, that point must be either in both known rosters or in both fourth-point domains; in the latter case shrink both to the singleton. A compulsory A-L secant meeting a host in either nonshort endpoint forces both its shorts into that host. Reject foreign endpoints, a forced fourth which is nonshort in any host, or a cap conflict with the forced fourths. Every rejection is a necessary condition, not a sufficiency claim.

For each surviving allocation search four distinct projective Y points in im(M), excluding known A/L, any nonshort or cap conflict with known shorts, and any point whose compulsory A-Y endpoints meet a pair host not containing both A and Y. If Y lies in a pair host it must be one of its remaining fourth candidates. Exclude Y of support <=3 in U: support 1 repeats an A, support 2 violates cap, support 3 forces a triple-A host (already prohibited by the preceding result). The independent C++ pair-sum join and Python direct quadruple loop check the exact matrix equality. No quadruple is found in either direction type of (6,2), or in (5,3). (7,1) is already excluded by the ten-host checks, as is same-direction (4,4).

## Census

The Python tuple implementation and the C++ base-three integer implementation agree on every displayed rank and ten-host outcome count. Rank-compatible rows are counts before endpoint-label allocation; host outcomes are counts after allocation. The C++ extended exploratory check of distinct-direction (4,4) is not required for this theorem; it retains 128 allocations with at least one Y witness after additional checks, and does not enumerate every Y witness on those allocations. Do not treat its surviving rows as complete geometries, or its further rejected rows as independently verified.

| path sizes | same rank-compatible rows | distinct rank-compatible rows | same host survivors | distinct host survivors | verified outcome |
|---|---:|---:|---:|---:|---|
| 7+1 | 4216 | 32 | 0 | 0 | excluded |
| 6+2 | 7104 | 304 | 32 | 192 | all Y searches empty |
| 5+3 | 7840 | 448 | 0 | 320 | all Y searches empty |
| 4+4 | 7728 | 368 | 0 | 608 | same direction excluded |

The published Python verifier at a02f63b6e307dec650eff5bc465f7126de842ff5 has read-back blob 18dcedc11d7de13d1f95dfb95dcec6f4c9a9441b and SHA256 6672b2ad0f5e8c5fa395c044ad0fbd23c4e3b150c2140076961a7fd1651e5cfe. Run python verify.py N for N=7,6,5,4 in this directory. Each was executed locally with Python 3.13.5, exit zero. Raw stdout SHA256:

- 7: 198d4a4ca958f85de1e4c4ace48075324c1f47c4793d3aba93f233fd8e5d297a
- 6: b83d6bd9e6743e0294e57b806a02de9e36cd81438f35bdd8294ffc4fe03c5e18
- 5: f31abf6dcccb807115f28fe132e0069fccc77fe165c56e690a23efdda0d65b00
- 4: 728cb5171e78d8f76cd8aaaa626e63e34f2d6ca0cc51cc94d849ad38778fa917

The independent integer C++ implementation enumerates the whole 27-vector span of each pair host rather than using explicit roster formulas. GCC 14.2.0, commands g++ -O3 -std=gnu++20 independent.cpp -o independent && ./independent > cpp.log, and g++ -O3 -std=gnu++20 with-y.cpp -o with-y && ./with-y > y.log 2> witnesses.log. Both exited zero. No numerical solver or deferred cases for the claimed exclusions.

- independent.cpp SHA256 5e038d14ae4c10a41b06f1be00892c0e82441b6f10633da9545d35807fa2f922
- with-y.cpp SHA256 5813d8f9693ca2f568f0b3cc29d15ce342fa1306e4ace8fcc38a5e48bc1a921d
- cpp.log SHA256 fcd0255b6ba98a9becaf7b5274d9c56e95fd1d6c21ea16ef2d4a381856703843
- y.log SHA256 18736c9519c75308e1f479dab6ab3939c203666a50363edb35fdb9b2837a5b35

Local archive w102-e6-two-path-obstruction.zip SHA256 094b229f75f72524c2552fb2606d25912c333c39c30b26b81c9127ff2838b3e9 contains full independent sources, receipts and proofs. Separate from the hosted signed-case searches. No Lean kernel check or registered proof is claimed. No reservation or central registry write is made by this scientific checkpoint.
