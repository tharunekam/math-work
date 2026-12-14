# Exact signed copositivity on W160 catalogue triangles

Scoped extension of AFFINE-TRIANGLES.md and AFFINE-HALVES.md, using the original 524 complementary half pairs and original graph; original graph, rounding and reference constructions retain their existing attribution. Not a registered cell or root proof.

## Theorem and proof

For chosen feasible half vectors at three capacity vertices, let a,b,d be the diagonal energy slacks L-E_i and p,q,r the *signed* cross excesses C_ij-L in order 12,13,23. All three diagonal slacks must be nonnegative, and every pair must obey c<=0 or c^2<= the product of its two slacks. These conditions are necessary by restriction to a coordinate face. For a binary form A y^2+B z^2-2T yz, with A,B>=0, copositivity is equivalent to T<=0 or T^2<=AB: sufficiency is AM-GM, and necessity for T>0 follows by taking y=T,z=A when A>0, or y sufficiently large when A=0.

If at most one of p,q,r is positive, the pair condition suffices: the other cross terms and the unused diagonal are nonnegative. Otherwise relabel so that p,q>0. Their common pivot a is strictly positive by the pair tests. Write P=ab-p^2, Q=ad-q^2, T=ar+pq. The following exact identity holds:
```
a*(a*x^2+b*y^2+d*z^2-2*p*x*y-2*q*x*z-2*r*y*z)
 = (a*x-p*y-q*z)^2 + P*y^2 + Q*z^2 - 2*T*y*z.
```
For y,z>=0 the minimizer x=(p*y+q*z)/a is nonnegative. Thus copositivity is equivalent to P,Q>=0 and (T<=0 or T^2<=PQ). This also handles zero nonpivot slacks. All tests are homogeneous, so copositivity on the nonnegative orthant is equivalent to nonnegativity for barycentric weights summing to one. Interpolating the chosen half vectors gives a feasible mass-1/2 half with energy <=1/25 at every point of the triangle. This is exact for a fixed affine selector, not necessary for the existence of any sparse half.

For integer numerator halves v_i with denominators n_i use a_i=n_i^2-25 v_i^T A v_i and signed c_ij=25 v_i^T A v_j-n_i n_j. Positive diagonal congruence removes all denominators without changing copositivity. In particular a negative cross excess must NOT be clipped to zero in the exact Schur test.

## Exact census

All 23,842,524 unordered triples and their eight original complementary-half selections were considered (safe early termination and prior budget certificates allowed). BigInt edge-accumulation implementation in verify-exact-triangles.mjs; input blobs ResidualPairs.lean 37fe5529810407acac306edff43554329c0faf57 and graph-audit.json ef3f1feb4972d4ad9a0465de1addb720d15e6273. The earlier common-pairwise and row-budget totals were reproduced exactly.

- Common pairwise compatible: 13,335,010.
- Prior row-budget certified: 12,541,285.
- Exact copositive affine selectors: 13,297,840 (756,555 additional).
- Common-pairwise but no exact copositive original selector: 37,170.
- 1,089,134 additional Schur tests.

Independent direct edge-list check of new example centers (0,1,228), selected halves (0,1,1):
a_i=(1095350,1811900,950900), c_ij=(-1262800,351100,1224600).
Pivot index 2 gives P=918297105000, Q=223290550000, T=-770839460000. The negative T certifies copositivity despite the failed row-sum budget. This check independently accumulates edges, not cached degrees. Full independent census and native replay still required.

## Native predecessor receipt

Run 49110490337, job 151068871000, exact head d8911b8c646c511c402a660028bccbd6499c585e, completed successfully. Actual logs show exact segment and triangle JSON comparisons passed, including 114108 segments and 12541285 row-budget triangles. All 27 axiom lines in the fresh compiler logs use only propext, Classical.choice, Quot.sound; six repaired affine declarations accepted. Artifact 16675250234 digest sha256:869c63943bc5dd69db6696cacc5372773725f0ebabed8922b8be9cd25c2c930f, 1471565 bytes; archive itself not extracted.

CopositiveTriple.lean adds the sufficient signed Schur complement inequality as a Lean candidate. No new kernel or registered cell claim until native replay and owner integration. Baseline 991/1006 unchanged.
