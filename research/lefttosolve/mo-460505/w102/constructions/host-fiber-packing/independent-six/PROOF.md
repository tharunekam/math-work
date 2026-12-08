# Independent-six matching components and modular Gram obstruction at Q=428

Scope: conditional regular ternary translation host model with histogram (7,7,17,6), anchor weight 12. This is not the unrestricted MO 460505 existence theorem. Dependencies: Q428-UNIVERSAL-RANK-AND-CIRCUIT.md (c440c53d02db765e44fa409d6ea5c331e83c7f2e), HYPERPLANE-ROSTER-AND-QUOTIENT-CODE.md (46f4e363c5f9cb762d9737d9d6cf91d4a29a7659), and the six-circuit exclusion (082b9e0d750bbf0059f725557cdc2751611f563e). Use A,L,Y,T for weights 4,1,2,3 respectively. All six universal A are now independent; choose their vectors as the first six basis vectors of F3^7 and put U=span(A).

## 1. All fifteen pair hosts have exactly two A

The earlier incidence bound gives no four-A hosts and at most two triple-A hosts. Every L not on a triple-A host uses three double-A hosts, whose labels are a perfect matching of K6: its three residual hosts must meet all six A. Different such L have distinct matchings, because three distinct hosts cannot share two points. Each pair label occurs at most twice.

If there are two triple-A hosts sharing an A, that A has only one remaining pair label. At least five L are on neither triple host, forcing at least five L on this pair host, impossible. If the triples are disjoint, remaining pair labels are precisely K3,3. Any L on just one triple host has two residual hosts left and three A-neighbors from the other triple. It cannot use a pair host meeting two of those three A, since their pairs are already on the other triple host. It cannot meet an A from its own triple again. Thus it cannot meet all six A. An L on both triple hosts is impossible because the spans of disjoint independent triples meet only at zero. Consequently all seven L would require distinct perfect matchings of K3,3, of which there are only six. This excludes two triple hosts.

If there is one triple host, an A on that triple has only three other pair labels, at most six L slots. Thus one L must be on the triple host. The remaining six L have perfect matchings, each pairing every one of the first triple A with a member of the complementary triple. They must be the six distinct perfect matchings of K3,3. Their graph of shared pair labels is connected. Section 2 exhausts all of its 4^5 tree difference assignments, including interior and exterior placements, and finds no relation-consistent assignment for any root. This excludes one triple host.

## 2. Exact signed relation enumeration

For any component of matchings joined by shared pair labels, a shared label e={i,j} gives a quadrangle of shorts A_i,A_j,L_s,L_t. Thus nonzero representatives satisfy L_t = +/- L_s +/- A_i +/- A_j (all relation coefficients nonzero). Along a spanning tree orient child representatives so that the coefficient of the parent is +1. Write the oriented L vectors as r+d_s with d_root=0. Each tree edge has four possible differences in D_e={+/-A_i +/-A_j}. All remaining edges require either d_s-d_t in D_e or 2r+d_s+d_t in D_e. If the first fails, the second restricts r to the four choices d_s+d_t-D_e in U. Intersect these root restrictions. If every first test passes, all 729 roots in U are included, plus an exterior representative r=e7. All exterior roots are equivalent under the linear change of complement fixing A; tree orientations give the common nonzero quotient coordinate, normalized to one. Thus there is no missing sign or interior root. Projectivize only after these tests.

For the zero-triple branch the eight S6 orbits of seven distinct matchings of K6 with multiplicity at most two account for all 1,380 labelled choices. Their component partitions are (7) or (6,1), as in the earlier circuit census. It suffices to test the largest component, leaving the singleton unconstrained in the latter case. The C++ implementation uses a reverse DFS spanning tree and all signed tree assignments; Python uses a greedy spanning tree and independent coordinate sign changes to count equivalent signed assignments with multiplicity. Each sign of an active basis coordinate can be chosen independently, so normalizing the first nonzero occurrence in its delta column to +1 and weighting by 2^number-of-active-columns covers the full signed census. For the one-triple relation-only test Python enumerates all tree assignments directly.

## 3. Physical necessary tests

Check the cap and distinctness of the A and component L. For each pair label, all secants between its known short marks give compulsory nonshort endpoints, each owned by that label; the A-A secants for missing labels are included as well. Reject distinct-label collisions. Every represented pair host equals span(A_i,A_j,L_s), contains exactly its prescribed known A and L marks, and contains no nonshort whose owner is a different label. Each two distinct such hosts intersect in at most one projective point; a common point must be a short since nonshort ownership is unique. Add every intersection to both required short sets. Each required set must be a cap of size at most four. This allows an unknown shared short and makes no assumption about whether it is Y or T.

Both programs reject every interior placement of the largest component in all eight orbits, and completely exclude four orbits with total 660 labelled matching sets. Exactly four orbits, 720 labelled matching sets, remain at this level. The remaining largest component has at least six L outside U. The three connected orbits have all seven outside. The independent implementations agree on cap, secant and physical survivors by orbit (the representatives and tree choices differ). Raw pre-cap relation assignment counts in one orbit differ because the tree orientations of degenerate, non-cap assignments are not unique; neither proof relies on that count.

Python representatives (indices in its recursive matching order):
    orbit size   component size  interior physical  exterior physical
    120          7               0                  0
    180          6               0                  0
    180          6               0                  0
    180          7               0                  0
    360          7               0                  320
    180          7               0                  64
    60           6               0                  64
    120          7               0                  1536

The row counts refer to signed tree assignments for one representative per orbit, not globally inequivalent designs.

## 4. Modular Gram obstruction and next frontier

For a connected surviving component the complete A and L sets are known. The hyperplane identity W(H)=24+3C implies sum_s w(s) f(s)^2=0 over F3 for every linear form f; polarization gives G=sum_{a in A,l in L} vv^t=sum_{y in Y} vv^t. There are exactly seven Y, so if B is their 7-by-7 column matrix, G=BB^t. In particular a full-rank G must have determinant 1 in F3. Both independent programs calculate the Gram matrix and eliminate the 192 signed rows with determinant 2 in the last connected orbit. Every remaining connected row has rank exactly six. In that case B is singular and rank(B)>=rank(G)=6, so rank(B)=6 and im(G)=im(B); all seven Y must lie in the uniquely determined hyperplane im(G), and span it. This is an additional strong condition not assumed during the physical census.

The connected orbits retain 320, 64 and 1344 signed rows, respectively. The six-component orbit retains 64 signed partial rows; its seventh L is not determined and no Gram restriction from the complete L set is yet claimed. These are necessary partial rosters only.

The optional anchor test enumerates all projective candidates p outside the known residual footprint, including the A-A secants of unrepresented hosts, with every anchor secant to a required short disjoint from that footprint. The two implementations agree on all anchor-pair counts before Gram filtering. None of the surviving exterior signed rows is eliminated by this particular anchor test.

## 5. Reproduction and ownership

Commands (all completed successfully):
    OPENBLAS_NUM_THREADS=1 python verify.py
    g++ -O3 -std=c++17 independent.cpp -o /tmp/w102-independent-six
    /tmp/w102-independent-six
    g++ -O3 -std=c++17 gram.cpp -o /tmp/w102-independent-six-gram
    /tmp/w102-independent-six-gram

Python 3.13.5 / NumPy 2.3.5 and GCC 14.2.0. Source SHA256:
    1ba9f62840684d8bdf7fce2c6aff5fd2d8883499e6d6fe18298af3a48dfc8363 independent.cpp
    c76a9e79cd5d342c0a7cb97ce909b4462c36a868ea167e01ca2f6efd4d787520 verify.py
    a64229e1691f70f53eefdc2620588488c264842229db8a7f3b286f6fb7511689 gram.cpp

Exact executed source blobs, read back from W102:
    5ef4c7dff8fe7fdeb5a636ed529e5e1165294d5a independent.cpp at 8c3e309ceae0c9eb284a0450a9999f377f4e5a6a
    8325ec321510843a82ab95721732a3d07e8b9327 verify.py at 49c4a4f6bdc059b36923e3456bf4196317897251
    b051511b3985d96d1885db1e8e5fae03e425876c gram.cpp at dfe3baa53d4eb6ba234a2d9ccbecbf6f9bdac42f

Exact stdout SHA256:
    12d51e11b8073a95060aa5be292bfc50553215027a010ae361fd75e5ad65208c independent.log
    a69eb980f2e2bbf27723c9b115ec005e4e6efec2961138ed10043e338697b947 primary.log
    7092d040d13d1dbf7feb76926b08d653d449824936074f4c6b9b1091d0a7480e gram.log

The central control was read at revision 4706, blob 2c0b7e95a41a469bcf82cfd9e94130a783076b8d: matching owner w102-geometry-continuation generation 16 expired at 2026-12-07T09:29:00.032291Z. Legacy revision 1782 has no active lease or publish intent on mo-460505. The existing guarded renewal job 47776755017 is queued and the constructive successor 47651743814 has three completed waves and a queued fourth. Earlier census 47505631486 is completed successfully; continuation control requires a productive fourth-wave receipt before a manifest. No competing lease write, overlapping reservation or premature resumption request is made. Public problem https://lefttosolve.com/p/mo-460505 remains open. Authenticated browser/desk was unavailable, and no public desk note was posted. No new Lean-kernel acceptance, registered root proof, submission or merge is claimed.
