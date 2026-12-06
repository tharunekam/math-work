# No saturated invariant section in the residual (3,3,1) model

**Theorem.** In the regular ternary translation model on F3^7 with (v,k,m)=(2187,3,27) and an order-three linear symmetry of Jordan type (3,3,1), each of the nine invariant hyperplanes U_ell={h3=ell(t)} has at most 17 exterior orbit labels. In particular its number of short directions is at most 51+|Q intersect A|. This rules out *every* saturated section, not merely two simultaneous saturated sections. The case with no saturated section, and the unrestricted root MO 460505, remain open.

Inputs: CHART-NORMAL-FORM.md, LAYER-PACKING.md, SINGLE-SECTION-CENTRALIZER.md (adefb4b7d479eb3fc06e2abd7724237556703e44), and CAP-SECTIONS.md. No signed-construction interval is claimed or changed.

## A general exact incidence cut

For a multiset D of projective hyperplanes let c_D(p) count its members containing p, with multiplicities. The nonnegative short weights satisfy sum w(p)=108 and sum over the shorts in each hyperplane >=24. If |D|*24 > 108*b, then the short set must contain at least one point with c_D(p)>b. Indeed, if all c_D(p)<=b, summing the hyperplane inequalities gives 24*|D|<=sum c_D(p)w(p)<=108*b, a contradiction. This holds even for nonintegral nonnegative weights and does not require host enumeration.

The following three normal lists define such cuts. The first two entries in each have multiplicity 1 and the other 18 multiplicity 3. Include the three images under the fixed order-three transformation g, counted with multiplicity. Each multiset has size 168 and the cut threshold is 33, since 4032>3564. Equivalently evaluate each normal on p,g(p),g^2(p) and sum its multiplicity when the dot product is zero modulo 3. All normal numbers encode seven ternary coordinates in the order (a1,a2,z,j1,j2,t1,t2).

- For representative 0: 4,5,250,274,297,895,904,910,1137,1139,1150,1151,1155,1157,1379,1385,1390,1393,1399,1402.
- For representative 1: 4,5,250,274,297,814,823,829,1056,1058,1069,1070,1074,1076,1298,1304,1309,1312,1318,1321.
- For representative 5: 1,3,326,327,351,359,382,386,811,813,820,822,828,835,1142,1144,1160,1221,1229,1238.

For representative 0 use also the pullback of its cut by the invertible involution F(a1,a2,z,j,t)=(a1+2z,a2+2z,2z,j,t). The transformed multiset has the same size and threshold. There is no need to assume it is an automorphism of the putative geometry. These four cuts were discovered by linear programming on complete cap examples but the proof and enumeration use no LP, approximate arithmetic or solver statuses.

## Exhaustive extension search

By the six-representative theorem, normalize a putative saturated section to height zero and one of the six mask tuples in SINGLE-SECTION-CENTRALIZER.md. Number the representatives 0 through 5 in that table's order. The fixed cap consists of all four H points and the 54 exterior points in the saturated section, totaling 58. All 18 remaining exterior orbits must occur at one of the two nonzero normalized heights. Enumerate all 4*2*27=216 orbit labels and reject any whose three projective points together with the fixed cap fail the cap test. There are respectively 150,120,84,90,90,96 candidates.

For distinct projective points x,y the other two directions on their line are [x+y],[x-y]. Use this exact physical check to build the compatible-pair graph (the base plus both candidate orbits must be a cap). For every pair of compatible orbit vertices, record all other candidate orbits containing [x+y] or [x-y] for a point from each vertex. These forbidden triples, together with the pair graph, exhaust violations of the cap condition. A feasible selection is an 18-vertex clique containing none of these triples. The previous chart and layer bounds require at most 12 labels per chart and at most six in each layer, including the fixed labels.

For each of the four cuts all 58 fixed points have coefficient <=33, verified directly. In each relevant candidate pool exactly 36 candidate orbits have all three coefficients <=33. Every putative completion must contain at least one of the complementary candidate orbits, separately for each applicable cut. No cut is used in representatives 2,3,4. These are necessary constraints on the 18 selected vertices, not an assumption that the cut is satisfied by every arbitrary cap.

Two independent exact enumerations search this finite hypergraph. A greedy coloring of the pair graph gives an upper bound on clique size because any clique uses at most one vertex of each independent color class. Both implementations branch over the remaining vertices with the color-prefix bound, propagate the forbidden triples from each selected pair, and enforce chart and layer capacities. The C++ search starts with the full candidate pool and rejects a node if an unsatisfied incidence cut has no remaining witness. The JavaScript implementation instead first enumerates a mandatory witness for each cut, with a disjoint earliest-witness partition, and only then performs its clique search. Both compute their own physical point, pair and triple tables. The C++ orbit formula is explicit in the orbit parameter u; the JS generator uses the successive three g-images of the seed. Neither imposes any bound on the other eight sections, so the earlier two-saturated exclusion is not required.

| Representative | Candidates | Cuts | C++ nodes | C++ cut-pruned nodes | JS witness nodes | JS clique nodes | Surviving size-18 selections |
|---:|---:|---:|---:|---:|---:|---:|---:|
|0|150|2|2688|153|1519|4141|0|
|1|120|1|899|70|85|879|0|
|2|84|0|83|0|1|83|0|
|3|90|0|155|0|1|155|0|
|4|90|0|174|0|1|174|0|
|5|96|1|6924|2182|61|369|0|

All six C++ runs finished with limit=0, rootStart=0, rootEnd=216 and halted=false. The JS run has no cutoff and asserts no surviving leaf. This proves the theorem. No surviving cap satisfying the necessary weights was lost by an incomplete search. The earlier diagnostic class-0 root slot 6 contained 130,928 complete caps before these cuts; 130,815 passed a direct low-hyperplane obstruction, and all 113 others admitted the same exact 168-hyperplane certificate. That discovery experiment is superseded by the much shorter whole-class exact proof. The other classes' exploratory node-limited runs likewise are not used as exclusions.

## Reproduction and immutable evidence

Primary mandatory-witness verifier: verify-no-saturated-section.mjs, commit f2448d16a4950edac66d6b1234eb9e471cb748e1, blob 6afd9601e01a4a90acd57bfeefc5549484d6489d. Execute with Node, no external packages. It was executed in an exact JS runtime and read back verbatim.

Independent source: verify-no-saturated-section.cpp, commit 3798c06b4155d098cbe47739c329f0eb4a74ce13, blob 99cc4473b23dc690c52157f720bf56fda9883eac, SHA256 f79f35c0cbbdd3467fbcbf8c87a229680fa1bc8e72550edb3e29443071ecfbcb. The remote blob equals the local executed blob. Compiled using g++ (Debian 14.2.0-19) 14.2.0, command:

    g++ -O3 -std=c++17 verify-no-saturated-section.cpp -o verify-no-saturated-section
    for i in 0 1 2 3 4 5; do ./verify-no-saturated-section "$i" 0 0 216; done

The six commands exited zero. In every run leaves, complete, noncomplete, excluded, unresolved were zero (the search terminated before any size-18 leaf). Their exact stdout JSON hashes, in representative order, are:

    4ad306f71aca78ddb5e6594d2e1274bdc2f48a49381daf7ecb3fd184739f9833
    b7f255537463fa7f0d3dc27b6c678344874df97001eb171bb3da52d71a75186f
    58b743c3059d3a4db63e021be59925251f35f96646eb97e9662fecce3a0a58e9
    9d30496ecdbf506733f56871f5cf662fe8747a438e52b0af20c687b64144bb29
    ed5c73a02e6c2c13455b6df63af01945105d0bb43ede8c828f3d431d36f027d8
    9176ca22878a9e124b04344bf3909606e4717a658866c1a3cd37ab8ef09893d7

Next work: derive or exhaust the genuinely nonsaturated section profiles, or find an independent global obstruction. This is a complete finite conditional theorem, not a Lean-kernel acceptance or an upstream root submission.
