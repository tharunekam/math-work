# Q=428: no quotient cell has five outside positives

## Scope

Conditional regular ternary translation host model only, histogram (9,1,23,4), anchor outside R, weight-two point outside U, quotient distribution (3,2,2,2). Use the weighted inside roster and crossing labels of Q428-OUTSIDE-PHYSICAL-FRONTIER.md and the previous anchor and secant ownership reductions. This is not the registered theorem. No signed-Bose range or separate worker's reservation is changed.

**Theorem.** Every one of the nine affine cells of R/U contains at most four of the eighteen outside positive points.

Let R=F3^6, U=span(A1,A2,A3,A4), and write an outside positive as [p+r], r in R. Number the nine quotient cells by floor(r/81) in base-three vector coordinates. The twelve normalized inside records admit explicit linear isomorphisms to two covering representatives (listed below), preserving the distinguished weight classes, all six contained pair hosts, the signed physical outside candidate graph, all forced crossing labels, local point codes and remaining quotient profiles. All twelve records were independently replayed rather than assumed equivalent.

## Necessary subset and host tests

There are 48 compulsory two-inside crossing hosts, six one-inside hosts and twelve zero-inside hosts. Exactly 48+6*3+12*6=138 of the 153 outside pairs are used, so exactly 15 are unused. For any selected subset Z, let M(Z) be the union of pairs already forced unused by the contained/anchor ownership, projected triple dependence, and one-inside direction and affine-cell obstructions. The pair and triple implications follow from unique nonshort ownership and remain true on adding points. A compelled crossing pair cannot simultaneously be unused. The sum class r+t and projective difference class [r-t] of each used pair have capacity two (any two such pairs belong to the same host; pairs are disjoint by the cap). A difference class in F1, the set of 96 nonshorts owned by the 48 crossing labels, has capacity one. The 54 contained-host nonshorts F0 force their difference pairs unused. For counts c_s and d_q on the complement of M(Z), and b_q=1 on F1 and 2 otherwise, a further exact necessary inequality is

    |M(Z)| + max(sum_s max(c_s-2,0), sum_q max(d_q-b_q,0)) <= 15.

The maximum rather than the sum prevents double counting additional unused pairs. Compulsory host cells must also avoid unrelated selected shorts, anchor endpoints, their universal compulsory secant endpoints, and intersections of disjoint forced pairs. All these subset conditions are hereditary.

Fix one or more quotient cells, with exact selected rosters Z. For each of the 48 fixed inside pairs a,b, enumerate compatible outside pairs r,t with t-r=+/-a+/-b, and the affine cell W=r+span(a,b). W must avoid 0, all +/- inside positives, -r,-t. Its forced label, if any, must be a,b. Remove an option if EITHER endpoint is in a fixed cell but not in its roster. For each other selected u in Z, remove the option if W contains u, -u, or u+/-d for one of the nine universal inside neighbours d, or if [u] lies in its direction line. Test all hereditary subset conditions on Z union {r,t}. A genuine completion has at least one remaining option for each compulsory label.

For each A_i, its nine crossing hosts give a perfect matching on all eighteen outside positives. Restrict this matching to hosts incident with Z. Each vertex of Z must be covered exactly once; an option can cover two such vertices when they are in different fixed cells. The selected options use distinct labels and pairwise disjoint nine-point affine cells, since the corresponding hosts already share A_i. Exhaustively branch on an uncovered vertex using an exact coverage mask, rejecting label reuse, repeated vertex coverage and affine-cell intersection. Existence of a full completion implies existence of this restricted packing for each A_i separately. This is a necessary relaxation and does not assume global consistency between the four witnesses.

## Exhaustive certificates

Enumerate every local quotient code recursively by increasing signed vector index and hereditary subset tests. The independent C++ and Python calculations start from the frozen inside rosters and reproduce the local code sets, supported high codes and all relevant physical constraints. No six-point code survives the single-cell support and packing test, and the complete local enumeration has no larger code. The following counts are per inside record, for groups I={0,2,5,6,9,11} and II={1,3,4,7,8,10} (six records each).

    quantity                                      I          II
    signed outside candidates                     280        278
    local four-point codes                         3690       4060
    local five-point codes                         422        548
    local six-point codes                          2          4
    supported five-point codes                     280        198
    supported six-point codes                      0          0
    distinct-cell supported five/five pairs        32779      15645
    five/five passing hereditary tests              372        124
    five/five with every label supported            0          0
    distinct-cell supported five/local four pairs  881916     650576
    five/four passing hereditary tests              32826      15586
    five/four with every label supported            0          0

The two-cell tests exhaust every possible pair of such local codes, not only a heuristic subset. Every pair passing the subset test fails at least one compulsory label's domain. Thus if a cell contains exactly five points, every other cell has at most three.

Now fix a supported five-point code C in cell j. For each h!=j exhaust all exact codes in h of sizes 0,1,2,3 (including the empty code). Apply simultaneous fixed-cell support and the four restricted A matchings to C union that code. Let m_h be the greatest nonexcluded size, or -1 if none. If any m_h=-1 then no completion exists. Otherwise any completion requires 13=sum_{h!=j} n_h <= sum_{h!=j} m_h. Independent maximization for each h is a sound upper bound even when the separate witnesses are mutually inconsistent.

    Supported five codes per record               280        198
    At least one entirely impossible other cell   190        192
    Remaining finite upper-bound rows             90         6
    Maximum sum of eight other cell capacities    11         4
    Codes not excluded                            0          0

For group I the distribution of finite sums is {2:4,3:4,4:14,5:8,6:18,7:26,8:12,11:4}. For group II it is {1:4,4:2}. These results hold separately for each record. C++ constructs the maxima by explicit affine host scans and exact packing. The independent Python certificate checker reconstructs the graph, triples, quartets, options and subset tests using separate vector arithmetic, bitmask intersections and dictionary counts; for a finite row it exhausts every code exceeding the claimed upper bound, and for an impossible cell it exhausts every code including empty. It does not use the older capacity prefilter. Every one of the 2,868 supported five-point codes is excluded. The weaker version omitting matching packing left survivors and is not used. This proves the theorem.

The previous necessary occupancy lists had 197326/157882 profiles per record. The five/five and five/four filters leave 158224/141030. Eliminating all five-cells leaves 119002/113122, with independent exact full-list comparison. These are still only necessary profiles. A separate exhaustive single-four-cell check excludes 276/594 local four codes (5220 across all twelve records), leaving 3414/3466 per record. Independent bitmask replay confirms every exclusion.

## Explicit covering maps

The two representative inside records use A=(1,3,9,27), y=81, common nine rays (94,112,134,253,263,362,374,449,423), common first three T=(159,473,430), and final two T=(274,330) or (274,460). Their six contained pair hosts are specified by (A index i,A index j,b,c), zero-based:
    (2,3,94,112), (0,2,253,263), (1,2,362,374),
    (0,3,134,159), (1,3,449,473), (0,1,423,430).

In the following table C gives the six column images of the standard F3 basis encoded as integers. Each C is invertible and fixes y. The first index is the representative (0 or 1), the second the target record.
    0 0  1 3 9 27 81 243
    1 1  1 3 9 27 81 243
    0 2  3 1 9 27 81 706
    1 3  3 1 9 27 81 706
    1 4  1 3 9 27 81 486
    0 5  1 3 9 27 81 486
    0 6  3 1 9 27 81 463
    1 7  3 1 9 27 81 463
    1 8  1 3 9 27 81 359
    0 9  1 3 9 27 81 359
    1 10 3 1 9 27 81 602
    0 11 3 1 9 27 81 602

Map outside signed vectors linearly without projective renormalization; normalize the inside ray images only. Direct independent scalar calculation verifies all maps on the weighted sets, six hosts, all local codes, supported five/four sets and full quotient occupancy profiles. The corresponding quotient permutation is induced by C on R/U. Future conditional searches may use the two covering representatives, while retaining original coordinate maps for certificates.

## Receipt and remaining scope

Full local source/reproduction archives contain the frozen rosters, C++ standalone reconstruction, independent Python capacity certificate checks, exact capacity rows, full four-code status tables, exact profile lists and source hashes. The primary scientific result is the above conditional exclusion; further source and receipt files are separate from this compact mathematical note. No Lean-kernel acceptance or root theorem is claimed. Branch history was reconciled through W102 head 6d56a72625f1af2efd94034c12c1e7f054589eff, which records a distinct eighteen-point obstruction. The central registry still showed the matching expired generation 16 and guarded renewal 47776755017 queued; no competing registry write was made. No new reservation or hosted predecessor request was issued. The remaining Q428 cases have maximum quotient occupancy four and need actual joint outside completion or further contradictions.
