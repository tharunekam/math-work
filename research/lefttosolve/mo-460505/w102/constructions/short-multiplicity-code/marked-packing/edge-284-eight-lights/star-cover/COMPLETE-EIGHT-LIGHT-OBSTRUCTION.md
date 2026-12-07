# The square-284 eight-light family cannot occur

Fix a weight-twelve pivot in a regular ternary model. Suppose the counts of the other positive short directions of weights 1 through 4 are (8,4,20,5). The 22 physical cores in the preceding reduction all lead to contradictions. Their 752 admissible pivots split into 517 explicitly verified projective symmetry classes. Every representative fails to support the forty required single-maximum planes.

## Why covering these 22 classes suffices

The source census fixes five weight-four maxima, eight weight-one directions and four weight-two directions. Every pair of maxima appears on one compulsory host. The ten double-maximum hosts contain three additional weight-three directions. Their earlier signed-incidence and space tests give a complete list of 22 core classes. This input is fixed at 91dfc6564889b840f837d868d822af12f8b231c5, following the 58-to-22 reduction at ecda6d41c9ed71d5ce5cabb84c9a497ecbc21868. The exporter authenticates all 23 Git blobs, including the source index. It regenerated the identical 43,180-byte table from actual coordinates.

A maximum occurs on twelve nonpivot host planes. The three other short directions of each are positive, since all weight-zero shorts are already on their unique pivot plane. Distinct hosts through the maximum have no second common point. The twelve sets of three therefore comprise all 36 other positive directions. Four of the twelve planes are already fixed by the other maxima. The remaining eight must cover every mate they have yet to meet, including all seventeen as-yet unchosen weight-three directions. This applies simultaneously at the five maxima.

For a trial pivot, each ordinary direction on its secant to a known mark belongs to a pivot plane. It cannot also be an ordinary direction of any specified nonpivot plane or of a secant that a maximum has yet to place. Applying this and the cap condition to every point of PG(6,3) gives the 752 possible core/pivot pairs. The explicit projectivities in pivot-orbits.json preserve each weight class, the double planes and all potential new directions. They reduce the pivot count to 517. The scalar program verify-core-pivots.py checks invertibility, each action and the complete covering by orbits.

## The finite obstruction

For each representative, enumerate the possible four-point caps of a single-maximum plane. When such a cap is chosen, its nine other projective points belong exclusively to that host. The three mates also require their own remaining maximum incidences and their pivot lines. A missing mate slot invalidates the branch. The finite recursion always branches on every permitted quadrangle through its chosen required slot. The simultaneous requirement of exactly eight single planes per maximum and seventeen additional positive marks gives the finite stopping conditions. STAR-SEARCH.md and EXTRA-POINT-CHECKS.md give the precise rejection rules and their geometric justifications.

Across all 752 physical inputs, independent generation by signed four-ray dependence and by enumerating all 11,011 projective planes through each maximum produced identical lists set for set. In total they compared 14,132,901 quadruples. On the 517 representative searches, the exported complete record covers 14,967 initial alternatives, 10,982,090 recursive nodes and 6,675,734 terminal nodes. No root reached the required forty planes or returned a budget cutoff. The uncompressed archive has SHA-256 9c856554978c34f2b12d9469a30849f8c16276786049da147da1e58233167c38.

A separate 710,758-clause Boolean encoding of core 20 and pivot 1046 also refutes each of its eleven alternatives for the required incidence between maximum index 2 and mate 27. An independent RUP verifier checks 63,399 learned clauses using 727,019 unit propagations and reaches the empty clause under each alternative. The companion replay regenerates the geometric choices and the Boolean formula before reading the proofs. It does not invoke a SAT solver. This proof covers that particular pivot independently of the star-search recursion.

As a positive control, core 1 with pivot 1171 supports a 35-point cap, its ten original double-maximum hosts and seven additional single-maximum hosts through 1160. Each selected plane and every prescribed secant were checked directly. These explicit partial structures help distinguish the joint 40-host obstruction from a failure to realize an individual plane.

## Reproduction

From this directory, the following commands check the original data, the finite cover, the generator comparison, the displayed positive control and the independent Boolean proof. The full 517-search replay also requires a C++17 compiler.

    python3 rebuild-physical-family.py cold-all22.tsv
    python3 replay-eight-light-cover.py --generators
    python3 replay-eight-light-cover.py --full
    python3 validate-positive-control.py positive-35-control.tsv
    python3 replay-boolean-proof.py

The first command accepts --directory followed by a local copy of the 23 original core-graph files. All other commands use the frozen local mathematical data.
