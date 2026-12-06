# Six-subset old-row screen for the eight-defect budget

For a putative 14-point 5-cover with at most 69 triples and exactly eight missing PG triples, the joint cap exclusion at 11 pairs and 14 extra triples improves the extra budget to 13. The previous budget-12 hereditary screen cannot be used at budget 13. Here we independently classify the six-defect old-row subproblems at the larger budget. This is only a necessary filter, not a complete eight-defect exclusion.

A five-set is an uncovered old row for missing set D exactly when its nonempty set of PG triples is contained in D. If S is a subset of D, all rows for S are rows for D. Therefore the actual extras cover the rows for every six-subset of D. The 5616 projective transformations preserve the core and noncollinear triples. Enumerate all six-subsets in increasing integer mask order and mark their orbits by the colex rank sum C(i_j,j), j=1..6. The source checks disjointness and the full 20,358,520 labelled masks in 4,178 orbits. Seven orbits, totalling 8736 labelled masks, admit an old-row cover with at most 13 extras. The remaining 4171 orbits are excluded.

The existence solver uses distinct maximal nonzero incidence masks: any dominated mask may be replaced by a containing mask. The sum of the largest b residual gains bounds the coverage by b distinct masks; selected masks never cover a still-uncovered row. The disjoint-support packing chooses rows with no common incident mask, hence each needs a separate mask. At a branch on an uncovered row, every covering completion includes a mask hitting that row. Equal or dominated residual projections can be discarded for existence only. Failure memoization is sound by induction in the remaining budget; cutoff propagates immediately as unknown, never cached as failure. No class reached the cutoff in the final run. All these reductions apply to the relaxed old-row screen and do not classify actual extra prefixes or residual links.

Executed with g++ (Debian 14.2.0-19) 14.2.0:
```sh
g++ -O3 -std=c++17 w67_pg_six_budget13.cpp -o screen
./screen 13 100000 > w67_pg_six_budget13.stdout
```
Compilation exit 0; final execution exit 0, 1554518 nodes, unknown 0. Source SHA-256 c0a793e911aeebc7210b4122e921396a22e8ede7abffb5caed34f0c8b91814e8; blob 2b5d47ae5b99c67b7e95f35053d0c931cb3b7f16. Full final stdout SHA-256 5eaa1e27ad52fdb9401cd45012aecdbd9d9efa1e0bb054cc6a6d7dc4dd7cd2c5; blob e9375b673b7372db7fa97a4b8014de8648c58b89. A prior pilot at limit 2000 exited 0 with 4018 excluded, seven feasible, 153 unknown; superseded by the complete run (pilot stdout SHA-256 6d8ed98c4eefe4ee888ff633eff8e72ca75269ab50607d7a83f874c9f3021af6, not separately archived).

Next: enumerate seven- and eight-set extensions passing the hereditary condition; screen them at budget 13, then enumerate concrete prefixes and residual links. The finite computation is not kernel registered and does not establish the global extremal bound or a root solution.
