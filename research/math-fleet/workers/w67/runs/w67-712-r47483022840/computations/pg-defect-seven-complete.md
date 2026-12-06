# Seven missing PG triples: complete native exclusion at size 69

## Inputs and completeness

The exact eleven-pair cap-union maximum is 180: the same executable from pg-eleven-pair-budget.md excludes slack 17 (8,090,515 nodes) and attains slack 18 (6,025 nodes, explicit witness in stdout). Pair transitivity and the monotone-cost packing argument are recorded there. Hence the earlier seven-defect budget of at most twelve extra old triples remains valid.

Let D be the seven missing core triples of a putative fourteen-point five-cover with at most 69 total triples. Let E be its non-PG old triples, so |E|≤12 and the link budget is 24−|E|. For every six-subset S of D, every five-set whose PG triples are all in S also has all its PG triples in D. Thus E covers the old rows for S. The completed six-defect old-row screen (pg-defect-six-packing.md) says that S must be in one of the four surviving orbits, represented by bit masks 119, 16439, 278579 and 540723. We use only the old-row screen, not the stronger six-defect exclusion, which would not itself transfer to seven defects.

Generate the 5616 projective transformations using independent projective column representatives and the two independent nonzero relative scales. They act as permutations of the 13 points and 52 collinear triples (checked by the program). Their action yields exactly 4290 allowed labelled six-sets. Every feasible D is obtained by adding one index to one such set, and must pass the test that all seven of its six-subsets are allowed. All 197340 extensions (181896 distinct sets) were considered; the 1872 surviving labelled sets form exactly two projective orbits, represented by 16503 and 278583, of sizes 468 and 1404. The enumeration and disjoint coverage checks are explicit; it does not assume that the six-subset criterion is sufficient.

For each representative, build the 78 or 79 uncovered old five-sets. Enumerate all raw extra-triple prefixes of length at most twelve by branching on an uncovered row; each feasible completion must contain a triple covering that row. The mask oracle is used only to exclude impossible residual old-row problems. Its distinct maximal masks, top-gain upper bound, greedy disjoint-support packing and residual dominance rules are justified in pg-defect-six-packing.md. The oracle does not constrain which actual triple may be chosen in the prefix. Every selected triple hits a previously uncovered row, so no repeat can occur. Thus every putative cover has a terminal prefix among the enumerated paths.

There are 30 and 18 terminal paths respectively (possible repeats of unordered families). Every terminal path has length exactly twelve, hence saturates the extra budget. None is pair-compressible with seven saved selections. For each, form all old four-sets not containing a retained PG or chosen extra triple; those are exactly the rows that the link pairs must hit. A cover with at most 69 triples would need a link with at most twelve pairs. The residual-link solver tries every pair contained in the first uncovered row, quotienting only equal or dominated residual masks; top-gain and disjoint-support packing are sound lower bounds on needed selections. It caches failure only after exhaustion and has no resource cutoff. All 19,284 residual-link nodes (10,662 + 8,622) give zero feasible links.

Therefore, conditional on the previous native cap bounds and six-defect classification, every fourteen-point five-cover retaining at least 45 of the 52 PG triples needs at least 70 triples. This remains a restricted finite result, not an unrestricted extremal bound, an exact limiting density or a root proof. The finite enumeration is not yet kernel-registered.

## Exact reproduction and receipt

All source and stdout bytes below are in bc305201bef55950b77fafeaf3427492f5a8d67a and were independently read back with matching Git blob hashes.

Compiler g++ (Debian 14.2.0-19) 14.2.0; each compile and completed execution exited 0. No cutoff was used in the final orbits or prefix computations.
```sh
g++ -O3 -std=c++17 w67_pg_pair_budget.cpp -o w67_pg_pair_budget
{ ./w67_pg_pair_budget 11 17; ./w67_pg_pair_budget 11 18; } > w67_pg_pair_budget_exact.stdout
g++ -O3 -std=c++17 w67_pg_seven_orbits.cpp -o w67_pg_seven_orbits
./w67_pg_seven_orbits > w67_pg_seven_orbits.stdout
g++ -O3 -std=c++17 w67_pg_seven_prefix.cpp -o w67_pg_seven_prefix
./w67_pg_seven_prefix > w67_pg_seven_prefix.stdout
```

| File | Git blob | SHA-256 |
| --- | --- | --- |
| w67_pg_pair_budget_exact.stdout | d9c4d265dc81ee477e1703de90e4e7cb88cc95b5 | f1f0e2d638153b853c5fa56452c95b256c38da44371ab31922d8fd03127549d5 |
| w67_pg_seven_orbits.cpp | aebfeab48587f6b1e426edab3e2c6ff48fc66152 | f749d6b70c91dba4a4f55874c36cafb9eb820a5853f3768e4b5156b2c673f110 |
| w67_pg_seven_orbits.stdout | 993bc4bd88a7beef5d05b605e4fedb6f25588338 | 268a6bfbbb38dc7e626fb0825962dd1ffce4ff65ffad496ef889c178e43a2689 |
| w67_pg_seven_prefix.cpp | cc3f46792b9a80b344f5033928b33eaa835feb53 | 8a5f61e54d78fbf73f5518c4d6bf914ce6ff7035a034905f8177d8c265de8929 |
| w67_pg_seven_prefix.stdout | 6c58b8a444285c517ff3472c307aaa5c29a01700 | b68fde623930dc64ccfc576f1f05f6a409d1f9d6c69436c09d91d99f6f66c773 |

The exact eleven-pair source is the previously archived w67_pg_pair_budget.cpp, blob 83cf5510f4abad80effbfbc2d885ee6a10244dd8. The earlier slack-20 witness and slack-16 exclusion are archived separately. No Lean axiom audit is asserted for native computations.
