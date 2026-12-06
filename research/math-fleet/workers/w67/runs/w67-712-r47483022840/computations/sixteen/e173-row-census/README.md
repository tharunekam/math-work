# Kernel certificates for the 13-colour E173 orientation census

The source ordinary roster consists of 1,461 thirteen-colour hypergraphs. The 10,266 admissible directed assignments with at least 97 forks are the same assignments found by two independent native searches. Every one has 98 forks, 57 arcs and 15 exceptional triples. The direct case exports cover all vertices in a specified source order. Each ordinary record contains the complete thirteen-by-thirteen array of links. Each directed record contains thirteen destination subsets.

The generated Lean set has a 122-page ordinary and directed corpus, an aggregation in eleven groups, a final collection theorem and two general support modules. Each ordinary record is checked for 173 increasing triples and the absence of a tetrahedron. Every supplied direction assignment is checked for absence of opposing arcs, fork freedom on ordinary triples and exactly 98 forks. Independently, the search completeness theorem states that any asymmetric direction assignment respecting every ordinary link and having at least 97 forks belongs to the supplied finite roster. The last module checks that the ordered ordinary identifiers are exactly 0 through 1460 and that there are 10,266 assignments in total. The prior ordinary enumeration, which identifies these graphs from the larger set of 13-colour tetrahedron-free ordinary graphs, has its own native input hash and receipt.

For each source colour, a finite recursion lists its independent subsets, omitting every forbidden pair of destinations. A local fork cap and the total slack rule out subsets too small to contribute to the threshold. Fixing a retained row removes reverse destinations in all remaining rows. A second pruning test maximizes the fork count of each remaining row independently. Two conflicting candidate directions lead to complementary subproblems in which each of those directions is excluded. In a legitimate orientation at least one exclusion holds. Fuel exhaustion discards no assignment. These arguments are proved in DirectedRowCensus.lean. DirectedCensusData.lean parameterizes the exact local and global Boolean checks for each concrete record.

## Native reproduction and regeneration

The two input files are the ordinary13-h16.txt roster and conflict-rows.tsv from the earlier E173/h≤16 orientation packet. The native semantic rehearsal with the conflict tester enabled on all records visits 2,649,996 ordinary row nodes and 18,715,528 conflict-oracle nodes. All 1,461 counts match the complete independent native enumeration. The Lean candidate uses the simpler zero-fuel variant for the 398 cases of slack one or five. The other 1,063 use 156 units of fuel, at most one per directed bit on thirteen vertices.

```sh
g++ -O3 -std=c++20 -march=native scan.cpp -o scan
g++ -O3 -std=c++20 -march=native scan_fuel.cpp -o scan_fuel
./scan ordinary13-h16.txt conflict-rows.tsv 2500 > cost2500.tsv
./scan_fuel ordinary13-h16.txt conflict-rows.tsv 100000 156 > cost_fuel.tsv
python emit.py ordinary13-h16.txt conflict-rows.tsv cost_fuel.tsv full
python package.py full
```

The full checker request names all 136 source blobs. Each page can also be checked in a three-module request from the requests directory. All finite computation proofs use `decide +kernel`. The native CPU result and file commitments establish the reproducible candidate; a successful runner receipt is needed to establish Lean kernel completion.
