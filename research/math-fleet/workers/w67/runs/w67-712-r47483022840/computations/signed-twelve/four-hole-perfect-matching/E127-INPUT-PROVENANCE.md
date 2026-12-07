# Three disjoint holes on twelve points

Every admissible E127/H3 template on twelve vertices whose holes are disjoint has codegree at most six between its three hole-isolated vertices, outgoing row size at most five at every vertex, and at least one arc on every four-point set.

## Prior bounds

The complete low-hole caps are E11 at most 95 for H at most two and at most 96 for H at most three. The ten-point caps with one, two and three holes are 69, 70 and 72. They are recorded at

`research/math-fleet/workers/w67/runs/w67-712-r47483022840/computations/signed-twelve/low-endpoints/`

in commit 4721137379bee4104e0dbc12f79b0d9bd7b6c443. The tree is e0f33a4faf2281b58c49aee56db58d2a71861c60, README b50687677e9a49aabd4b3757a6d84ae33f867939, and bound table 6c85c93f8203df286e3919b1b08be59d83f429da.

These caps force ordinary degree 32 at the nine supported vertices and 31 at the three isolated vertices, since the lower bounds sum to 3*127. Pair-deleting the corresponding vertices bounds ordinary codegrees by 7 within a hole, 6 between different holes, 6 between a supported and isolated vertex, and 7 between two isolated vertices.

## Deficit and row argument

Let h_ij indicate a pair inside a hole and put delta_ij=6-(c_ij-h_ij). Every deficit row sums to four. All entries are nonnegative except isolated pairs, where the lower bound is minus one.

If u points to v and its outgoing row has size d, at least d-1 triples on uv are forks. Thus
delta_uv >= d-5+2*h_uv.
At a supported vertex, d at least six would exceed its total deficit four. Supported rows therefore have size at most five. At an isolated vertex at most two deficits can be negative, so d at least seven would give deficit sum at least d*(d-5)-2, again too large. Isolated rows have size at most six.

An isolated row of size six forces both exceptional negative deficits to equal minus one, at the two isolated vertices outside the row. Both corresponding codegrees would equal seven.

## Exhausting codegree seven

If isolated vertices a and b have codegree seven, their double deletion K has E72/H3 on ten vertices with three disjoint holes and a unique remaining isolated vertex z.

Restoring a gives G=H-b with E96/H3. The new vertex is hole-isolated with ordinary degree 24. Every old supported vertex has degree at least 26 in G, and z has degree at least 24. The new ordinary link degree is at most six at a supported vertex and at most seven at z.

There are no new holes. A disjoint incoming set I and outgoing set O therefore satisfy
sum(outdegree(i) for i in I)+choose(|O|,2)=45-24=21.
The row bounds already proved apply after restoring a, and |O| is at most six.

The input archive ce274ab4d32122a23f21c290be3919c659295ad3 contains the complete 1454 ordinary E72/H3 parents and 3989 directed assignments with an independent native completeness replay. It was published at commit 8001c81036f710ee65fb8a9db27a3bdd49dfc767 under

`research/math-fleet/workers/w67/runs/w67-712-r47483022840/computations/signed-thirteen/five-holes/double-pair/signed-thirteen-five-hole-double-pair.tar.gz`

Input incidence words are indexed by lexicographic triples i<j<k. All 3989 assignments were directly checked against all 120 triples and for opposite arcs. Exactly 2299 assignments on 792 ordinary types have three disjoint holes.

The first search visits 2354176 incoming masks and 1062138 compatible incoming/row-size pairs. It finds 2486 degree-compatible attachments and zero tetrahedron-free E96 children.

The second search explicitly visits all 135753651 disjoint incoming/outgoing choices. Of these, 8954605 have the required fork count and 2486 satisfy the degree conditions. Each child was reconstructed from all eleven rows. Every child has 96 ordinary triples and contains an ordinary tetrahedron. Per-orientation candidate counts match the first search exactly.

Codegree seven between isolated vertices is therefore impossible. All deficits are now nonnegative, and the first deficit argument applies at every vertex. Every outgoing row has size at most five.

The proof that every four-point set contains an arc is in BLANK_FOUR.md, with its complete small arithmetic replay in blank-four.js.

## Reproduction

Run `node verify.js` to recheck all inputs, repeat both new searches, and repeat the small arithmetic verifier.

The native orientation census can be repeated with
`g++ -std=c++20 -O2 enumerate.cpp -o enumerate`
and
`gzip -dc parents.txt.gz | ./enumerate 10 45 regenerated.tsv`.
Its original successful native commands, versions, hashes and outputs are preserved in antecedent-receipt.json.

The new searches completed in the JavaScript V8 code-mode runtime during the executor outage. Native Node shell replay and Lean formalization are pending. The underlying E127/H3 disjoint-hole endpoint remains open under these strengthened constraints.
