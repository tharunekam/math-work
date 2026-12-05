# All six-cube maximizers

There are **122 cube-isomorphism classes** of 132-edge square-free subgraphs of \(Q_6\), comprising **3,375,360 labelled graphs**. All meet every coordinate square. Among them, 93 classes (2,908,160 labelled graphs) meet every square in an odd number of edges. The other 29 classes also have squares with exactly two edges.

| Squares with exactly two retained edges | Classes | Labelled graphs |
| ---: | ---: | ---: |
| 0 | 93 | 2,908,160 |
| 8 | 6 | 276,480 |
| 24 | 8 | 72,960 |
| 32 | 2 | 23,040 |
| 36 | 11 | 71,680 |
| 44 | 2 | 23,040 |

The six directions have between 20 and 25 edges. The vertex degrees lie in \(\{3,4,5\}\). One class has 56 degree-four and eight degree-five vertices. Four classes have three degree-three, 50 degree-four and 11 degree-five vertices. The remaining 117 classes have four degree-three, 48 degree-four and 12 degree-five vertices.

## From marked facets to unmarked graphs

The exhaustive facet argument in *q6_dense_proof.md* leaves 464 feasible relative placements at 132 edges. For each placement the enumeration mode considers all \(2^{16}\) subsets of the even sites of the five-dimensional base, then all odd subsets of exactly the required size among their available neighbors' complement. Each feasible six-cube is represented in the resulting 466 distinct triples. The different facet-size pairs give 57, 84, 139 and 186 triples, respectively. Each literal reconstruction has 132 edges and meets all 240 squares without filling any.

The full symmetry group of \(Q_6\) consists of \(6!\) permutations and \(2^6\) translations of the coordinates. For a remaining triple *q6_extremal_orbits.cpp* applies all 46,080 transformations, records the least hexadecimal 192-bit mask, counts the transformations fixing the starting graph, and removes all input graphs in the orbit. Its labelled multiplicity is 46,080 divided by the stabilizer size. The results in *q6_132_classes.txt* include every canonical mask, orbit size and all face, degree and direction counts.

The Python verifier uses a different enumeration. It reconstructs the full graph from its vertices and traverses its orbit under one unit translation and the five adjacent coordinate swaps. These generate the full group because conjugating the translation by coordinate permutations gives every unit translation. The checker compared all 3,375,360 labelled images with the class records, covered the 466 input triples, and verified the numeric minimum and recorded histograms independently.

## A second labelled count

For a triple write \(A\) for its fixed bottom representative and \(s\) for the number of minimum-size directions of its six-cube. Give it the weight
\[
 \frac6s\,|\operatorname{Orb}_{Q_5}(A)|
 \begin{cases}
 1,&\text{the two facets are isomorphic},\\
 2,&\text{otherwise}.
 \end{cases}
\]
With the distinguished least direction fixed to the last axis, each labelled placement of \(A\) contributes equally by conjugating the whole six-cube. The rule ordering the two facet classes accounts for the factor one or two according as the two classes coincide or differ. There are six choices of distinguished direction; each labelled graph occurs once for each of its \(s\) minimum directions. Thus the displayed sum over the raw triples counts unmarked labelled graphs without computing a single six-cube orbit. It gives the same 3,375,360 and agrees by number of tied minimum directions. The computation is in *q6_marked_count.py* and *q6_marked_count.txt*.

## Reproduction

Use the five-cube generator and merger from *q6_dense_proof.md* to build the input catalogue and compile the merger. The following commands reproduce the complete six-cube catalogue.
```bash
./q6_dense_merge q5_dense_reps.txt --enumerate-132 > q6_132_raw.txt 2> q6_132_raw.receipt
g++ -std=c++20 -O3 -Wall -Wextra -pedantic q6_extremal_orbits.cpp -o q6_extremal_orbits
./q6_extremal_orbits q6_132_raw.txt > q6_132_classes.txt 2> q6_132_classes.receipt
python3 -B check_q6_orbit_catalog.py q6_132_raw.txt q6_132_classes.txt
python3 -B q6_marked_count.py q5_dense_reps.txt q6_132_raw.txt
```
