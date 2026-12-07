# Two independent generators for the single-maximum host domains

Each of the 752 physically admissible core/pivot pairs has a list of four-point caps in three-dimensional vector spaces that could be among the 40 required single-maximum hosts. One method solves ±h±a±b±c=0 and tests the resulting quadrangles. The other first enumerates all 11,011 projective planes through h by their quotient lines. It tries the triples of admissible points on each actual plane. It checks that the four points are a cap, that every previously prescribed positive on the plane is present, and that its nine ordinary points conflict with no compulsory pivot or other-maximum secant. The set of sorted quadruples agrees entry for entry, including multiplicity, on all 752 inputs. There are 14,132,901 occurrences. This comparison does not depend on the tabulated 64-bit digest; the program checks equality in memory before writing each row.

    c++ -std=c++17 -O2 -march=native compare-physical-quads.cpp -o compare-physical
    ./compare-physical all22.tsv geometry-compare.tsv 0 21 -1 0
    sha256sum geometry-compare.tsv

Expected SHA-256 is c65bdf10015e395b76eec88e1b43432ff6d27bfe156816894f908e1574cea8c5. The fourth column is an FNV-1a fingerprint of the explicitly compared list. Both generators enumerate the same physically possible individual quads before any global assembly conditions are applied.

## Additional necessary conditions used in the finite assemblers

Project from the pivot to PG(5,3). The 37 distinct vector hosts through the pivot project to 37 mutually disjoint projective lines. They therefore occupy 148 of the 364 quotient points. Any ordinary ray on a nonpivot host projects outside all these lines. Once more than 216 different quotient directions have been claimed by such rays the branch is impossible. Moreover, each already chosen positive must still project onto at least one available projective line whose four points avoid all those ordinary rays. The quotient-pivot and physical-cover assemblers apply these tests.

An unchosen candidate point of weight three would need a host with each of the five maxima. Whenever all currently available options in any one of its five slots have disappeared, the point and every quad containing it may be removed. The physical-cover assembler repeats this elimination a bounded number of times. If two of the five required slots each have at most four available quads, cross-star-compatibility also checks whether some pair from the two lists can coexist. Two quads cannot share a nonshort point, and a positive on one cannot force its pivot secant, or a different maximum's secant, through an ordinary ray of the other.

The compulsory-mate-cover assembler uses a separate packing bound. At any maximum with k still-unselected single hosts, all currently known, still-uncovered mates must partition into at most k groups. A group of size two requires at least one live candidate containing both mates, and a size-three group requires an actual live quad containing all three. Singleton groups can always be allowed in this relaxation. An exhaustive recursion on that small list can refute the state even when every individual mate has some candidate. The proof uses the underlying plane count, and discarding constraints to make the grouping easier is safe.

The progress record is compressed JSON. Its archived rows record actual untruncated search exhaustion; covered physical pivots are deduced only from the explicitly verified transformations in pivot-orbits.json. A reader can rebuild any row by compiling the corresponding cpp file and invoking the CLI documented in STAR-SEARCH.md.
