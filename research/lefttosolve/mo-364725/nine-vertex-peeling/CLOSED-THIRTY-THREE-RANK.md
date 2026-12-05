# Every globally closed 33-facet original has a rank-nine apex

CLOSED-THIRTY-THREE.md reduces rank failure T−33−t_v≥10 at every vertex to T∈{78,79,80}. For T=78 with nine odd tetrahedra, the physical 46-link census there excluded all actual originals. The following independent finite argument excludes the remaining branch without the thirteen-off-cell hypothesis or a basis exchange.

The odd set is the boundary of one simplex σ. Its five tetrahedra each have baseline excess one. Every additional excess above these five is even and belongs to one or two tetrahedra, possibly repeated. Represent it as a multiset of (S−5)/2 tetrahedra. On the five points of σ and the four outside points the full stabilizer is S₅×S₄. For each ordered multiset of length at most two, the multiset of binary membership vectors inside each color class is a complete invariant, because two configurations with the same signature admit a permutation within each class taking every listed tetrahedron to its counterpart. Minimize the signature over interchanging the two extra tetrahedra. odd_simplex_profiles.py performs exactly this orbit reduction.

For every profile the exhaustive physical solver closed_four_profiles.cpp requires each prescribed nonordinary degree, ordinary occupied degrees two, total size 33, and the vertex cap floor((2(T−43)+E_v)/4) forced by rank failure. It imposes no preliminary off-cell bound. The two sources are fixed at 0ea1c06617b7b2e950d2a85fc243127e897b5295. Compile the C++20 checker and feed it the argument lists printed by python odd_simplex_profiles.py 0 1 2.

| T | Orbit profiles | Nodes | Physical top families meeting all constraints |
| ---: | ---: | ---: | ---: |
| 80 | 1 | 6106032 | 0 |
| 79 | 5 | 4483485 | 0 |
| 78 | 46 | 1765494 | 0 |

Together with the independently structured nine-odd link search, this gives an actual rank-nine apex for every globally closed 33-facet original. In particular any 34-facet original with a free top whose elementary removal leaves a closed 33-facet core also extends without the ongoing h=13 computation. For an outside apex the free row lifts. For an inside apex its addition does not increase active rank.