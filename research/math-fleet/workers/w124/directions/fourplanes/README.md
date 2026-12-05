# Four disjoint external Steiner planes

The 66 directions comprise five labelled 13-cycles and a fixed direction. The two inner projections are directions 1–13 and 14–26. Developing the nine base six-blocks in `orbit-9.txt` under the simultaneous cyclic shift yields 117 direction blocks. The first four orbits realize all 26 secants of each projected Steiner triple system. No secant serves both projections. Each projected set selects a sign in every two-point direction fibre and the opposite sign for its companion plane. The four resulting 13-point sets are pairwise disjoint.

For each direction block, a rooted Steiner triple system on its twelve nonroot fibre points and the common root contributes twenty nonroot lines. On a secant, the three required directions occupy the first three local template slots. Flipping their fibre bits according to the prescribed signed projection realizes both complementary triples. The underlying rooted template is supplied explicitly for reproduction. The independent checker reads only the materialized incidence tables.

The 117 rooted planes and four external planes give 121 closed STS(13)s on the 133-point partial structure. There are 2,406 ambient triples, covering 7,218 pairs once. Exactly 1,560 ambient pairs remain uncovered. The verifier tests all 31,460 noncollinear triangle generators, confirming their hull is the corresponding full plane. In each listed plane, for every line and every point off that line, exactly three lines through the point avoid the given line. This is a partial incidence structure.

```sh
python3 -B build.py orbit-9.txt rooted-templates.json model117
python3 -B verify.py model117
```

The second command imports neither the search nor the generator. It also checks every pairwise plane intersection and the two projected STS(13) pair systems. The optional search uses `c++ -std=c++20 -O3 -o orbits orbits.cpp` and `./orbits 9 9 150 75000 orbit-9`. The numerical certificate uses Python's standard library.
