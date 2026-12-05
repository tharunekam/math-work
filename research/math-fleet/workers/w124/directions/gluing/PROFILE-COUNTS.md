# Local multiplicities that a gluing can realize

For a rooted 13-point plane, list the twenty triples of its six directions in lexicographic order. To each direction triple assign the number of external local lines projected onto it. All pair sums must be four, and complementary triples have multiplicities summing to two. There are 73 labelled integer vectors satisfying these linear conditions. Under permutations of the six directions they form four orbits of sizes 1, 30, 30 and 12.

Exactly two orbits arise from rooted Steiner planes. Every actual local plane has either four doubled triples, four missing triples and twelve single triples, or six doubled triples, six missing triples and eight single triples. Consequently the 20 counts of external-plane projections supported by any one direction block in a full 133-point realization must be twelve times a vector in one of these two orbits. This tests more than complementary pair sums alone.

Two independent calculations establish the catalogue. profiles.py reads both published STS(13) tables, considers all thirteen roots of each, and enumerates the balanced integer vectors and all fibre permutations. local-census.cpp constructs rooted planes from first principles on six labelled pairs by covering all sixty cross-fibre pairs exactly once. Each of the 160 candidate lines uses three directions. The search visits 1,075,941 nodes and returns 115,200 local planes. Of these, 76,800 have four doubled triples and 38,400 have six. The 60 distinct labelled multiplicity vectors agree exactly with the orbits obtained from the published systems.

```sh
python3 profiles.py
g++ -std=c++20 -O3 -Wall -Wextra -Werror local-census.cpp -o local-census
./local-census > local-census.json
```
