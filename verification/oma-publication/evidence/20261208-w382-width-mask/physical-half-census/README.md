# H1 and H2 physical half-board census

There are 8,281,508 four-term-progression-free 21-point subsets of a 45-point interval and 265,779 such 22-point subsets. This is an independent census of the possible fixed halves entering the two rank conditions. The census does not itself bound the population of the opposite half.

The parity chosen as the seed has the larger selected population. Equal population is assigned to the even positions. Within the seed parity every mask is checked for a four-term progression. Odd-step progressions impose edges on pairs of still unchosen opposite-parity sites, while even-step progressions are checked within the two individual parity masks. Branching on the inclusion of a remaining vertex enumerates the exact complementary rank. The two disjoint searches used 231,675,621 and 48,927,957 branch calls, respectively. Run `node census.mjs` and compare with `ranks.json`.

The much larger 21- and 22-point populations explain why a single unsplit kernel reduction is expensive. The chunked suffix-mask proof only needs each physical suffix to occur in one checked window.
