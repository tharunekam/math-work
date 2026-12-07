# Constant list size four already exceeds the unique-list rate

In two pentagon coordinates, partition the 25 points into five independent sets according to the checksum y−2x modulo five. Each class consists of five points. In any product of two pentagon edges, the four checksums are distinct. Consequently each such product hits four classes, with exactly one point in each.

Take a five-perfect-hash family H of words on five letters and of length n: every five different words have a coordinate on which all five symbols occur. Use the elements of H as successive checksum sequences on n pentagon coordinate pairs, and admit all 5^n words realizing each checksum sequence. A product of 2n pentagon edges contains at most four constructed words. Indeed, at most one word corresponds to any checksum sequence in the product, and all five distinct checksums cannot occur at a coordinate pair of the product. The code contains 5^n |H| words.

For an explicit asymptotic supply, sample M labelled words independently and uniformly, with M=floor((201/200)^n). For each five different labels, the chance that a single column is injective is 5!/5^5=24/625. Thus the expected number of five-tuples never separated is at most M^5(601/625)^n <1 for n>0. The exact integer margin is

    625*200^5 - 601*201^5 = 2823678998399.

When M≥5, the hash property itself forces the M labelled words to be distinct. For shorter dimensions use the ordinary pentagon code. This gives liminf at least sqrt(5*201/200) for the fourth-list pentagon code. One unpaired coordinate can be set to zero; its loss is a fixed factor.

On the actual Paley witness transversal every witness row meets representatives in a clique of the disjoint union of the pentagon and two isolates. Any nonempty product of such rows meets exactly one isolate pattern: at a rim coordinate it permits a subset of an edge, and at an isolate coordinate its nonempty intersection is a singleton. Code families belonging to distinct isolate patterns therefore impose no common list constraint. Sum the pentagon lower codes over all patterns to get a fourth-list Paley rate at least 2+sqrt(5*201/200), approximately 4.241651177, strictly exceeding the unique-list rate 2+sqrt(5). The use of at most one pattern also applies if an actual row contains just one rim letter.

The first-moment construction of perfect hash families is standard. This application is restricted to the fixed Paley witness alphabet. The adjoining Lean file verifies the actual ten rows on the seven selected representatives, the checksum transversal and every two-edge checksum count. The all-length perfect-hash argument is distinguished from its finite certificate until a full compiled specialization is recorded.

Peter Elias, “Zero error capacity under list decoding,” IEEE Transactions on Information Theory 34 (1988), 1070–1074, DOI 10.1109/18.21233, treats the general zero-error list-capacity framework, including monotonicity in the list size and lower bounds approaching the limiting value. The Paley calculations here specify a finite graph, concrete list size and explicit constants.
