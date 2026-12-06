# Triple copies improve the quartic bound

Partition n base colours into classes of sizes a,b. Retain any k-clique-free ordinary family H at rank four, with k≥5. The repeated four-sets are as follows.

| Pattern | Acceptance criterion |
|---|---|
| 2+1+1 | The singleton colours lie in different classes. |
| 2+2 | The two doubled colours lie in different classes. |
| 3+1 | The two colours lie in the same class. |
| 4 | Reject. |

Any five-set with a repeated colour has a rejected four-subset. Four copies of one colour give a monochromatic four-set. Three copies and two copies of a second colour would require the two colours to be in both the same and different classes. Three copies and two distinct singleton colours would force both singleton colours into the class of the repeated colour and also require them to be in different classes. In a 2+2+1 five-set the three colours would have pairwise different classes. In a 2+1+1+1 five-set the three singleton colours would have pairwise different classes. A mixed k-clique containing a repeated pair would contain one of these five-sets. A clique using distinct colours would project to H.

The count at clone size t is

    t⁴|H| + choose(t,2)t²(n−2)ab + choose(t,2)²ab
      + choose(t,3)t[a(a−1)+b(b−1)].

In particular, for a balanced partition and the limiting rank-four density d,

    dn⁴ ≥ 24 E(n,4,k) + (12n−18) floor(n²/4) + 4[a(a−1)+b(b−1)].

At n=8, k=5 the exact ordinary extremum is 56. Label the vertices by the eight binary triples. The fourteen four-sets whose bitwise sum is zero are precisely the affine planes. Each three-set lies in exactly one plane, and the complement of every plane is a plane. Consequently every five-set contains a plane. Conversely each missing four-set can meet only four of the 56 constraints at five-sets, so at least fourteen missing four-sets are necessary. Taking all 56 nonplanes in the construction gives d(5,4)≥21/32. Keevash's survey records a Hadamard construction with limiting density 11/16. The finite formula above applies to every ordinary base family. [Hypergraph Turán problems, p. 26](https://people.maths.ox.ac.uk/keevash/papers/turan-survey.pdf#page=26)

Run `python triple_copies.py`. It checks the finite lifted edge counts, inspects every potential clique for the supplied part sizes and verifies the plane construction directly. The Lean helper QuarticRepeatedPairs gives an abstract source for the five-point obstruction.
