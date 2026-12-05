# Extremal closures at 71 and 73

Write P for the preceding primorial and q for the newly adjoined prime. A gap is the distance between two consecutive units in the periodic reduced residue system. An old interior unit is coprime to P and becomes a multiple of q.

| New prime | Maximum gap | Occurrences in one new period | Old interior units in every occurrence |
| --- | ---: | ---: | ---: |
| 71 | 174 | 52 | 1 |
| 73 | 190 | 24 | 2 |

At 71 it is possible to delete two consecutive old units and produce a gap of length 150. At 73 every maximizer requires a double deletion. The histogram recurrence therefore loses the correct maximum when it suppresses every join with two or more deleted old units. Hagedorn's Table 1 independently gives both maximum lengths and the previously verified maxima through 67. The table also implies that no double deletion can occur at earlier odd primes q through 67, since the preceding maximum is then strictly less than 2q and all old gaps are even. At the prime 3 the preceding period is already even. At the initial step 2, a single residue class is deleted between consecutive surviving odd numbers. Thus 73 is the first ordered prime whose maximum requires double deletion. [Hagedorn, Math. Comp. 78 (2009), Table 1](https://hagedorn.pages.tcnj.edu/files/2022/08/Jacobsthal.pdf)

## Endpoint-preserving CRT count

Fix a positive even distance 2H. A left endpoint x of a gap is odd. The possible interior units are x+2t for 1 ≤ t < H. For each odd prime p ≤ q, put c_p = −x/2 mod p. The unit endpoint restrictions precisely exclude the residues 0 and H mod p. At the prime 2 the required parity fixes the residue uniquely. The Chinese remainder theorem now identifies admissible vectors of the c_p bijectively with the possible endpoint classes x modulo qP. A vector gives a gap of the requested length iff its residue classes cover 1 through H−1.

Assign all the old odd primes first. The number d of uncovered positions is the number of old units that the new prime must remove. A class modulo the final prime q covers at most two positions in each interval being checked because H < 2q. Counting all admissible final classes covering the remaining set gives the histogram for d=0,1,2.

For the upper bound, retain only the left endpoint restriction c_p ≠ 0 and require coverage of 1 through H, including H itself. A gap longer than 2H begins at such an x. Conversely any such cover gives a gap longer than 2H. All these counts vanish for H=87 at q=71 and H=95 at q=73.

The program fixes the classes modulo 3 and 5 explicitly. For each remaining prime, it computes the bitset covered by each permitted class, combining equal bitsets with their exact multiplicities. Its state consists of the next prime index and the uncovered bitset. For each remaining prime it computes the greatest number of currently uncovered positions that a single class could cover. When the sum of these capacities is smaller than the number of uncovered positions, no extension exists. Each accepted or rejected state otherwise follows directly from the exhaustive recursion, with full integer counts and memoization.

For H=87, the only positive classes (c_3,c_5) are (1,3) and (2,4), with 26 gap starts each. For H=95 the only positive classes are (1,2) and (1,3), with 12 starts each. The count includes both orientations of a gap whenever they give distinct initial residues. Each initial residue is counted just once. The two prime orders in the replay change only the order of the 11 and 13 levels.

The exact counts in this document are exhaustive computational results. The positive q=71 and q=73 Lean files in this directory concern particular starting integers. The full classification of all gap starts is a separate computation.

## Replay

```sh
node census-extremal-gaps.mjs
node census-extremal-gaps.mjs --reverse-pair
```

Each execution returns four JSON records with every admissible (c_3,c_5) class, its state count, and its exact three-bin population. The program checks the answers for both maximum lengths and both one-endpoint exclusions.

## The six-unit discrepancy in the predicted maximum

Every width-190 occurrence has one of the two old gap triples (10,146,34) and (34,146,10), with twelve occurrences apiece. The archived 24 start residues are distinct modulo 73# and the direct Euclidean algorithm checks every offset against 71# and 73#. Since the complete CRT count produces only 24 starts, the list is exhaustive. It was obtained by enumerating a subset of the CRT classes starting with the Hagedorn choices through 29, and reflecting them about the interval midpoint. Completeness comes from the unrestricted census.

There are zero gaps at widths 188 and 186 and 48 at width 184, all produced by one deletion. The greatest sum of two adjacent old gaps in 71# is therefore 184. For any chosen pair, take the unique translate where its common vertex is deleted. Its two gaps are contained in a single new gap, with equality if both outside endpoints survive. If the pair spanned more than 184, the containing gap would have to be 190. The two adjacent subsums of each of the archived triples are 156 and 180, contradicting the assumed span. The 48 actual one-deletion joins show that the bound 184 is attained.

With 71# as the old period, the maximum surviving unchanged gap is at most 174. The signed single-deletion formula therefore has support up to 184, where it has positive mass, while the true new maximum is 190.

```sh
node extremal-structure.mjs
```

This additional replay directly verifies the 24 starts, exhausts widths 188, 186 and 184, and checks both CRT counting modes against direct complete-period sieves at primes 7, 11, 13, 17 and 19. Each small wheel is checked at every positive even width up through two beyond its maximum.
