# Independent review of the finite sixth-energy assembly

Date: 2026-12-04
Reviewer: w34 independent audit subagent
Status: mathematical and source review of Lean candidates; compilation is tracked separately.

## Reviewed immutable sources

- W34TripleOrderings: 1da9c2c1056c22af93b75989c0ec19a965ae7bc4.
- W34SixCoordinates: fe2f8e9b9b29cfe70c8f2ece64713786664f7819.
- W34RepeatedExceptions: 553db7a5774804b72d812fb7e55b8312191476d5.
- W34CrossExceptions: 848f1e6e3be270e58a05bf7bc4276cbb6795f2f6.
- W34SixFiberCover: e994db5f39f12503843ee2840b7272bbb7450eec.
- W34EnergyGap: 77df3a46734cb17d99bf137190f0fc510626346a.
- W34PackingGap assembly: c28b8163119d5e2e512d2fbb74375d2cbb4401ea.

## Findings

No mathematical or signature mismatch was found in the six-term cover and final polynomial argument.

The coordinate representation is consistent with the existing energy definition: a six-tuple with stored coordinates ((c,f),((a,b),(d,e))) has positive triple ((a,b),c), negative triple ((d,e),f), and exact signed equation a+b+c-d-e-f=s in the integers. The reconstruction maps preserve this convention.

The three positive repetition maps cover (a,a,c), (a,b,a), and (a,b,b), respectively. Their negative counterparts cover the same three positions on the other sign. A positive repeated triple of sum 2u+v requires the negative sum 2u+v-s; a negative repeated triple requires the positive sum 2u+v+s. The signs in both source fibers are correct. B3 permits repeated entries, so its six-permutation bound applies to all these ordinary sum fibers, including degenerate ones.

The cross-coordinate cover chooses one of three positive positions and one of three negative positions. Equality of the chosen entries cancels them from the signed equation and leaves exactly the ordered four-term fiber at s. The remainingPair and insertCoordinate maps reconstruct all nine choices, including tuples with additional repetitions. A nonempty intersection of the two label sets supplies such a pair of positions.

No image map is assumed injective. Cardinality is bounded by the source cardinality and then by a union bound. Overlap between different repetition cases, different coordinate pairs, and the three exceptional covers only improves the upper bound. The proper cover uses at most six orderings for each of its two three-element sets, giving the factor 36.

The full case split is exhaustive: if either triple is not internally distinct it is covered by its repetition family; otherwise the two triples either are disjoint, producing a proper block, or share a coordinate, producing a cross-cover element.

For s!=0 the checked fourth-energy bounds imply R4(s)<=4m, including m=0 or m=1. Thus the exception contributions are bounded by 18m^2, 18m^2, and 36m^2. The total 72m^2 does not rely on the sharper -60m correction in the original written note.

The actual packing threshold gives Delta>m^3/10000. Combined with Delta+18F=m(m-1)(m-2), it yields
36F < (2-1/5000)m^3 - 6m^2 + 4m.
Adding 72m^2 and using 4m<=m^2 for m>=6 gives exactly the strict and non-strict EnergyGap statements. All natural subtraction terms in the covering identity are cast only after proving m>=2.

## Source-level follow-up

One predictable elaboration risk was flagged to root: sumTripleFiber_subset_permutations obtains equations on literal nested tuples and then uses omega. The pinned checker previously required explicit projection normalization with dsimp only at hs hs'. This is a potential Lean tactic issue, not a mathematical gap; the exact compiler log determines whether the edit is necessary.

## Limits

This review is not a compilation receipt and does not certify that every candidate source elaborates. It does not prove the coefficient-one asymptotic in Erdos241.erdos_241, make a novelty claim, or extend the finite integer-label covariance argument to a cyclic group.
