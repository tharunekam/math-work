# Exact global capacity of nondegenerate representations even on axis displacements

For fixed positive d write y=x+d with both endpoints in the eligible Fibonacci shift set S. A representation y=F_i+F_j², x=F_s+F_t² is nondegenerate when no nonempty subset of the four signed terms F_i,F_j²,−F_s,−F_t² sums to zero. Count each pair of endpoints once when it has at least one such representation, and separately count every such labelled representation. The following bounds hold over all unbounded indices and magnitudes. Each bound is attained.

| parity | type of d | maximum distinct pairs | maximum labelled representations | smallest example for distinct | smallest example for labels in the finite census |
|---|---|---:|---:|---:|---:|
| even | ordinary difference only | 17 | 20 | 26 | 26 |
| even | squared difference only | 16 | 18 | 60 | 60 |
| even | both types | 13 | 14 | 16 | 16 |
| odd | ordinary difference only | 15 | 20 | 13 | 29 |
| odd | squared difference only | 16 | 17 | 165 | 39 |
| odd | both types | 15 | 16 | 21 | 21 |

Here “smallest” denotes the first numerical maximizer found in the finite exhaustive rectangle; the bounds and their attainment are global. For nonaxis d the unrestricted maxima 14 even and 15 odd from 34bbf6cb9a99d2ada59da59c64ef233533d9f2c4 are also attained entirely by nondegenerate representations (use |d|=1160 and 65). Thus the absolute global distinct nondegenerate maxima are exactly 17 even and 16 odd, regardless of axis status.

## Uniform finite reduction at an axis

Take an axis representation d=A−B with homogeneous term types. There are only two reference exponents, and the zero anchor. Compare a nondegenerate four-term representation with this reference. The zero-identity separation lemma of 26b94f5e8d757f2c4bd44d721e87233c3e5dbbf3 applies: there are at most six terms and at most four squares. Any separated group free of the three anchors consists entirely of the four variable terms and sums to zero, contrary to nondegeneracy. Thus each variable exponent is within 44 of some anchor. Compress any reference gaps greater than 99 into [100,105] in its residue modulo 6, moving the disjoint 44-neighborhoods rigidly. The compression is reversible and preserves all subset equalities of the four variable terms in both directions (apply exactly the same separation lemma to that subset). Hence it preserves nondegeneracy. Equality between two represented lower offsets is preserved by the same argument.

The compressed displacement is nonzero and has the same parity. It remains an axis of the specified type by construction. Any reference pair of the second axis type is within distance 22 of a compressed anchor by the two-term proximity argument in the cited proof; an anchor-free zero group would instead enable infinitely many representations of one nonzero homogeneous difference. Applying the inverse translation to that second representation preserves its type. Therefore the three categories in the table are invariant. The two nonzero reference gaps have total compressed size ≤210, and every nondegenerate representation at that compressed displacement has all exponents ≤254. This proves that the finite rectangle i≤254, 2j≤254 captures the global upper bounds completely. Every observed candidate is also a genuine unbounded candidate.

## Exact enumeration

The rectangle has 28,181 distinct eligible shifts and 397,070,290 positive pairs. Exactly 5,038,715 pairs have a genuine axis difference, of which 229,500 admit a nondegenerate labelling, across 39,502 magnitudes. The program constructs all axis differences up to the largest observed distance using the monotone minimum consecutive gap, including indices beyond the tested rectangle whenever necessary. A short modular bitmap only accelerates candidate selection; actual matching uses the full arbitrary-precision difference and all eligible labels for each endpoint.

For a positive difference write y=A+B, x=C+D with all entries positive. A zero pair is exactly one of A=C,A=D,B=C,B=D. A zero triple can only arise when A=x or B=x (both C and D are smaller than y). This gives six direct numerical tests. The independent small-maximizer verifier instead constructs all fifteen nonempty subset sums and uses the previously proved nondegenerate term-height 27,444,067|d| separately for each d. It confirms the full unbounded counts for every displayed witness. This result puts a constant cap on all genuinely nondegenerate prime alternatives even in an infinite axis fiber.