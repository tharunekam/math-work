# Historical completeness of the 220-edge order-14 roster

Klas Markström’s table reports 144 as the optimal number of blocks of an (14,11,10) covering and 286 as the number of nonisomorphic optimal coverings. Both the dated November 2007 table and the later version recorded in the enclosed historical receipt contain the same parameter cell. The original downloadable 1,110,334-byte data stream contains all 286 designs at the stated size. Complementing covering blocks gives 144 missing triples meeting every four-set, leaving 220 admitted triples.

The audit independently expands the archived historical14.gz and compares **every bit**, in catalogue order, against the working 220-edge roster. It checks 220 ordinary triples and all 1,001 four-sets in each family. For each family it also takes the sorted list of the fourteen sorted ordinary degree sequences of its one-vertex deletions. This inexpensive isomorphism invariant distinguishes all 286 supplied families. Consequently the 286 valid distinct classes exhaust the author's published count, assuming that enumeration. The two earlier native searches with last target 221 establish an ordinary numerical upper bound independently and supply a separate result. They did not classify all 220-edge types.

Run `node audit.cjs .` to repeat the bitwise checks and the pairwise distinction. The present arithmetic and deck computations ran in V8. The original website retrieval and the dated table read are preserved in historical-receipt.json from the earlier pinned worker; the present audit uses those retrieved records. Dan Gordon's La Jolla repository independently credits Markström's 2007 enumeration of nonisomorphic optimal coverings for numerous parameters.

Primary sources are listed in provenance.json. The recorded modern and 2007 table digests differ, as expected. Both report the same order-14 parameter cell.

The independent predecessor generation in ../ordinary220-generation/final now proves the same 286-class result. It verifies every emitted family using explicit permutations and makes the historical count optional for the fourteen-colour bound.
