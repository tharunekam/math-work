# Quadratic cardinality census through binary scale 1,000

For j=101 through 1,000 the originally certified first stage leaves exactly 1,238 minimum-weight/orientation tests from 460 smaller odd orders; 318 orientations are impossible modulo three. It exhausts 1,223 tests. A second bounded-integer pass and a deeper repeat of j=166 close another twelve. Three cases remain at this checkpoint: (j=201, short ordinary, minimum exponent 1), (j=382, short exceptional, minimum exponent 3), and (j=643, short ordinary, minimum exponent 1). Thus both quadratic-gap families are unconditionally excluded for every p≤2^201, and the only possibilities through p≤2^1001 occur within those three cases. A fresh remote tree job tests them separately; no open case is counted as closed here. SparseCensus.md covers j≤100.

The complete first-stage numerical receipt is sparse-101-1000-compact.json; columns are declared at the top of the JSON. Recreate its uncompressed form for the next program with:

    node sparse-cardinality.js 101 1000 12000 240 > sparse-101-1000.json
    node sparse-bounded.js 100000 700
    node sparse-bounded.js 300000 1600

The second command covers fifteen cases and the third was interrupted after its first newly closed case. sparse-bounded-1000.jsonl records all sixteen completed case runs, including the initial four unresolved flags. A limit or zero residue is reported as open. For j=166, 138,445 nodes closed with maximal visited exponent 1,048.

The bounded verifier stores actual elementary symmetric values modulo 2^(last+2) with high degree i omitted as soon as i(i+1)/2>last+1; every selected weight has a distinct positive exponent. This is sufficient to obtain the tested mismatch valuation, and an indeterminate zero residue is preserved as unresolved. Reciprocal prefix moments are enclosed using the exact terms through a degree d selected by the known precision. If the terminal factorial order is q, all reciprocal weights sum to at most 1, so the omitted tail is at most 1/[q^d(q−1)]. As in SparseCensus.md, the marginal bound on all unknown reciprocals after e is (q−1)/[q(q−2)2^e]. All arithmetic uses integers.

## Direct six-bit extensions

sparse-block.js changes the traversal. With all coefficients through e assigned, put g=e+1 and choose a block width h≤min(6,g). For a possible exceptional h-bit word x, the ordinary word y is uniquely determined modulo 2^h by
```
W₂(S) y = (W₃(T)−W₁(S))/2^g + 3W₄(T) x   (mod 2^h).
```
This follows from HighTailExpansion.lean in ../mask-distribution: contributions from two new factors vanish modulo 2^(g+h). The odd multiplier W₂(S) is a unit. The block enumerates every x and the forced y, including the empty words when eligible. Actual prefix moments are computed modulo 2^(last+2), sufficient for all blocks reached before the declared cutoff. An undetermined continuation at the final exponent is explicitly open.

If a word has bit-reversed integer z, its known new reciprocals sum to z/2^(e+h). Their contributions to the normalized moment at order q are at least z/[q·2^(e+h)], by the positive first derivative. The combined known and future contribution is at most (q−1)(z+1)/[q(q−2)2^(e+h)]. The higher prefix terms omitted from the lower approximation have the preceding uniform tail bound. Cross-multiplying the resulting two intervals against the exact K/P required by SparseCensus.md can remove an entire block. All other words are taken recursively. The local independent spot check (j=37, short exceptional, R=3) closes in 870 block nodes, highest scanned exponent 205, agreeing with the direct and Python certificates. The public runner records all bounds and intermediate attempts; only an attempt reporting open=0 establishes completion.
