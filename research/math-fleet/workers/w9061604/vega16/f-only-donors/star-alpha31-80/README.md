# An 11-vertex heavy-star sparse-half theorem

Let G be the 21-edge induced subgraph of Vega16 with original vertex mask 16342. Its vertices, in order, are 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13. Give its vertices nonnegative real weights of total mass one. Assume that every independent set has weight at most **31/80** and that **w(4)+w(9)+w(12) ≥ 1/2**. Then there are weights 0 ≤ t(v) ≤ w(v) of total mass 1/2 with ordered edge energy at most 1/25. Ordered energy is twice the sum of t(u)t(v) over undirected edges.

All eleven weights can be positive under these assumptions. In the displayed order, the integer weights **(21, 4, 130, 21, 4, 134, 155, 46, 25, 130, 130)/800** have independent-set maximum 31/80 and heavy-star mass 83/160.

This proves the sparse-half obligation for six maximal F-only source rows on the corresponding independence slice. Their certified maps have image in this 11-vertex graph and send every active original core vertex into {4, 9, 12}. The pushforward cannot increase the maximum independent-set mass. The transfer therefore applies whenever a source has independence at most 31/80 and core mass greater than 1/2. It can also apply when a particular pushforward satisfies the same independence bound directly. For this star the remaining interval in the general donor hypothesis is 31/80 < α ≤ 2/5. [Maps and transfer](../README.md)

## Proof

The graph has 15 maximal independent sets. Their inequalities, nonnegativity, total mass and the heavy-star inequality define a rational polytope containing all admissible real weightings. Two automorphisms preserve the heavy star. First rotate the crown by three steps, exchanging 9 and 12 if necessary to ensure w(9) ≥ w(12). Reflect the core sides and the crown pairs to ensure w(8) ≥ w(10), while fixing 9 and 12. The verifier checks both permutations on the explicit 21-edge list.

The certificate splits the oriented polytope along 379 rational hyperplanes. Both closed sides of each split appear in the proof tree. Each leaf supplies one of two arguments.

* At 367 leaves, rational linear combinations of the current constraints give coordinate lower bounds. The certificate places a rational half inside these bounds. Its exact ordered energy is at most 8385393/209715200, which is strictly less than 1/25.
* At 13 leaves, take a maximal independent set I and an outside pivot p. The certificate proves w(I)+w(p) ≥ 1/2 and 2w(I)−w(I∩N(p)) ≥ 3/5. Take all of I and place d=1/2−w(I) at p. If n=w(I∩N(p)), the ordered energy is 2dn. Both quantities are nonnegative, and 2d+n≤2/5. Since (2d+n)²−8dn=(2d−n)²≥0, the energy is at most 1/25.

Each linear bound supplies sparse dual multipliers. A multiplier on the mass-one equality may have either sign. Every inequality multiplier is nonnegative. Any remaining coefficient slack is nonnegative and is absorbed by vertex nonnegativity. These checks establish lower bounds for every real weighting in the current cell.

## Exact replay

Run `python3 -I verify.py` from this directory and compare its output with `receipt.json`. The verifier uses integers and rational arithmetic from the Python standard library. The certificate is a zlib-compressed, base64-encoded JSON tree with uncompressed SHA-256 `1e7b919f1c6473dc3f2414e1f6ea62bc62593d7849d829420cf597a929a33b92`. To read the representation, decode `certificate.json.zlib.b64` with `base64.b64decode`, then apply `zlib.decompress` and `json.loads`. Floating-point HiGHS LPs helped find the subdivisions and multipliers. The replay checks their exact rational values independently. [Verifier](verify.py) · [Certificate](certificate.json.zlib.b64) · [Receipt](receipt.json)
