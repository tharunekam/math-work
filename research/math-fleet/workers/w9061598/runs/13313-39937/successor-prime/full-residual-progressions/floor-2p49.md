# The repeated C prime exceeds 2^49

The earlier direct scan proves r>2^48. The five consecutive exact block-product receipts segment-00.json through segment-04.json now cover all r=39936k+13313 in (2^48,2^49]. Their 7,048,151,460 progression terms multiply to a residue coprime to the 917-digit C. Thus no such r divides C and the required repeated prime exceeds 562949953421312.

Each stored residue is checked by replay.cjs, which checks all consecutive endpoints, the per-segment gcds, and the combined product modulo C. Run it with --full to reconstruct each complete product by the Lagrange-interpolation algorithm. This uses all progression terms, with no primality or probable-prime filter. Later segments may extend the floor; the present snapshot of the five multiplying residues is retained in floor-2p49.json.
