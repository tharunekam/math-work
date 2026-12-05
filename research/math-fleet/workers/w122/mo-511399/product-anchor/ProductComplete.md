# Complete large-input projection of the product-anchor family

All 1,130 distinct seeded coefficient triples $(uv-1,uw-1,vw-1)$ from `ProductSearch.md` have now completed an exact search through every positive input $x\le10^{40}$. The original seed computation covered $8\le u\le32$, $u<v\le u+8$, $v<w\le10^{18}$ and required a second mark in $2\le x\le96$. Each of the 1,130 retained exactly its two known positive marks throughout the larger range. Every mark and ordinate was matched to the original seed ledger and checked by direct substitution. There were no skipped models.

The first projection completed 1,094 curves. An additional local test enumerated admissible residues for both equations $1+cx=dv^2$ and $(1+ax)(1+bx)=du^2$, and used a quadratic-residue obstruction at prime factors of $a-b$. It completed the remaining 36 curves, including the last 17 through an increased Pell-stream budget. The local solver had first been checked against direct enumeration on all 364 distinct triples with coefficients in $[1,14]$ and $x\le500$.

`product-complete.jsonl.gz` gives the exact positive abscissae and ordinates and the norm accounting for every model. To replay without the local sieve, decompress `product-seeds.jsonl.gz`, place `../square-anchor-projection` on `PYTHONPATH`, then run `python project_product.py product-seeds.jsonl replay.jsonl 0 1000000000000000000 40 2000000`. The local sieve and its direct test are in `../fixed-height/local_fibers.py` and `../fixed-height/run_local_fibers.py`. Alternative valid class orders can give different norm counts; the abscissae and ordinates should agree exactly.

Uncompressed projected ledger SHA-256: `c2672b3e1c22e90d98b6144a93cf046f34d99ac77bcaf899aaf4a5153fffeaea`.
