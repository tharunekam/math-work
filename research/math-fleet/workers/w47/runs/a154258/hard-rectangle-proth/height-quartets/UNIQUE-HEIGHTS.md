# The unique representation at the first possible index

In the four consecutive examples of QUARTETS.md, the representing triple at the least possible maximum index is unique in each of the twenty cases. There are also arbitrarily large even starts with this uniqueness property simultaneously at each of the four inputs, for every k≥5 with 3∤k.

For the infinite assertion, take the same isolated prime and bound as in QUARTETS.md. Any representation within the four stated index bounds must use that prime, so its shift equals the corresponding prescribed shift. For F_k² and maximum index 2k−2, the strict gap forces s=2k−2: t≥k would give a shift greater than F_k², and t≤k−1 with s≤2k−3 gives a smaller shift. The square-split identity now forces F_t²=F_{k−2}² and t=k−2. Fibonacci values are strictly increasing for indices at least two. For F_k²+j at maximum k, any t≤k−1 would give a shift smaller than F_k² even with s=k, because k≤2k−3. Thus t=k and F_s=j; the unique choices for j=1,2,3 are s=2,3,4. Representations with larger maximum index remain unrestricted.

For the explicit inputs, the earlier certificate exhausts 52,704 eligible ordered pairs strictly below the claimed index thresholds. The boundary verifier exhausts the additional 1,576 eligible pairs on the boundaries themselves. The exact results are:

| k | Winning triples | Even composite residuals | Proper divisor from M | Other proper divisor | Base-2 Fermat compositeness witness |
|---:|---:|---:|---:|---:|---:|
| 13 | 4 | 31 | 54 | 7 | 3 |
| 25 | 4 | 63 | 108 | 17 | 11 |
| 26 | 4 | 130 | 94 | 8 | 8 |
| 49 | 4 | 127 | 239 | 15 | 26 |
| 73 | 4 | 191 | 405 | 3 | 16 |
| Total | 20 | 542 | 900 | 50 | 64 |

Every tested residual exceeds M>2. The last column checks the exact inequality 2^(R−1) mod R ≠ 1 for an odd residual R; Fermat's little theorem therefore proves R composite. The other three composite columns use an explicit strict divisor. Together these checks certify every one of the 54,280 eligible pairs through the twenty least winning heights. Run `python verify.py` and `python verify-boundaries.py` in this directory. A second modular-exponentiation implementation in JavaScript independently reproduced all 64 base-2 witnesses and the exact partition of boundary pairs.
