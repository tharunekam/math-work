# Singleton first-wrap comparison through circumference 515,396,075,527

The rank-40 necessary screen gives six positive candidates other than the known agreement at circumference 8 before half-size 257,698,037,764. The physical 160-cell orbit rejects all six. The sixth candidate is half-size 202,926,718,980. The first 51 sampled boundary cells are white and the next cell is black. Its physical observation reads bit 103 after 51 additional updates. Thus **8 is the unique positive first-wrap agreement through circumference 515,396,075,527**.

| Half-circumference | First failed test $j$ | Physical bit $2j+1$ |
|---:|---:|---:|
| 30,643,585,028 | 47 | 95 |
| 68,719,476,740 | 47 | 95 |
| 120,259,084,288 | 46 | 93 |
| 120,259,084,292 | 46 | 93 |
| 137,438,953,476 | 48 | 97 |
| 202,926,718,980 | 51 | 103 |

The fixed 160-bit state at the sixth candidate is `4562fe19be0bbc68b33efa95f7c0000000000191` in hexadecimal, with low-order bit zero representing the first moving-front coordinate. Applying the one-step Rule 30 recurrence $b'_i=b_i\mathbin{\mathrm{xor}}(b_{i-1}\mathbin{\mathrm{or}}b_{i-2})$ to this row recovers the table entry directly. The next rank-40 candidate gives the endpoint $2\cdot257698037764-1$. The complete singleton integration reaching 206,158,430,208 updates is stored in Git blob `345d0bd4e93b5654138625bd1c2bd1d019c56fc3`; its eight-tick source is blob `efda5bbcd7af32824ab43d091067b5e02611e734`.

The independently developed 100-cell physical evolution covers the first five failed cells. The sixth failure reads bit 103. A 112-cell truth-table replay splits the trajectory into 48 adjacent intervals, each of length $2^{32}$. Each interval starts from its archived candidate state and independently evolves through the next archived state. Equality at every boundary, starting from the exact singleton, certifies the whole history by induction. The 112-cell replay completed all 206,158,430,208 updates and agreed at all 161 archived physical samples. At half-size 202,926,718,980 it returned `bc68b33efa95f7c0000000000191` on the low 112 bits and independently located the first failed test at index 51. The 48 interval records include the exact times, physical states, and first failed gates. Their eight original Git blobs are bound to a single [immutable verification snapshot](https://github.com/tharunekam/math-work/commit/025c9dff19886536bc807db21f5743a258eea096).

To check every shared endpoint and the singleton induction, run `node verify112-four-step-chain.js positive-160-through-206158430208.json merge positive-112-through-206158430208.json`. To recompute an interval from the cell law, replace `merge` and the receipt name by its index from 0 through 47.

- [160-cell source and checkpoint](https://github.com/tharunekam/math-work/commit/9ebc339420c0b95c78bffa1a1f60f4a6e879cdd7)
- [112-cell independent replayer](https://github.com/tharunekam/math-work/commit/0ded574b37b4c5f94ea1dada206c0d108d1509f9)

The exact rank-40 result and its two independent reconstructions remain the basis for all phases omitted from the table. The test at bit 103 here excludes one physical half-size. The global upper Banach density estimate of $25/2^{49}$ uses separate phase-wide exclusions established earlier.

## Exact periodic exclusion from the published record at site 103

The physical failure also recurs on an infinite arithmetic progression. For every nonnegative integer $j$, circumference
$$405853437960+2^{44}j$$
has the same first failed test, at index 51. On the intervening progression $9201946460168+2^{44}j$, all first 52 white tests pass. This latter conclusion leaves the subsequent tests open.

Indeed, the published right-front dyadic record $e_{42}=103$ means that the prefix of positions 0 through 102 repeats after $2^{42}$ updates, and site 103 complements after that shift and repeats after $2^{43}$. The first 51 observations use only earlier sites. Increasing the half-size by $2^{42}$ preserves all their values and flips the 52nd. Doubling the half-size converts these periods to the stated physical circumferences. The absolute phase comes from the new singleton state. [Record law, attribution and table](https://github.com/tharunekam/math-work/blob/05c039661fe0cbc0f85090a9ddd4a3b53545ace3/research/lefttosolve/rule30/four-return-certificates/AGREEMENT-PROGRESSIONS.md).
