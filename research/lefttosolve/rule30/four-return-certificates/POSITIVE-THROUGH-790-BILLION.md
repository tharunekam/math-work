# First-wrap comparison through circumference 790,273,982,471

**Among positive circumferences through 790,273,982,471 the only singleton line/ring first-wrap agreement is 8.** The completed first half of the 96-cell return calculation evaluates every previously admissible rank-40 phase through half-size $8\cdot2^{36}-1$. After the previously rejected half-size 257,698,037,764 it eliminates four more candidates, listed below. In all four cases the first failed test reads physical bit 93 after 46 more updates. The next half-size in the necessary rank-40 list is 395,136,991,236. [Rank-40 list](rank40-independent.json) · [Earlier positive bound](POSITIVE-THROUGH-611-BILLION.md)

| Half-size | Exact physical 96-cell state in hexadecimal |
|---:|---|
| 305,521,491,972 | `4b3203325c00000000000191` |
| 343,597,383,680 | `649000000000000000000001` |
| 377,957,122,052 | `49c00000000000000000191` |
| 395,136,991,232 | `759100000000000000000001` |

The 84-cell prefix returns after $T=2^{36}$ updates. The 96-cell transfer at time $T$ gives successive 12-bit suffixes 0, 1545, 2028, 1053, 3392, 1609, 1964, 733, 2688 from the singleton. The complete partial maps for the first eight starting bytes are available in one hashed shard. Applying the stored 4-bit permutation to the correct input recovers all visited 96-cell states, including observations lying a few scalar ticks beyond the eight-tick grid. [Immutable return map, Git blob f51bd489c0827599672003ea344843fd85311c9c](https://github.com/tharunekam/math-work/commit/fa7c9b9a16bcb6c964b1e5ea0aba8911f655d18c)

A fifth distinct old rank-40 residue is now excluded at the following rank. At half-size 532,575,944,708 the test at physical bit 93 passes and that at 95 fails. Because the published next differing coordinate is 100, this eliminates the unique potential rank-41 daughter of the corresponding old residue. Together with the four previous whole-branch exclusions, this leaves at most 23 rank-41 residues and gives upper Banach density **$23/2^{49}$** for all positive agreeing circumferences. This argument uses only the finished shard and the previous attributed record data. 
