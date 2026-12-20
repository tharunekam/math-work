# Reducing the prime cutoff for a million-site gap

Starting from the earlier gap of 1,000,012 with 12,969 primes through 139,511, remove the largest primes, reconsider selected residue classes among the remaining rows, and verify every site of the output interval. The first trial removed 90 top prime rows while increasing the gap width by 10,250. The second kept a million-site window, removed 400 additional prime rows and recovered a gap of width 1,004,380. The residue selections in both steps are allowed to change, including inside the inherited interval.

| Prime cutoff | Number of primes | Gap width | Covered interior sites | Total incidences | Single hits |
|---:|---:|---:|---:|---:|---:|
| 138,433 | 12,879 | 1,010,262 | 1,010,261 | 2,761,901 | 250,044 |
| 133,769 | 12,479 | 1,004,380 | 1,004,379 | 2,742,857 | 249,429 |

Run `node verify-outputs.cjs at-138433.json at-133769.json` in this directory. The checker independently reconstructs the prime lists by trial division, verifies each residue, and visits every integer in the complete closed interval. Both endpoints have multiplicity zero. W383 independently replayed the 138,433 cutoff by crossing out residues backwards; its receipt is in this directory.

The [search implementation](https://github.com/tharunekam/math-work/blob/bd5e1a3d3dd60b3aba315f6f6d99c50dbfc098f4/research/math-fleet/workers/w388/research/reserve-exchange/multi-site/one-hole/covers/million/trim/reassign.cjs) and the exact [first](https://github.com/tharunekam/math-work/blob/bd5e1a3d3dd60b3aba315f6f6d99c50dbfc098f4/research/math-fleet/workers/w388/research/reserve-exchange/multi-site/one-hole/covers/million/trim/initial.json) and [second](https://github.com/tharunekam/math-work/blob/784b416fc27f6af1501bd4b7715a7b56eea72d68/research/math-fleet/workers/w388/research/reserve-exchange/multi-site/one-hole/covers/million/trim/second.json) group-reassignment parameters are archived on W388. These certificates establish constructive lower bounds for Y at the specified cutoffs. They make no assertion of global optimum.
