# Four-term progression-free subsets of 84 consecutive integers

The exhaustive integer search gives maximum cardinality 39. It finds six labelled extremal boards, forming three reflection pairs. The minimum interval lengths 84 for 39 points and 87 for 40 points were already recorded by Bert Dobbelaere in 2020. [OEIS A225745](https://oeis.org/A225745)

## Exhausting the halves

Orient a board of size 39 or 40 so that its denser half is on the left. The left half then has at least 20 selected points. The position-ordered enumeration and the independent enumeration on even and odd positions both produce the same ordered list of 2,878,832 masks. The SHA-256 digest of their little-endian 64-bit encodings is `044371f082918d100149a457e170d1d9aa6678fdac1d01cdf9cbb9f209191c28`. The list has 2,782,476 masks of population 20, 95,418 of population 21 and 938 of population 22.

For each mask, the search enumerates an opposite half of the required cardinality. A selected triple forces the last point of its four-term progression to be absent. The maximum size of a progression-free subset of each remaining 21-site block bounds the number of available insertions. When the remaining blocks cannot reach the target the search closes that branch. Otherwise it considers both values of the first available bit. All completions of size 40 were exhausted. Any larger board would contain a subboard of size 40.

All three oriented 39-point boards have left mask `3676767661293`. Their right masks are `3962437641522`, `3910931588402` and `4080582796594`. Reflection gives the other three. The files `sharp.json`, `exact-split.mjs` and `parity-domain.mjs` give the counts, programs and input hashes for reproduction.

## Maximal placements in a 90-site interval

Each of the six extremals has seven possible translations into 90 sites. Every one of the 51 vacant sites in each translation completes a four-term progression if inserted. The 2,142 concrete obstructions are recorded as triples of zero-based vacancy, progression start and positive step in `single-insertions.json`. Consequently every progression-free 90-site board with at least 40 points has at most 38 in each window of length 84. For a hypothetical 42-point board, at least four of the six discarded sites must be occupied at each of the seven window positions. The two exterior six-site masks then have 117 oriented possibilities, or 63 up to reflection, after testing their internal progressions.

The witness and the maximality of all 42 translations have ordinary Lean sources in this directory. The exhaustive sharp classification uses integer enumeration. The separate width-84 Lean workflow targets the unconditional bound of 40 using 96,356 explicit geometric certificates. Each claim has its own checker receipt.
