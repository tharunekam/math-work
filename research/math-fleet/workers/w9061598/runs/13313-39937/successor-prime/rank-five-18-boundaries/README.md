# E1052 rank-five boundary with eighteen low labels

The existing depth-21 enumeration at the strict cutoff `2^50` has 6,489 rows of length eighteen across 19 of its 169 initial seeds. The table stores the floor of the multiplicative deficit and the ceiling of the tail bound, each scaled by `10^26`, and the least successful dyadic exponent between 50 and 84. The replay reconstructs all rows from the frozen seeds, checks every ordered SHA-256 fingerprint and verifies the strict inequality independently for every recorded cutoff.

The tail at the existing boundary already falls below the deficit on 5,308 rows. On the other 1,181 rows, a further simple prime is forced below `2^k`, with largest exponent 63. The table alone leaves these rows open. Its bound includes the independently certified `r > 2^52` and the `2^56` lower bound on a variable simple root.

Run `node replay.cjs` from this directory. Its mathematical model and first forest replay are in the parent directory, as for the length-nineteen companion certificate.
