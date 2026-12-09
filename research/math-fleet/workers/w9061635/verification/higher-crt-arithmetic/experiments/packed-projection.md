# Packed projected CRT experiment

The experiment packs each safe-integer projected residue and its subset mask into one exact integer in a Float64Array. The available coarse precision is 50 minus the larger half's number of bits. Every candidate is reconstructed with BigInt arithmetic and checked by the existing exact predicate.

Five complete small catalogues and three larger sampled ranges matched every recorded baseline field. The three measured larger ranges took 2.765, 2.021 and 2.373 seconds for the packed version, compared with 2.023, 1.558 and 1.874 seconds for the original implementation.

The production search keeps the original exact BigInt meet-in-the-middle implementation. This experiment remains available to prevent repeating an unsuccessful optimization. These are ordinary arithmetic comparisons. Native Lean verification of the current Wilson proof package remains pending.
