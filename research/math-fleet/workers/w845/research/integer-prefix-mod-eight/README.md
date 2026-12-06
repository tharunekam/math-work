# The integer-flat 136 prefix extends modulo eight through 20,400

The nine rows in `true-136-seed.json` reproduce the published integer seed. Their extension is given by one hexadecimal nibble per four consecutive signs, low bit first, with a one denoting a negative sign. Every original sign is retained. The period 10,080 of the compulsory parity mask includes a 44-degree run of zeros, met twice within the certificate.

Run `node verify-bridge.js mod-eight-through-20400.json true-136-seed.json`. The verifier convolves all nine ordinary raw series modulo 8. It uses NTTs of length 65,536 over the prime 7,340,033, reducing coefficients after each factor. The unreduced convolution coefficient is at most 49(20,401), below the prime. An independent direct product of the seed is available from its previously archived certificate. The search is reproducible with `node find-bridge.js true-136-seed.json > rebuilt.json`.

For the search, represent the w-th row by (1−2T_w)/(1−x^w), where T_w=(1−x^w) times the series of negative signs. Multiplying all factors modulo 8 gives 1−2ΣT_w+4Σ_{u<v}T_uT_v after multiplying by the unsigned denominator. The final sum needs only binary coefficients and is maintained by exclusive-or. Within a newly searched block [a,b] with b<2a, the effect of all fresh signs is affine. The independent verifier uses polynomial multiplication instead.

The integer coefficient at degree 137 is −9. The result certifies two complete cycles of admissible residues from the integer seed. The separate previously published infinite modular construction uses a different initial signing.
