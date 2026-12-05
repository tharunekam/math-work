# Negative odd offsets through 255 in half-degrees six through nineteen

For q=2^m and odd 1≤h≤255 with q>h, every one of the 1632 cases in 6≤m≤19 is classified. There are 761 nonunits, 14 prior W23 q−3 exclusions, five named four-uniform permutations, and 852 direct six-input exclusions. The independent carryless verifier checks all 5112 inputs at the original exponent.

| m | h | q−h | Family |
|---:|---:|---:|---|
| 7 | 63 | 65 | Gold 6 |
| 7 | 111 | 17 | Gold 4 |
| 7 | 115 | 13 | Kasami 2 |
| 7 | 123 | 5 | Gold 2 |
| 9 | 255 | 257 | Gold 8 |

Each raw row records m, h, the low part of a primitive modulus, the tower constant η of absolute trace one, the output, and three disjoint consecutive input pairs represented by their even member, followed by the discovery method. Encoding A+qB represents A+Bω with ω²+ω=η. The direct search uses ground-field generator logarithms; the independent replay recomputes every power using carryless polynomial multiplication without logarithms.

    node search.mjs
    node verify.mjs

For the entire Mersenne subfamily q+1−2^j at arbitrary m and j consult [ALL-ANTIPODAL-DIFFERENCES.md](../../variable-negative/ALL-ANTIPODAL-DIFFERENCES.md).
