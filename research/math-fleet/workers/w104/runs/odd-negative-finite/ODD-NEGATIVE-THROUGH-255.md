# Complete classification for all signed negative odd offsets through 255

For m≥6, q=2^m, and every odd 1≤h≤255, the power with exponent q−h modulo q²−1 is a four-uniform permutation exactly in the seven cases in the table. Here the exponent is taken in its positive residue class; a negative signed value denotes the corresponding inverse power, with value zero at zero.

| m | h | Signed q−h | Orbit |
|---:|---:|---:|---|
| 7 | 63 | 65 | Gold 6 |
| 7 | 111 | 17 | Gold 4 |
| 7 | 115 | 13 | Kasami 2 |
| 7 | 123 | 5 | Gold 2 |
| 9 | 255 | 257 | Gold 8 |
| 6 | 65 | -1 | inverse |
| 7 | 129 | -1 | inverse |

For positive q−h the [geometric theorem](../variable-negative/ALL-NEGATIVE-ODD-OFFSETS.md) treats all sufficiently large degrees with an explicit fourth-power cutoff for each offset. The cases h=1,3 use the direct q−2 fibre and the prior W23 all-degree q−3 theorem, respectively. Below the individual cutoffs there are 7,771 cases with h≥5, of which 3,686 are nonunits, five are named four-uniform permutations, and 4,080 have original six-input certificates. The verifier evaluates all 24,480 inputs in the specified quadratic towers. The analogous six-bit subset has 1,436 cases, 683 nonunits, one named case and 752 six-input certificates. Its sole positive-exponent four-uniform permutation is d=65 at (m,h)=(7,63).

The discovery searches both the real ground-field and relative-trace-one derivative polynomials. The secondary search allows three ground pairs, two of either kind and one of the other, or three trace-one pairs. The complete table also uses the independently replayed small-field sources when neither real search succeeds. The verification itself evaluates actual powers at all six inputs without assuming how the witnesses were discovered. The code checks each base modulus, the tower constant, the exponent and the exact partition of the finite exceptions. Row format is m,h,low binary modulus,η,output,and three packed input representatives, with translation by the field element one giving their partners.

For h>q only m=6,7 can occur. The supplement directly enumerates the full differential histograms of all 160 such powers. There are 78 nonunits, 80 units of uniformity greater than four, and two inverse powers of uniformity four. Its second implementation performs binary polynomial multiplication without logarithms. Together with the [positive-offset eight-bit classification](../odd-offsets-finite/ODD-OFFSETS-THROUGH-255.md), this gives fourteen signed parameter pairs across both signs; no other four-uniform permutation occurs at any half-degree m≥6 in this window.

    python3 verify.py 255 certificate
    python3 verify.py 255 certificate --build
    node overhang/verify.mjs

These are ordinary results with finite-field certificates. The all-dimension registered classification is a larger distinct statement.
