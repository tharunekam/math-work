# Extending the optimum to every masked nonunit

Exactly 653 members of the same 859-family stock bank suffice for all 136,896 nonunit inputs at or below 10¹⁷ passing the original progression and masks. The 649-family optimum for the registered interval extends by precisely four triples. For the four smaller inputs it missed, the following additional triples (a,d,f) provide the required divisibility.

| Input | Triple |
| ---: | --- |
| 260593137604801 | (673, 1, 1929) |
| 8805977271001 | (277, 1, 2974) |
| 46748992563001 | (709, 1, 14) |
| 4542197751001 | (191, 1, 1414) |

For the matching lower bound, the new certificate lists 653 distinct admissible inputs with disjoint sets of usable original families. Exactly 591 have one choice, 58 have two, and four have three. The independent lower verifier checks all 859 triples on each selected input. The upper verifier constructs all three ordered denominators and the weighted divisor relation on every nonunit.

Run `node verify.mjs ORIGINAL_LEAN complete-nonunit-certificate.json`.
