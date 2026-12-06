# Individual-residue secant capacities in the rank-seven fourteen-residue case

Conditional MO 460505 research. Assume CAP-SECTIONS and WEIGHTED-CAP-SECTIONS: a 112-point short cap in PG(6,3), 109 vector hosts each having four short points, and a unique host through every nonshort point. Consider the support-31 histogram with weights 2:2, 3:17, 4:7, 5:5 and rank-seven nonzero-residue span. The signed-code classification in the earlier SIGNED-14-RANK6 work reduces the rank-seven case to 79 maximal forms, 77 caps, and 76 forms after the full-support hyperplane test; each retained form has 21 assignments of the two weight-two columns among the seven negative coordinates. This is a necessary-condition screen of that specific conditional case, not a root proof.

## Host columns keeping the residue points individual

Fix the fourteen residue projective points R, individually indexed, and their assigned weights. For every pair of distinct residue points i,j let E(i,j) be the other two points of their projective line. They are nonshort by the global cap property. Let E be the union of those sets. For an actual host B let S=B intersect R, a its number of weight-zero shorts, b its number of weight-three shorts. Then |S|+a+b=4. If |S|>=3, the three first residue points span B, so S must equal the entire intersection of that plane with R. In particular no rank-four residue quadruple is allowed as a host. For |S|<=2 all subsets are allowed in the relaxation.

Use a nonnegative variable for the number of hosts of each allowed (S,a,b). Its column has the following entries:
* 14 individual residue degrees, with coefficients 1[i in S], RHS 1+3w_i.
* 2 other degree sums, with coefficients a,b and RHS 81,170.
* For each point p of E, the coefficient 1[p lies in the union of E(i,j) for pairs from S], RHS upper bound 1.
* For each residue i, the pair capacities to the two other classes, coefficients a*1[i in S], b*1[i in S], RHS 81,17.
* Three pair capacities within and between the other classes, coefficients C(a,2),ab,C(b,2), RHS C(81,2),81*17,C(17,2).

The first sixteen rows are equalities, all remaining rows upper bounds. The secant capacity holds even when two distinct residue secants share a nonshort in the same host: the indicator counts that host only once. If a pair is hosted, its two nonshort secant points are in that host. Different hosts cannot contain the same nonshort. Each other pair is hosted at most once. Consequently every actual model produces a feasible integer vector, and allowing real nonnegative vectors only weakens the necessary conditions. This is stronger than a histogram-level host model.

For each excluded assignment an exact integer multiplier z on the rows has all upper-row entries nonnegative, all weighted columns nonnegative, and z dot RHS < 0. Hence any proposed nonnegative vector y gives 0 <= z dot A y <= z dot RHS < 0. The numerical discovery solver is not trusted for the exclusion.

## Exact result

The 1,596 assignments in the retained domain have 1,203 exact infeasibility certificates. The independent standard-library integer verifier regenerated every column from the projective coordinates and checked 1,231,596 columns. All weighted RHS values are between -752 and -8. Forty-four of the 76 forms have all 21 assignments excluded. Exactly 393 assignments, over 32 retained forms, are not excluded. Of these, graph4 form 2 has 12 assignments, graph4 form 3 has 21, and 30 kernel forms each have 12. The previous rank-six obstruction is unchanged. No histogram-rank pair is removed yet.

An additional exploratory strengthening exhaustively examined all 11,011 pair-containing vector planes (counted with the pair) per residual form, checked local cap extendability and all compulsory nonshort secant points on the plane, and discarded only columns dominated by another with identical degrees/pair counts and a subset of secant consumption. No additional numerical infeasibility was found among the 393 residual assignments. No realizability claim follows.

## Exact local replay receipt

The independent verify-host.py run exited 0 with stdout:
```
FORM COUNTS {'retained forms': 76, 'prior incidence exclusion': 1, 'invalid cap': 2}
EXACT CERTIFICATES 1203 COLUMNS 1231596 RHS RANGE -752 -8
FULLY EXCLUDED FORMS 44 of 76
REMAINING ASSIGNMENTS 393
```
Input and output SHA-256:
- graph14-4.json: 51462aeca28108244740e8cb1d53c528e67f0a2321814fffeecd23142b0d0add
- graph14-7.json: 01c0e60f3b167fdd24ba092da39892d80449a431de4a492542b269ec13d07706
- kernel14.json: f74cac9995f493eb11da99c347e973cc20a1a3b66297441196aadfd6132b7cc7
- rank7-14-unresolved.json: 3f31689cf5760d79cb02ddde09b018e493e01f8a778964b6fff04a1d77a75909
- host.py: 69410149ddc9fa4f9da4ca1dee51d792641b5663a3209f229d8656f4789a2a61
- finish.py: 6a071cb8f2d3f23985753b6ec4692f3b2ac2bd1c127fb3c1cd5b4c5a77f05430
- verify-host.py: d1281d12feab568293d872ab4abbb081144dadd0cfe783043d0c23ee3ca972e6
- full-certificates.json: e68bdcbd03e7787effc63ff64511006a2d9288daf7c5f65a8c7bf801684615de
- remaining-assignments.json: 218e8d391d0c5cd1a417ab69442b24036441e7fb3a0fdf6abbc84c33b5e3b3a3
- verify-host.stdout: 5792481ec29f39878f1003d5a16d84bf259e43c15acd9c8df869f48105bf0f1b

The first discovery process was interrupted after 752 durable certificates and resumed from the next row; the second added 451 exact certificates. The independent verifier checks the complete domain and uniqueness, including the complement. The full certificate bytes are preserved in the local replay archive; this document by itself is not an uploaded certificate bundle. No construction interval, W124 assignment, or central control record was modified. No Lean acceptance or upstream root proof is asserted.
