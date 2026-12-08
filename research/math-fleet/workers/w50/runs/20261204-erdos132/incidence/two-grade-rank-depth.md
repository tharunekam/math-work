# Strict depth in the rank-two singleton minimum grade

Independent continuation from d19ac98a18e78b12bc0ce4013dc5ca25d17fbc4b and bbeeb1b9d6cee517725245313d0a7f6e94be5669. The live foreground generation 3 is protected. No canonical claim or foreground write.

**Ordinary theorem.** Suppose a normalized real planar squared-distance configuration admits a characteristic-three residue reduction with singleton nonzero minimum palette and rank-two Gram quotient. Its split support is the three-corner support of the previous unit-grade classification (after possibly swapping coordinates): A=(0,0), B=(1,1), C=(0,1). The minimum-grade edges occur exactly between A and B. Suppose s is a nonzero element of the valuation ring of strictly positive valuation equal to the smallest higher distance valuation. Every higher distance is s times an integral element.

Then every pair within the same residue fiber has squared distance of valuation strictly larger than v(s). In particular, if there are only two distinct realized valuation grades, each of the three fibers is a singleton, so n=3, independently of the size of the upper palette, opposite residues, ramification, or residue field degree. If there are exactly three distinct grades and the highest grade is one doubling orbit, each fiber has at most three sites by the one-orbit four-point obstruction, hence n<=9. These conclusions replace the earlier looser rank-two bounds 17 (two grades) and 18 (three grades with rank-two first quotient), without assuming rank-two reductions at the second grade.

**Proof.** For any distinct P,Q in the same fiber, choose R,S in the other two occupied fibers so that P,Q,R have only higher-grade pair distances, and the reduced squared distances PS and QS are equal whereas RS has a different reduced squared distance. For fiber A choose R in C, S in B; for B choose R in C, S in A; for C choose R in A, S in B. Denote PQ=s*u, PR=s*v, QR=s*q, PS=t, QS=tq, RS=tr, all in the valuation ring. The twice-Gram matrix anchored at P is

    [ 2su,        s(u+v-q),   su+t-tq ]
    [ s(u+v-q),   2sv,        sv+t-tr ]
    [ su+t-tq,    sv+t-tr,    2t      ].

Its determinant vanishes by planar rank. In any integral domain, the determinant of the symmetric matrix with diagonal (sU,sV,W) and upper entries (sX,Y,Z) factors as

    s*(sUVW+2XYZ-UZ^2-VY^2-sWX^2).

Cancel s before reducing to the residue field. Here U=2u, V=2v, W=2t, X=u+v-q, Y=su+t-tq, Z=sv+t-tr. Since s and Y reduce to zero and Z reduces to a nonzero element, the residue of the remaining factor is -2*u_bar*Z_bar^2. Characteristic three is not two, so u_bar=0. Thus PQ is strictly deeper than s, as claimed. This argument works with any valued domain and any residue characteristic other than two once the specified corner pattern has been established.

If only two valuation grades are present, a distinct pair in any fiber would have valuation exactly v(s), contradiction. For three distinct grades with one highest doubling orbit, each fiber uses only that orbit; the one-orbit theorem bounds its size by three. Summing yields n<=9. This does not resolve rank-one minimum quotients, the singleton-highest ordering, or arbitrary grade/palette patterns, and the general unrestricted Erdős 132 root remains open.

TwoGradeRankDepth.lean is a new nine-declaration candidate containing the determinant factor, domain cancellation, residue map, exact six-distance anchored transfer, three finite corner witnesses, finite-configuration injectivity and cardinal bound, and the fiber sum. Its hypotheses explicitly retain the geometric Gram rank and valuation input; no stock/kernel verdict is claimed. The exact replay checks the determinant factor on signed integer samples and the divided determinant obstruction on all selected unit coefficients, low powers of four and two normalized scale units through six valuation depths.
