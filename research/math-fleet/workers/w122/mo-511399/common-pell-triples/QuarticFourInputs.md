# Four positive inputs on a quartic coefficient family

For each integer t≥2 set B=t²+2 and

    C=B⁴−4B³+5B²−3B+1=t⁸+4t⁶+5t⁴+t²−1.

The primitive coefficient triple (1,B,C) has four distinct positive inputs in the following order:

    B−1,   (t²−t+1)²−1,   (t²+t+1)²−1,   R=t⁶+2t⁴+t²−2.

To verify the first input, use 1+C(B−1)=B(B²−B+1)(B−2)². The full product has square root B(B²−B+1)(B−2). For R=B³−4B²+5B−4 one has C=1+B+BR. Consequently 1+CR=(1+R)(1+BR), giving square root (1+R)(1+BR).

For e=±1 put x_e=(t²+et+1)²−1. All three individual factors, in coefficient order 1,B,C, are squares with the explicit roots

    t²+et+1,
    t³+et²+2t+e,
    t⁶+et⁵+3t⁴+2et³+2t²+et−1.

These identities follow by expanding. For t≥2 the displayed inputs increase strictly: the first difference is t³(t−2)+2t(t−1)−1, the middle difference is 4t(t²+1), and R−x₊=t⁶+t⁴−2t³−2t²−2t−2 is positive. Both coefficients B,C exceed 1 and C>B. The accompanying Lean module states and proves the four polynomial identities and their combined ordered positive-input formulation with parameter t=z+2, z≥0.

The specializations t=2,3 reproduce (1,6,595) and (1,11,9890) in GeneralInputs.md, and t=4 gives the previously classified (1,18,83215) in FurtherIncidences.md. The larger examples t=6,7 give (1,38,1872755) at 37,960,1848,49282 and (1,51,6247450) at 50,1848,3248,122498. This construction was isolated from primitive triples of individually square coefficient factors over a wider range of prescribed input pairs.

## Every fixed positive rational input occurs only finitely often

Fix x>0 rational and write P(B)=(1+Bx)(1+Cx), of degree five in B. The factor 1+x is a fixed positive rational constant. If (1+x)P(t²+2) is a rational square at infinitely many integers t, then its squarefree polynomial part in t has at most two geometric zeros. Otherwise the square-root cover has positive genus and clearing the fixed denominators gives infinitely many integral points, contrary to Siegel's theorem.

Each odd-multiplicity finite root of P other than 2 gives two distinct odd roots in t. A possible root at B=2 gives even multiplicity after substitution; in fact P(2) may vanish for exceptional x. The number of odd roots of P is odd, and at most one can be different from 2, so P has just one odd root. The root B=−1/x of the first factor never meets the second. Indeed C−B=B⁴−4B³+5B²−4B+1 is positive at a negative B. Thus C+1/x would be a monic quartic square. Its forced monic quadratic root starts B²−2B+1/2, whose square has linear coefficient −2 whereas C has linear coefficient −3. This contradiction proves the claim. [Siegel's theorem for integral points on affine curves](https://link.springer.com/article/10.1007/s00209-022-03030-7)

## Finite searches

    node quartic-four-search.mjs

For 2≤t≤4096 the checker verifies every displayed input and exact ordinate. It tests every x≤262144, the archived height reservoir, structured integer heights from squares near the two marked roots, signed chords and tangents, and the rational halves and translates of the marked pairwise chords. In total the input interval covers 1,073,479,680 parameter/input pairs. Another 5,122,953 structured heights beyond that interval receive residue tests, and 28 survivors receive exact square-root tests. The group search examines 81,900 signed chords, 24,570 divisible chords, 98,280 half-coordinates and 966,420 translations. No fifth input was found.

The complete continued-fraction projection through 10^350 on every fiber 2≤t≤45 returns exactly the four displayed inputs. It visits 40,224 squarefree classes, retains 7,364 after local tests, and checks 10,308 projected candidates. For a normal replay run the existing solver in the sibling directory:

    node ../pell-secant-orbits/switched-full-kernel.mjs quartic-four-kernel-inputs.json 350

The complete positive-input question at arbitrary heights on these fibers is stronger than these finite tests.
