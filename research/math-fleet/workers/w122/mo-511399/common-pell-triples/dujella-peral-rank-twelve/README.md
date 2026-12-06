# A bounded positive-chart search on the Dujella–Peral rank-twelve curve

Dujella and Peral give twelve independent rational points on a split elliptic curve of rank twelve. Using all twelve points, we tested **863840 nonzero coefficient words up to global sign**, with all four rational two-torsion translates, for a total of **3455360 abscissas**. None supports a positive integer input on a positive integral chart. This is a finite search in the published subgroup. It leaves larger coefficient words open. [Dujella and Peral, section 2, pp. 6–7](https://web.math.pmf.unizg.hr/~duje/pdf/highranktriples.pdf#page=7)

The searched region is the union of the cube |mᵢ|≤1 and the ball Σ|mᵢ|≤7. Up to simultaneous sign, the cube has 265720 nonzero words and the ball has 696032. Their intersection has 97912. These counts follow by choosing the support, assigning signs and distributing a positive absolute coefficient to each support entry. The implementation computes all half-words on the first and last six generators, and combines only those satisfying the region condition. All group calculations use exact rational arithmetic.

On the published minimal equation put Z=4x+5448727291190824028230629 and V=8y+4x+4. The roots of V² are 0,7253637022698264712379865,9092544850874207372312025. The verifier reconstructs every weighted projective coordinate from the printed rational point and checks the cubic. Dividing the abscissas and roots by their common gap factor 15 gives the primitive ordered gaps p=483575801513217647491991 and q=606169656724947158154135.

For a reduced transformed abscissa N/D, a positive chart requires N>2qD and q(q−p)D²<pN. Exactly 42 coordinates pass. For each, all integers 2≤k<(N/(qD)) are tested as the possible first integral factor. None of the combined 1516565 candidates makes the second ratio k(N−pD)/(N−kpD) integral. Thus every rational origin is excluded on each of the tested coordinates. [Origin argument](../EffectiveAllRationalCharts.md)

Run `node verify.mjs` to reproduce both regions, the torsion translations, the denominator tests and the integral ratio checks.
