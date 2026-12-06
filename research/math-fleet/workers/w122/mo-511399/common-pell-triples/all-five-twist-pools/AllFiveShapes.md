# Eleven published five-input branch shapes

For each of the eleven marked models with five known positive inputs in `../pell-secant-orbits/source-models.json` (relative to the W122 `mo-511399` directory), reduce the fraction

\[p/q=C(B-A)/(B(C-A)).\]

The source list and the two finite ceilings are explicit in the verifier. Over all eleven ordered fractions, the coefficient range \(0<A<B<C\le50000\) and input range \(1\le x\le262144\) comprise **15,528 primitive triples and 4,070,572,032 individual tests**. Necessary quadratic-residue tests leave 102 cases. Integer Newton square root and multiplication certify 56 square incidences. Each individual ordinate and input is included in `five-shape-box.json`. The stored public source mark lists allow a known fifth above the input cutoff; these are not counted in the box. No chart in the box reaches six.

Write \(A=at,B=bt\) with coprime \(a<b\). The reduced denominators yield \(\alpha=(a,q-p),\beta=(b,q),\gamma=(b-a,p)\), \(t=(qa-(q-p)b)/(\alpha\beta\gamma)\), \(C=(p/\gamma)(a/\alpha)(b/\beta)\). For every divisor triple enumerate all positive \(u=a/\alpha,v=b/\beta\) with \(uv\le 50000\gamma/p\), the numerator positive, and \(b\equiv a\pmod\gamma\). Verify the three exact gcds and primitivity. This is the previously established rational-ray parametrization. The bound applies to the largest physical coefficient, allowing both reduced coordinates to vary.

For each prime the sieve computes the parity of three nonresidue indicators and handles zero residue explicitly. Each set bit surviving all sieves triggers an exact square test of the original three-factor integer product. Run `node verify.mjs box` in this directory. The other two commands reproduce grouped Mordell–Weil searches on the sampled twists and the opposite real branch ordering. Their finite outputs are separate from the coefficient box.
