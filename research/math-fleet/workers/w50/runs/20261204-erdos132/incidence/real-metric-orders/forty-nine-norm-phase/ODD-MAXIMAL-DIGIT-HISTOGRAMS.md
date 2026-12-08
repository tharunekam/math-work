# Maximal odd one-grade configurations at a stable F49 place

Suppose n=2m+1 sites occupy distinct F49 digits at a single valuation grade. In an Erdős 132 counterexample the diameter D is the unique rare length. Pair counting gives at most m true lengths for n≥5. Suppose this upper bound is attained. Then each of the m−1 abundant lengths has at least n+1 edges. For n≥23 all six norm banks occur, and at most three of them can consist of a single true length by SHARP-EIGHT-ALL-RAMIFICATION.md. Every bank has at most 4n digit edges (its shell valency is eight); no bank can accommodate four abundant lengths. Thus each bank contains at most three true lengths except that the diameter bank may contain four, so m≤19 and n≥41 is impossible at once in the maximal case.

**At n=23,29,31,33,35,37 the maximal one-grade case is impossible.** At n=27 the only surviving budgets assign exactly two abundant lengths to every norm. At n=39 all six have exactly three abundant lengths. At n=25 only the eleven listed budget and diameter combinations survive the necessary tests. The results allow arbitrary absolute ramification.

For a test wave w on seven residues and a normal u of squared norm 1 or 3, put A(u,j)=Σ_{x∈S}w(j+u·x), W=Σw and r=nW mod 7 in {0,…,6}. The seven integers A(u,j) sum to nW, so seven times their sum of squares is at least (nW)²+r(7−r). Indeed an extremizing seven-tuple has all entries separated by at most one, since moving a unit from an entry at least two above another strictly lowers the sum of squares. With C(k)=Σ_j w(j)w(j+k), expansion over all eight signed normals of that norm and division by two gives the necessary inequality

  28 n C(0) − 4 ((nW)²+r(7−r)) + Σ_h 7 E_h Σ_u C(u·v_h) ≥ 0.

Here v_h is any vector of norm h. Multiplication by norm-one scalars is transitive on vectors of each fixed norm and preserves the normal shell; therefore the coefficients depend only on h. The baseline E_h≥(n+1)b_h−n [h=d] leaves m+1 edges. A linear inequality may be tested against its maximum over this simplex by adding all excess to the bank of largest coefficient. At order 31 one regime needs a simultaneous histogram check across the waves. Complements in 49 points give edge counts E'_h=E_h+196−8n, used for a final integer four-normal row-profile sieve at orders having nonempty spectra.

Replay `node odd-maximal-projections.mjs` for all nine orders. The JSON records the number of bank/diameter regimes, spectra and residual budgets. An admissible histogram is a necessary condition for a geometric configuration.
