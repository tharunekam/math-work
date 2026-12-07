# Two inputs and their ordinate ratio determine each of twelve five-mark models

On each of the twelve five-input charts in the table, any two of the five positive inputs, together with their ordinate ratio, determine the primitive positive integer coefficient triple uniquely. This holds over all coefficient heights and includes Sadowski's specialization at \(t=9932\).

## Reconstruction

Fix positive inputs \(x<u\) and reduced ordinate ratio \(m/n>1\). For \(F(z)=(1+az)(1+bz)(1+cz)\) with \(0<a<b<c\), the required relation is \(n^2F(u)=m^2F(x)\). Each ratio \((1+su)/(1+sx)\) is strictly increasing with \(s>0\). A solution thus requires \(n^2u^3>m^2x^3\) and
\[
 n^2(1+au)^3<m^2(1+ax)^3.
\]
The latter yields a finite integer interval for the least coefficient; doubling followed by exact bisection suffices.

For any such \(a\), set \(U=n^2(1+au),W=m^2(1+ax),L=Uu^2-Wx^2,B=Wx-Uu,C=W-U\). The limiting bound \((u/x)^2\) on the product of the other two factor ratios shows that \(L>0\) is necessary. Expansion gives
\[
 (Lb-B)c=Bb+C,\qquad(Lb-B)(Lc-B)=UW(u-x)^2.
\]
Both factors on the left are positive: the bound \((1+cu)/(1+cx)<u/x\), used in the defining equality, gives exactly \(Lb>B\). Since \(b<c\), the first factor is strictly smaller than the square root of the right-hand side. Consequently all possible middle coefficients lie in the finite interval
\[
 b>\max\{a,B/L\},\qquad
 b\le\left\lfloor\frac{B+\lfloor\sqrt{UW(u-x)^2-1}\rfloor}{L}\right\rfloor .
\]
The linear identity determines \(c\); the implementation directly checks coefficients, primitivity, both squares and the ratio.

## Complete enumeration

The first eleven charts and marked input lists are the five-mark rows in the [existing source table](../../pell-secant-orbits/source-models.json). The twelfth is the [previously classified Sadowski specialization](https://github.com/tharunekam/math-work/commit/55f396749aebc23bd19b3d635756c79bf6e0b452) at \(t=9932\). Its primitive triple is \((1,119191,1183924204)\) and its fifth input is \(222743219182025507229956\). The verifier recovers and tests every original ordinate independently.

Across all 120 input pairs, the exact coefficient intervals contain 1209834 pairs \((a,b)\). There are 123 primitive increasing triples satisfying the scaling identity, counted by input pair. Testing both squares leaves exactly 120 triples, each the original chart.

## Positive replacements outside these twelve charts

The same reconstruction yields two genuine replacements of \((24,25,1092649)\). Keeping inputs \(1,70\) and their ordinate ratio gives \((12,42049,1092649)\) with ordinates \(772850,435125251\). Keeping inputs \(1,2\) gives \((12,1249,1092649)\) with ordinates \(133250,369495\). Unrestricted norm-orbit certificates show these are all their positive inputs: 16 square classes for the former and eight for the latter.

Run `node verify-two-input-ordinate-ratios.mjs` to reproduce every coefficient interval, primitive solution, and the two complete new fixed-chart derivations.
