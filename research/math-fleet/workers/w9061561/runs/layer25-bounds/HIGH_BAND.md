# High and low differences on the 25-digit layer

Let $T_n=n(n+1)/2$. For a 25-digit decimal integer $m$, keep the 24 absolute differences between adjacent digits in their original order, retaining any initial zeros for comparisons. Interpret the result as the integer $D(m)$.

## Exhaustive high-output interval

The inequality $D(m)\ge 999\cdot10^{21}$ means that the first three of the 24 differences are all nine. Two decimal digits differ by nine exactly when one is zero and the other is nine. Since an ordinary decimal representation begins with a nonzero digit, the first four digits of $m$ must be 9090. Conversely every 25-digit integer beginning with 9090 has all three required differences. Thus this output condition picks out the single half-open interval
$$
  9090\cdot10^{21}\le m<9091\cdot10^{21}.
$$
The strictly increasing triangular numbers in the interval have consecutive indices
$$
  4{,}263{,}801{,}121{,}066\le n\le4{,}264{,}035{,}647{,}130.
$$
The two programs below compute these exact endpoints by different methods.

The primary search divides the interval by the first five input digits, uses 5-digit lookup tables, tests whether $8D+1$ can be square modulo 1,261,260 and compares surviving radicands exactly with consecutive integer squares using base-$10^5$ arithmetic. Its floating-point square root supplies only a starting value for the exact comparison. The second program traverses the entire interval in one pass using three 8-digit words, sieves directly for triangular residues modulo two odd integers, and brackets each surviving value with exact BigInt triangular numbers. Both run an end-to-end positive control on the verified 24-digit member. The second program also checks 16,385 evenly spaced values against the literal decimal definition of $D$ and direct BigInt modular arithmetic.

None of the 234,526,065 inputs in the high-output interval has a triangular difference. The previous exhaustive low band covered 315,604,188 triangular inputs with $D<10^{20}$. The two bands are disjoint. Together they rule out 550,130,253 inputs in the 25-digit layer and show every qualifying pair satisfies
$$
   10^{20}\le D(T_n)=T_j<999\cdot10^{21},
   \qquad 14{,}142{,}135{,}624\le j\le1{,}413{,}506{,}278{,}726.
$$
Both index endpoints follow by direct comparison with consecutive triangular numbers. These are finite computational exclusions. The full 25-digit census covers the rest of this layer. [Census run](https://github.com/tharunekam/math-work/actions/runs/47902708068)

Run `node layer25-bounds.js` and `node verify-high-band.js` in this directory. The JSON receipt records the two resulting counts separately because the two sieves use different moduli and decision procedures.
