# Decimal digit conditions on a cubic output's leading coefficient

Write \(D(m)\) for the integer formed by absolute differences of neighboring decimal digits, and \(T_n=n(n+1)/2\). Fix an integer cubic \(S\) with positive leading coefficient \(a\). If infinitely many triangular \(m\) have \(D(m)=T_{S(10^k)}\) with nonnegative integer index, the following restrictions apply to \(a\) alone. They refine the necessary valuation gap \(\nu_2(a)-\nu_5(a)\ge2\). [Principal valuation theorem](CUBIC_LEADING_COEFFICIENT.md)

Set \(t=\nu_5(a)\). The gap makes \(U=a/(4\cdot10^t)\) a positive integer prime to five. The normalized cubic leading coefficient is \(s_3=4\cdot10^{t\bmod3}U\), since parameter shifts multiply the original leading coefficient by an integral power of \(10^3\). The principal theorem leaves one possible normalized leading magnitude \(|r_4|\) for each \(t\bmod3\). Its sixth signed and unsigned digit groups \(E_6,B_6\) have the following necessary forms after stripping their common trailing decimal zeros.

| \(t\bmod3\) | \(|r_4|\) | Zeros removed | Unsigned word \(b\) | Signed value \(e\) | Initial input digit |
| --- | --- | --- | --- | --- | --- |
| 0 | 8 | 1 | \(8U^2\) | \(e\equiv4\bmod8\) | 8 |
| 1 | 400 | 3 | \(8U^2\) | \(e\equiv4\bmod8\) | 2 |
| 2 | 8000 | 5 | \(8U^2\) | \(e-b\equiv8\bmod16\) | 8 |

The principal theorem gives \(e=\pm4V\) with \(V\) odd in the first two rows. In the last it gives \(e=\pm8V\) with \(V\) and \(U\) of opposite parity. In every row \(b=8U^2\) is a unit at five. The input is \(m=(R^2-9)/72\) for the centered polynomial \(R\), with leading term \(r_4^2X^8/72\). For the three magnitudes its coefficient is respectively \(8/9\), \((2/9)10^4\), and \((8/9)10^6\). The initial repeated input digit is therefore 8, 2, or 8. It persists down to the first nonzero difference in the highest unsigned group. Leading zero differences keep this digit fixed. Removing trailing zero differences likewise leaves the preceding walk intact. [Archived upper-group construction](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/fresh-positive/quartic-terminal-construction.md)

## Necessary residue classes

For \(t\equiv0,1\bmod3\), the necessary classes of \(U\bmod125\) are those with \(U\equiv2,3\bmod5\), excluding \(58,67\bmod125\). This leaves 48 of the 100 unit classes. For \(t\equiv2\bmod3\), the necessary classes modulo 125 are
\[
 4,8,12,13,14,17,33,36,37,38,39,42,54,58,61,62,\;
 63,64,67,71,83,86,87,88,89,92,108,111,112,113,117,121 .
\]
These are 32 of the 100 unit classes. A leading coefficient outside its list gives finiteness for every fixed cubic with that leading coefficient.

Read the last three digits of \(b\), padding a shorter word with leading zeros. An unsigned digit \(w\) allows exactly those transitions \(x\to x'\) in \(0,\ldots,9\) with \(|x-x'|=w\). Their signed contribution is \(x-x'\). Use all ten possible input digits at the beginning of the suffix. The omitted prefix may be given positive signs when computing the full signed residue. Flipping any of its signs changes the number by a multiple of 2000, which vanishes modulo both 8 and 16. Enumerate the three allowed transitions and apply the congruence in the table. Equivalently, a choice of signed jumps must have partial sums of range at most nine and the required residue. In the first two rows the requirement is \(e-b\equiv4\bmod8\), and in the last it is \(e-b\equiv8\bmod16\). The difference depends only on those three digits. They depend on \(U\bmod125\) since \(8(U+125)^2-8U^2\) is divisible by 1000. This proves completeness of enumerating one unit representative per class.

A shorter consequence in the first two rows is that the tens digit of \(8U^2\) is odd. Choose the sign matching the units jump. Flipping the tens term is the only way to change a multiple of eight by four modulo eight. Thus \(U\equiv\pm2\bmod5\). In the last row let the tens and hundreds digits be \(v,w\). Changing their signs gives terms \(\pm20v,\pm200w\); all higher sign changes vanish modulo 16. To get residue eight, \(w\) must be odd or \(v\equiv2\bmod4\). The three-step walk imposes the additional restrictions recorded above.

## Checking an entire leading coefficient

For prescribed \(a\), begin at the single leading digit in the table. Read all decimal digits of \(8U^2\) from most to least significant. Retain a state for each possible current input digit and signed residue. On a transition through unsigned digit \(w\), update the signed residue to \(10e+x-x'\) modulo the relevant modulus. Apply the indicated congruence at the end. Rejection proves finiteness for the prescribed cubic. Acceptance leaves the other six groups and their boundary conditions to be checked.

Run `node cubic-leading-digits.mjs` to print the residue lists. Adding a positive integer argument tests its entire leading word. The executable compares the suffix computation against independent sign enumeration on 2,400 cases and the full-word computation against an exact integer walk on 1,200 cases. W870 independently reconstructed the three-digit lists from least to most significant position across all pairs of decimal digits. Both residue sets agree. The principal valuation proof is independent of these extra tests. [Standalone executable](cubic-leading-digits.mjs)
