# A five-digit terminal test for cubic output indices

Let \(S(X)=s_0+s_1X+s_2X^2+s_3X^3\) be an integer cubic with positive leading coefficient. An infinite family of triangular inputs yielding \(T_{S(10^k)}\) requires \(s_0\) to avoid the 1,456 residue classes modulo 100,000 certified below. There is no restriction on the three nonconstant coefficients. The earlier quartic-input reduction applies to every integral cubic, including signed or missing interior coefficients. Parameter scaling leaves \(s=s_0\) unchanged. [Phase reduction](CUBIC_LEADING_COEFFICIENT.md) · [Terminal equations and word convention](CUBIC_ZERO_TERMINAL.md) · [Preceding terminal progressions](CUBIC_TERMINAL_PROGRESSIONS.md)

Suppose \(200\mid s(s+1)\). There are 2,000 such residues modulo \(10^5\). The exact five-digit test excludes 1,456 of them and leaves 544 open. In particular the following sixteen *entire* residue classes modulo 2,000 are excluded.
\[
0,\ 199,\ 375,\ 399,\ 624,\ 824,\ 975,\ 999,\
1000,\ 1024,\ 1175,\ 1375,\ 1600,\ 1624,\ 1800,\ 1999 .
\]

In any infinite family the reduction gives normalized leading magnitude 8, 400, or 8000. Write \(r=R(0)>0\) odd and \(Y=2s+1\). Now \(1000\mid5s(s+1)\), so the terminal unsigned word ends with at least three zero jumps. The signed word \(E_0=(9-r^2)/8-a_0\) therefore vanishes modulo 25. If \(5\mid r\), this would force \(a_0\equiv9/8\equiv23\bmod25\), impossible for a decimal digit. Both phases 8 and 8000 require \(5\mid r\), so the phase-400 calculation suffices for the full cubic theorem. Since \(5\mid s(s+1)\), \(Y\) is a unit modulo every power of ten, as required by this calculation. [Endpoint restrictions in phases 8 and 8000](CUBIC_ZERO_TERMINAL.md)

For each possible \(s\bmod10^5\), enumerate the odd residues \(r\bmod4\cdot10^5\) and compare the unsigned word of the unique terminal signed residue \((9-r^2)/8-a_0\), starting at \(a_0\equiv(9-r^2)/8\bmod10\), with \(5s(s+1)\bmod10^5\). Propagate each remaining pair \((Y,r)\) through the six signed/unsigned coefficient groups. At each of five precisions, both signed orientations enumerate exactly the same rows, including every sign, \(U,z,B,C\) and the selected common lower seam. The source and derivation of these tests are in the terminal-equations paper. Keeping only the \(Y\)-projection at the end is a relaxation: if no local tuple has the target \(Y\), no exact global word exists. The 544 indices that pass receive no assertion of existence. The counts are as follows.

| Decimal width | Distinct \((Y,r)\) projections | Surviving parameter tuples | Nonempty projected seam profiles |
| ---: | ---: | ---: | ---: |
| 1 | 8 | 2,560 | 40 |
| 2 | 64 | 44,928 | 320 |
| 3 | 320 | 25,760 | 720 |
| 4 | 2,240 | 14,208 | 1,648 |
| 5 | 22,400 | 30,240 | 3,648 |

Run `node cubic-zero-suffix.mjs 200` beside its imported terminal helper. The receipt gives the exact list of 544 surviving residue classes modulo 100,000; subtraction within the specified divisibility classes recovers every excluded residue. The terminal obstruction uses only the constant term of the originally specified polynomial, including negative constants. [Executable](cubic-zero-suffix.mjs) · [Complete residue receipt](cubic-zero-suffix-200.json)
