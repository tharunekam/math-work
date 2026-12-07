# Four arithmetic progressions for the constant term of a cubic output index

Let \(S\in\mathbb Z[X]\) be any fixed cubic with positive leading coefficient and constant term \(s_0\). If
\[
                     2{,}000\mid s_0(s_0+1),
\]
only finitely many triangular integers \(m\) have \(D(m)=T_{S(10^k)}\) at nonnegative output indices. Equivalently, \(s_0\) is 0 or \(-1\) modulo 16 and, independently, 0 or \(-1\) modulo 125. The four residues modulo 2,000 are **0, 624, 1,375, 1,999**. There is no bound or valuation condition on the other three coefficients. The special constant term zero also has a shorter four-digit proof. [Zero constant term](CUBIC_ZERO_TERMINAL.md) · [Unrestricted-input reduction](CUBIC_LEADING_COEFFICIENT.md)

Suppose infinitely many triangular inputs exist. The polynomial reduction gives a genuine normalized quartic centered input \(R\) and positive interior cubic output coefficients; it covers signed or missing coefficients of the initially prescribed polynomial. Scaling the polynomial parameter by powers of ten leaves \(s_0\) unchanged. Write \(r=R(0)>0\) odd, \(Y=2s_0+1\). By the terminal signed-word identity,
\[
              B_0=5s_0(s_0+1),\qquad E_0=(9-r^2)/8-a_0
\]
for some input units digit \(a_0\in\{0,\ldots,9\}\). The hypothesis gives \(10^4\mid B_0\), hence \(10^4\mid E_0\), since trailing unsigned zero digits are exactly zero jumps. If \(5\mid r\), then \(a_0\equiv9/8\equiv23\bmod25\), impossible for a decimal digit. The normalized leading magnitudes 8 and 8000 both require \(5\mid r\), by the signed groups in the zero-constant proof. The only residual leading magnitude is 400. [Two phase exclusions](CUBIC_ZERO_TERMINAL.md)

## Group constraints at magnitude 400

Write \(g=r_4/4=100\eta,\ \eta=\pm1,\ r_1/4=10U,\ r_2/4=10z,\ s_1=2A,\ s_2=10B,\ s_3=40C\). The principal theorem gives \(B,z\) odd and \(5\nmid C\). The shortened signed and unsigned groups of consecutive digit jumps are
\[
\begin{array}{c|r|r}
 i&\text{signed}&\text{unsigned}\\\hline
 1&-rU& YA\\
 2&-20U^2-rz&2A^2+5YB\\
 3&-4Uz&2(YC+AB)\\
 4&-2z^2-\eta r&5B^2+8AC\\
 5&-4\eta U&4BC\\
 6&-4\eta z&8C^2 .
\end{array}
\]
These follow by stripping \(1,1,2,2,3,3\) common zeros respectively. Since \(s_0\equiv0,-1\bmod5\), \(Y\) is prime to ten. Given any lower boundary digit at the first group and the signed residue \(-rU\bmod10^w\), upward digit decoding therefore determines \(A\bmod10^w\) exactly. Here \(B_0\) may be nonzero, so its upper boundary need not equal the input units digit \(a_0\). Allow all ten possibilities for this first-group boundary. Allow independent boundaries in groups two through six. These conditions keep every genuine tuple.

Set \(M=100{,}000\). The four index classes modulo 2,000 have 200 lifts \(s\bmod M\). For each lift compute its actual terminal unsigned suffix \(5s(s+1)\bmod M\). For every odd \(r'\bmod4M\), compute \(q=(9-r'^2)/8\); its units digit is the unique \(a_0=q\bmod10\), since the signed terminal word is divisible by ten. Decode the five low signed digits of \(q-a_0\) starting at \(a_0\) and compute their unsigned residue. Retain \((2s+1\bmod M,r'\bmod M)\) whenever the two unsigned suffixes agree. Replacing \(r'\) by \(r'+4M\) changes \(q\) by \(-Mr'-2M^2\); therefore this checks every root. Per lifted \(s\), duplicate \(r\)-projections are discarded. There are 3,200 such paired lifts, yielding 2,240 distinct \((Y,r)\) at precision \(M\).

## Exhaustion

For precision \(m=10^w\) project the paired \((Y,r)\) values modulo \(m\), discarding duplicate pairs. For each projected pair and first-group boundary digit, lift the previous surviving residues of \((\eta,U,z,B,C)\). Every lift extends each of \(U,z,B,C\) by one independently chosen decimal digit. Compute \(A\) from group one using \(Y^{-1}\bmod m\), then require all the other five signed/unsigned residue pairs. Reducing an admissible higher-precision tuple gives a retained lower-precision tuple, including its boundary digit and sign, so exhaustive digit extension is sufficient.

| Precision | Distinct triples of \(Y,r,\) first boundary surviving | Surviving tuples |
| ---: | ---: | ---: |
| 10 | 40 | 2,560 |
| 100 | 320 | 44,928 |
| 1,000 | 144 | 5,888 |
| 10,000 | 288 | 2,432 |
| 100,000 | 0 | 0 |

Run `node cubic-zero-suffix.mjs` with the linked signed-word module in the same directory. At each precision the source compares the complete survivor lists from two algorithms. One starts from signed residues and reads from the low decimal position upward. The other tries all upper-to-lower digit walks for each unsigned residue. The computation uses integers of magnitude below \(2^{53}\) at all five precisions. Both orientations yielded the displayed table. Green_follow independently checked the coefficient rescalings and the valid relaxation at the first seam. The original proof for the four classes modulo 20,000 is retrievable at its pinned commit. The extension here checks the full five-digit terminal word even when it merely ends with four zeros. W125's earlier 24 individual-output exclusions modulo 2,000 concern different residues and arise from six forbidden three-digit suffixes. [Earlier modulus-20,000 proof](https://github.com/tharunekam/math-work/blob/b99e834e33611a36699ed164056f0d6c3bc413a6/research/math-fleet/workers/w9061561/language/affine-output/CUBIC_TERMINAL_PROGRESSIONS.md) · [W125's three-digit suffix exclusions](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/distribution/output-indices/fiber-gap/README.md)

These are ordinary mathematical and computational proofs. The unrestricted A087597 infinitude problem remains open. [Exhaustive progression replay](cubic-zero-suffix.mjs) · [Signed-word module](cubic-zero-terminal.mjs)
