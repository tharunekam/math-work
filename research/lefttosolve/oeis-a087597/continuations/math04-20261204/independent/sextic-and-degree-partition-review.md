# Signed sextics and the degree-four output partition

For a degree-four output index in the specified denominator-three plateau, only input degrees five and six require coefficient searches. At degree six, the branch with a nonzero linear term forces a negative quadratic output-index coefficient. I verified that the signed sextic reconstruction covers every coefficient at each fixed positive leading value. I replayed its initial \(1\)–\(12\) interval and its separate run at \(40\). I also checked the later baseline receipts through \(100\) for disjoint coverage, arithmetic totals and empty hit lists. The intersection of these results with the other branches excludes leading values \(1\)–\(100\) throughout this restricted degree-four output class. The analysis gives no conclusion about infinitude for the full A087597 sequence. No Lean or official checker ran.

## Allowed input degrees

Let \(S\) be the nonconstant integral output index, normalized by \(S(0)\ge0\), and \(p=\deg P\), \(s=\deg S\). Assume \(Q=S(S+1)/2\) is the stable output of triangular inputs with indices \(P(10^k)/3\), has nonnegative coefficients and satisfies \(2s<2p\). The leading coefficient of \(S\) is positive, since a negative one would force \(S(x)=-1/2\) at some positive \(x\), contradicting nonnegativity of \(Q(x)\).

For \(R=\pm(2P+3)\) with \(R(0)>0\), its second-highest supported exponent \(u\) satisfies \(p+u=2s\). This uses the unique second-highest cross term in \(R^2\) and the exact support equivalence between its internal coefficients and the groups of \(Q\). If \(p=2s\), the only supported degrees of \(R\) would be \(0,p\). The smallest positive supported degree \(j\le s\) in \(S\) gives coefficient \((2S(0)+1)S_j\ne0\) in \(2Q\), impossible in that input square. Thus \(s<p<2s\).

| \(s=4\), candidate \(p\) | Consequence |
|---|---|
| \(5\), \(u=3\) | Quintic with arbitrary possible terms of degrees one and two. Top enumeration plus the separate closure at \(400\) exclude leading values \(1\)–\(400\) for this branch. |
| \(6\), \(u=2\) | The only possible extra nonconstant term is linear. If it is zero, both \(S_1,S_3\) vanish by groups one and seven. Replacing \(X^2\) by a variable gives the cubic system with unchanged word groups, seam digits and leading output coefficient. The reviewed cubic results cover \(1\)–\(600\). If the linear term is present, the construction below applies. |
| \(7\), \(u=1\) | The two positive supported exponents would be \(7,1\), violating the previously proved \(p=3u\) condition in this plateau. |
| \(8\), \(u=0\) | Excluded by the smallest-positive-exponent argument. Greater or smaller degrees outside the three interior choices violate the degree inequalities. |

The same argument gives no \(s=1\) cases, only \(p=3\) for \(s=2\), and \(p=4,5\) for \(s=3\). At \(s=3,\ p=5\), the same two-exponent argument excludes \(p=5,u=1\). The earlier quartic reconstruction treats \(s=3,p=4\). [Degree partition](../pell/output-degree-partition.md) · [Two-exponent review](polynomial-coefficient-review.md) · [Cubic](cubic-leading-review.md) · [Quartic](quartic-leading-review.md)

## Signed sextic branch

Write \(R=r_0+r_1X+r_2X^2+r_6X^6\), with \(r_0>0\) odd and \(r_1r_2r_6\ne0\). Let \(S=b_0+b_1X+b_2X^2+b_3X^3+b_4X^4\), with \(y_0=2b_0+1>0\). The nonzero first and seventh signed words force \(b_1>0,\ b_3b_4>0\). The missing fifth coefficient gives \(b_1b_4=-b_2b_3\), so \(b_2<0\). The nonnegative \(B_3/5=y_0b_3+2b_1b_2\) now gives \(b_3>0,\ b_4>0\). These equations exclude zero interiors in this branch.

From \(E_1=-r_0r_1/4,\ E_6=-r_0r_6/4\) follows \(4\mid r_1,r_6\); from \(E_2=-(r_1^2+2r_0r_2)/8\) follows \(4\mid r_2\). Inverting the high word \(B_8=5b_4^2\) therefore permits the same leading table as in the cubic construction. For each signed \(E_8\), \(r_2r_6=-4E_8\) and \(|r_2|\ge4\) bound \(|r_6|\le|E_8|\). Both signs of the allowed leading magnitudes are enumerated.

Set \(c=-b_2>0\). At each of the ten possible bottom digits of group four, inversion of the *known signed value* \(E_4=-r_2^2/8\) yields one unsigned word and its upper digit. Set \(W=B_4/5\) if integral. The fifth group imposes \(b_1=cb_3/b_4\) and repeats its input digit. Since \(W=y_0b_4+2b_1b_3+c^2\),

\[
 1\le c\le\lfloor\sqrt W\rfloor,\quad
 \frac{b_4}{\gcd(b_4,c)}\mid b_3,\quad
 b_3^2\le\left\lfloor\frac{b_4(W-c^2-b_4)}{2c}\right\rfloor.
\]

The enumeration uses these inclusive integer bounds. Each pair fixes \(b_1,y_0\), hence \(b_0\) if \(y_0\) is a positive odd integer. The other nontrivial unsigned signs are checked explicitly at two, three and six. Inverting seven between its known high endpoint and all possible low endpoints gives \(r_1=-4E_7/r_6\). Six then gives \(r_0=-4E_6/r_6\) while matching the remaining two seam digits. The bitset reachability test for six retains exactly the digits accessible by a sequence of \(\pm\) steps of the prescribed size. Finally the ten possible units digits cover the terminal equation and the checks of one, two, three and the designated start of four. There is no separate input bound on \(b_0,c,b_3,r_0,r_1\), or on the high decimal shift. This proves finite coverage for each fixed \(b_4\).

## Executions and receipt boundary

My local replay through \(b_4=12\) exited zero and matched the stored JSON. It contained 430 nonnegative coefficient cases, five positive odd terminal-root occurrences, largest candidate \(b_0=786\), and no completed identity. At \(b_4=40\), an independent invocation of the same routine reproduced 484 cases, largest candidate \(b_0=14{,}602\), and zero terminal-root occurrences or hits.

I inspected the later disjoint baseline batch runner and the four additional receipts covering \(13\)–\(39,\ 41\)–\(60,\ 61\)–\(80,\ 81\)–\(100\). The runner calls the same signed sextic routine once for each integer in its inclusive interval. Each stored row names the expected leading value in order and has an empty hit list. Combining the six receipts covers every integer \(1\)–\(100\) once and gives 526,854 nonnegative cases, 15,603 positive odd terminal-root occurrences, and maximum candidate \(b_0=816{,}506\). I did not rerun those four additional intervals. None of these baseline results relies on the newer optimized program. The larger signed sextic sweeps and the partial degree-five \(s_3\) enumeration have separate receipts and no bearing on the reported \(1\)–\(100\) intersection.

| Reviewed item | SHA-256 |
|---|---|
| [Degree partition](../pell/output-degree-partition.md) | 9b4aa970566f12da40b1590c1525650b6f2196b0838893671a81f00d44f0f09c |
| [Signed sextic construction](../pell/sextic-signed-construction.md) | 7803adcdca34c605c630413adc2d32e7aa9f6bdca6d44bb83b61207803c74ad1 |
| [Signed sextic program](../pell/sextic_signed.py) | a69e32f0dde280834ef4590239aa1972b15ccd405f6506d05aa64b75c47f6155 |
| [Initial receipt](../pell/sextic-signed.json) | 0e8911f894f6fa85dc9a04271436a95b3c745780ccf5eec01199a8f5bfe0d94a |
| [Leading value 40](../pell/sextic-signed-leading40.json) | b438cf8bbee8823a3eed9aa89eb9574d846f38235d812a0fd53cc3f549f35666 |
| [Coverage through 100](../pell/sextic-through-100.md) | a5956ca0eaf92c4326d56f527c58145a282702bf723984e6da4aa513e7e4a1c6 |
| [Baseline batch runner](../pell/sextic_batch.py) | adf6995148c3272edde46a6e24c711ce324c90dc8ac9c4fbed1fbaf79011ba74 |
| [13–39](../pell/sextic-signed-13-39.json) | cf162d9d05f26239ebe80289a7f49256e891a96f8a857b4d3b9807615a8514ce |
| [41–60](../pell/sextic-signed-41-60.json) | 705a5d9ac792f2e59773595071f35e80f42b9a661cf2fdb64ecf85ed7813d512 |
| [61–80](../pell/sextic-signed-61-80.json) | b8f43ef5bea695faf6c86083f4c8d4a619cde4c6afd34d7094c8c43acefc3f0f |
| [81–100](../pell/sextic-signed-81-100.json) | 5eb078c34ba88f29ebefde250d10aed990d80e0e72e6367b6d1bdd315d93d0ad |
