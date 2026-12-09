# Independent review of the prime-order selector

**Verdict.** The pointwise cell count asserted at lines 18–22 is valid for each admissible shape. Equation (A) at lines 77–79 follows under the previously stated full-period coset bound at lines 71–73. The derivation below checks its application to the selected physical cells. No correction is required in the statement or proof of these two results.

**Frozen source.** Repository `tharunekam/math-work`, commit `6743609f7d92c12e1f76bb9f6263502bed4ddcc3`, path `research/lefttosolve/OeisA308734.conjecture/analytic/prime-order-selector.md`. The commit tree lists Git blob `cd9313f43e0c20da8114de89867d3af33fa08b90`. The commit-addressed file and the blob-addressed file returned identical text. Its 11,586 UTF-8 bytes reproduce that Git object ID and have SHA-256 `20b2293d17660148c3f1293e2a98acb6e480cebcbf1d30021b76957eb70a9245`. Line numbers refer to these bytes. [Frozen proof](https://github.com/tharunekam/math-work/blob/6743609f7d92c12e1f76bb9f6263502bed4ddcc3/research/lefttosolve/OeisA308734.conjecture/analytic/prime-order-selector.md)

### 1. Valuation at 3 and physical dimensions (lines 7, 32–36, 44)

For \(b\ge2\), \(27\mid u9^b\). All possible \(v\) and \(25^d\) are \(1\bmod3\). Therefore \(n\not\equiv1\bmod3\) gives a unit residual for every \(d\). When \(n\equiv1\bmod3\), \((n-9)v^{-1}\bmod27\) belongs to the nine-element subgroup \(1\bmod3\). The element \(25=-2\bmod27\) has cube \(19\bmod27\) and ninth power \(1\bmod27\), so it generates that subgroup. One class \(d\bmod9\) thus gives residual \(9\bmod27\), which has valuation exactly 2. In either branch the retained \(d\) form one progression of length \(D'\ge\lfloor D/9\rfloor\ge D/18\) for \(D\ge18\). Congruence modulo \(27\) also shows these cells have nonzero residual for every representative of the input class.

The rectangle assumption permits restriction to \(2\le b\le B\) across every retained row. With \(T=(\log\log X)/12\), the period \(L=\prod_{3\le q\le T,\ q\ {\rm prime}}q\) satisfies \(L\le e^{3T}=(\log X)^{1/4}\). The \(B'=L\lfloor(B-1)/L\rfloor\) consecutive integers starting at 2 comprise full periods and end at most at \(B\). Since \(B\asymp\log X\), \(B'\ge(B-1)/2\) eventually. All retained cells are thus inside the original physical rectangle, including rows whose chosen residue is \(0\bmod9\). The shape and rectangle definitions are given in [bilinear-pointwise.md, lines 7–13](https://github.com/tharunekam/math-work/blob/6743609f7d92c12e1f76bb9f6263502bed4ddcc3/research/lefttosolve/OeisA308734.conjecture/analytic/bilinear-pointwise.md#L7-L13).

### 2. Forbidden exponent classes and their density (lines 38–50)

For an inert \(p>3\), the square \(9\bmod p\) has order dividing the odd number \((p-1)/2\). A prime order \(q\) is therefore odd, with \(p\ge2q+1\). For \(q=3\), \(9^3-1=8\cdot7\cdot13\), and exactly \(7\) is inert and has order 3. For \(q\ge5\), the product of the distinct primes of order \(q\) divides \(9^q-1\). Taking logarithms gives \(a_q\log(2q+1)<q\log9\), so \(a_q<q\). For fixed \(d\), \(b\bmod q\mapsto u9^b\bmod p\) is injective. Each prime excludes at most one residue even if several primes exclude the same residue. Thus the allowed set \(A_{q,d}\) has size at least \(q-a_q>0\).

CRT gives the exact number \(M_d=(B'/L)\prod_{q\mid L}|A_{q,d}|\) of allowed \(b\) in row \(d\). With \(\rho_q=1-a_q/q\), this gives \(M_d\ge B'\rho\), where \(\rho=\prod_{q\mid L}\rho_q\). For all sufficiently large \(q\), \(-\log\rho_q\le2\log9/\log(2q+1)\). Summing below \(\sqrt T\) costs \(O(\sqrt T)\), including the finitely many small factors. Above \(\sqrt T\) the cost is \(O(\pi(T)/\log T)=O(T/(\log T)^2)\). Consequently the count over all retained rows is at least \(cBD\exp[-CT/(\log T)^2]\). These constants are independent of \(n\), of each row's forbidden residues, and of the conductor precisions.

### 3. Conditional distribution and the shared part of the periods (lines 54–69)

Under uniform selection of a retained \(d\), then uniform selection among its \(M_d\) allowed \(b\), the mass of an individual cell is \(1/(D'M_d)\le1/(D'B'\rho)\). Row sizes may vary.

Fix the whole integer \(d\) and prescribe \(b_0\bmod h\). Put \(g=(L,h)\). Since \(L\) is squarefree, the congruence prescribes exactly one component for every \(q\mid g\), including when \(q^2\mid h\). If all those components are allowed, the number of compatible residues modulo \(L\) is \(\prod_{q\mid L,\ q\nmid g}|A_{q,d}|\), otherwise it is zero. Each compatible residue lifts with \(b_0\) to one class modulo \(Lh/g\), with at most \(B'g/(Lh)+1\) integers in the physical block. Dividing by the exact \(M_d\) bounds the conditional mass by

\[
\left(\frac1h+\frac{L}{gB'}\right)
\prod_{q\mid g}\frac{q}{|A_{q,d}|}.
\]

For \(h\le y=(\log\log X)^\gamma\), \(hL/B'\ll y/(\log X)^{3/4}\to0\). Hence this is at most \(2F(h)/h\), where \(F(h)=\prod_{q\mid g}\rho_q^{-1}\). Given \(\epsilon>0\), each sufficiently large prime \(q\) satisfies \(-\log\rho_q\le\epsilon\log q\), uniformly once it is included in \(L\). The product of the remaining finitely many inverse densities is bounded by a constant that depends only on \(\epsilon\). Since \(\prod_{q\mid g}q\le h\), this gives \(F(h)\le C_\epsilon h^\epsilon\), including \(g=1\).

### 4. Collision estimate (lines 71–81)

The retained \(d\) run through \(D'\) consecutive steps of size 9. Modulo \(j\) each reachable residue recurs with period \(j/(9,j)\) in the step index. Its probability is at most \((9,j)/j+1/D'\le 27/j\) since \(D'\ge D/18\) and \(j\le y\le D\) eventually. In particular this remains valid when \(9\mid j\).

Let \(N\) count the pairs of residues modulo \(h,j\) that solve the collision congruence. For one such pair \((b_0,d_0)\), summing over all retained physical \(d\equiv d_0\bmod j\) gives probability at most \((2F(h)/h)(27/j)\). This uses the bound conditional on the entire \(d\), so row-specific forbidden sets cause no additional factor. The disjoint residue pairs then give \(54F(h)N/(hj)\). For \(n\equiv0\bmod p\) there is no collision, because \(-1\) is a nonsquare while both summands are nonzero squares. For \(n\not\equiv0\bmod p\), division by \(n\) sends the congruence to the two translated multiplicative cosets counted by the cited bound \(N/(hj)\le f_p=6m^{-4/3}+p^{-3/4}\), \(m=\min(h,j)\). Independently, each fixed \(d\) allows at most one colliding \(b\bmod h\). Together these give the upper bound \(54 C_\epsilon h^\epsilon\min(h^{-1},f_p)\). The coset bound used here is stated in [order-coset-conservative-baseline.md, lines 48–61](https://github.com/tharunekam/math-work/blob/6743609f7d92c12e1f76bb9f6263502bed4ddcc3/research/lefttosolve/OeisA308734.conjecture/analytic/order-coset-conservative-baseline.md#L48-L61).

For \(0<\epsilon<1\), \(\min(a,b)\le a^\epsilon b^{1-\epsilon}\) for positive \(a,b\). With \(a=h^{-1}\) the factor \(h^\epsilon\) cancels exactly. Subadditivity of the power \(1-\epsilon\) then yields (A), uniformly for every prime in its stated range. This argument also covers \(f_p\ge1\), and uses no comparability of the two orders.

The conclusions checked here concern the local cell count and the collision estimate. The progression mean and its analytic dependencies are the subject of separate review. The global pointwise support conjecture remains open in this argument.
