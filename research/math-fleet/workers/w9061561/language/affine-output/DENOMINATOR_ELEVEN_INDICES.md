# Eight leading residues for polynomial output indices of denominator eleven

Let \(P\in\mathbb Z[X]\) have actual degree \(e\ge1\) and positive leading coefficient \(a\) prime to 11. Suppose that \(P(X)\equiv aX^e+b\bmod11\) coefficientwise. If
\[
                 a\equiv\pm1,\ \pm2,\ \pm3,\ \pm4\pmod{11},
\]
only finitely many triangular \(m\) have \(D(m)=T_{P(10^k)/11}\) at nonnegative integer output indices. Here \(D\) takes absolute differences of adjacent decimal digits. The middle coefficients may be arbitrary signed multiples of eleven. For \(a\equiv\pm1,\pm4\) the target eventually has no ordinary decimal preimage. For \(a\equiv\pm2,\pm3\) the proof excludes triangular preimages even when ordinary preimages exist indefinitely. The two classes \(\pm5\) have a branching inverse graph and are outside this result. [Exact four-graph certificate](denominator-121-certificate.json) · [Standalone graph and decimal replay](denominator-121-output.mjs)

## Long decimal blocks

Divide the exponent into residue classes modulo 22. If \(P(10^k)\) is not divisible by eleven on a class, it contributes no integer output indices. Otherwise fix \(0\le s<22\) in that class. Omit finitely many initial exponents and put \(k=s+22+22n\), \(X=10^{22n}\), and \(L=10^{s+22}\). Set
\[
       N(X)=P(LX)\bigl(P(LX)+11\bigr)/2=\sum_{i=0}^{2e}n_iX^i .
\]
All coefficients are integral since the nonconstant terms have an even scale and the product of the two constants is even. The output is \(N(X)/121\); \(121\mid N(1)\), since \(11\mid P(L)\). Write \(d=2e\) and \(\beta=10^{22}\equiv1\bmod121\), using \(10^2\equiv1-22\bmod121\). Starting at \(\rho_{d+1}=0\), put \(\rho_i=(n_i+\rho_{i+1})\bmod121\) in \(0,\ldots,120\), and \(v_i=(n_i+\rho_{i+1}-\rho_i)/121\). Then \(\rho_0=0\) and
\[
         N(X)/121=v_dX^d+
              \sum_{i<d}\bigl(\rho_{i+1}(X-1)/121+v_i\bigr)X^i.
\]
The high word \(v_d>0\). In the top \(e\) gaps the remainders \(\rho_{i+1}\) are congruent modulo eleven to \(\alpha=a^2/2\), since \(L^{2e}\equiv1\bmod11\). In the lower \(e\) gaps they are congruent to \(-b^2/2=-\alpha\), since \(aL^e+b\equiv0\bmod11\). Thus all remainders are in \(1,\ldots,120\) and prime to eleven. In particular a signed interior coefficient introduces no boundary carry for large \(n\).

For a remainder \(r\), let \(w_r\) be the 22-digit representation of \(r(\beta-1)/121\), retaining leading zeros. Each lower block has a fixed end and many copies of \(w_r\): choose \(l_i\ge1\) large enough that \(r(\beta^{l_i}-1)/121+v_i\in[0,\beta^{l_i})\), possible since \(0<r<121\). Its decimal block is then \(w_r^{\,n-l_i}\) followed by that fixed word of length \(22l_i\).

## Four finite inverse graphs

A directed edge \(x\to y\) for \(w_r\) is one full ordinary digit walk, beginning at \(x\), ending at \(y\), and emitting 22 input digits. At each position the new digit \(z'\) must satisfy \(|z-z'|\) equal to the given difference digit. Count multiple walks as separate edges. The following representatives suffice. In the edge column a superscript is the number of parallel edges, with omitted superscripts equal to one.

| \(r\) | \(w_r\) | All directed edges |
| --- | --- | --- |
| 1 | 0082644628099173553719 | \(0\to9,\ 1\to0,\ 8\to9,\ 9\to0\) |
| 2 | 0165289256198347107438 | \(1\to0^2,\ 1\to8,\ 3\to0^2,\ 3\to8,\ 6\to1,\ 6\to9^2,\ 8\to1,\ 8\to9^2\) |
| 3 | 0247933884297520661157 | Empty |
| 5 | 0413223140495867768595 | Empty |

Multiplication of \(r\bmod121\) by ten cyclically rotates \(w_r\). Its order is 22, since \(10\equiv-1\bmod11\) and \(10^2\equiv1-22\bmod121\). The 22 unit remainders equal to \(\pm r\bmod11\) therefore form exactly one such orbit. Rotating the periodic difference word shifts the phase of every cyclic input walk. The arithmetic certificate also checks all 88 actual rotated multigraphs directly. For the two empty representatives their entire orbits have no directed cycle. For the other two the whole recurrent part consists of one two-edge cycle with two vertices and multiplicity one on each edge.

For representatives 1 and 2, one cyclic emitted 44-digit word \(W\) respectively is
\[
\begin{gathered}
00860406800901850581099913959319909814941890,\\
12831902710914810073088716809728908518992691 .
\end{gathered}
\]
Their integer residues modulo 101 are 31 and 44. Beginning in the other recurrent vertex gives residues 70 and 57. Rotation of the 44-digit input word multiplies its residue by a power of ten modulo 101, since \(101\mid10^{44}-1\). Direct enumeration across all rotated orbits gives the eight residues \(7,31,36,44,57,65,70,94\), all nonzero. Furthermore \(\nu_{101}(10^{44}-1)=1\): in \((10^4-1)(1+10^4+\cdots+(10^4)^{10})\), the first factor contains 101 once and the second is \(11\bmod101\). It follows that every such \(\pi=W/(10^{44}-1)\) has valuation \(-1\) at 101.

The residues \(\alpha=a^2/2\) are 6, 2, 10, 8 for \(a=\pm1,\pm2,\pm3,\pm4\), respectively. At \(\alpha=6,8\) the two remainders are in the acyclic \(\pm5,\pm3\) orbits, respectively. An acyclic graph on ten digits allows fewer than ten edges on any walk. The growing gaps eventually cannot be read even with arbitrary ordinary inputs. At \(\alpha=2,10\), both remainder signs lie in one of the two cyclic orbits, to which the next argument applies.

## The obstruction at 101

A long walk in a finite directed graph whose only cyclic component is a single two-edge cycle has bounded transient parts before entering and after leaving it. No vertex outside that component can repeat. After choosing the actual transient walks, an optional extra cycle edge, and the parity of \(n\), each gap reduces to a fixed decimal prefix \(F\) of length \(p\), repetitions of a single 44-digit input word \(W\), and a fixed suffix \(G\) of length \(q\) which includes the originally prescribed fixed end. There are finitely many choices for these emitted words, their widths and boundary digits over all \(n\). Prefixes or suffixes may contain zero digits, and leading zeros count in their widths. The full input block has length \(22n\) and integer value
\[
              (F+\pi)10^{-p}X+G-\pi10^q,\qquad
              \pi=W/(10^{44}-1).
\]
Indeed the middle periodic word of length \(22n-p-q\) has value \(\pi(10^{22n-p-q}-1)\). The coefficient of \(X\) here has 101-adic valuation \(-1\), unaffected by adding the integer prefix and multiplying by a power of ten. The constant correction has denominator dividing the odd integer \(10^{44}-1\) and valuation at least \(-1\) at 101.

Now start the whole input at a nonzero digit \(c\) repeated \(h\ge1\) times before the first nonzero difference. An inverse walk through the fixed high word of width \(u\) emits an integer \(H\) of that same width. Concatenation, as in the denominator-nine case, gives
\[
             9(8m+1)= A10^hX^d+B(X),\qquad A=8c10^u>0 .
\]
Here
\[
 B(X)=9+(72H-A)X^d+
    72\sum_{i<d}\left((F_i+\pi_i)10^{-p_i}X+
                         G_i-\pi_i10^{q_i}\right)X^i .
\]
We have \(\deg B\le d\). The constant \(B(0)\equiv1\bmod8\) in \(\mathbb Z_2\) because only the odd denominator of \(\pi_0\) occurs there. At degree \(d\), the coefficient is an integer plus \(72(F_{d-1}+\pi_{d-1})10^{-p_{d-1}}\), so its valuation at 101 is exactly \(-1\). All coefficients are integral or have valuation at least \(-1\) at this prime.

Each fixed target has finitely many triangular preimages. Were infinitely many distinct triangular inputs possible, one fixed residue class, parity and path would have unbounded \(n\). The square-coset lemma, applied to the subsequence of exponents \(22n\), gives \(R\in\mathbb Q[X]\), \(d\le j\le2d\) and \(s'\in\mathbb Z\) with \(R^2=A10^{s'}X^j+B\). The added coefficient is integral at 101. The right side thus has minimum coefficient valuation \(-1\) at 101. For a polynomial square that minimum is even, by scaling and reduction in \(\mathbb F_{101}[X]\). This contradiction proves the triangular-input finiteness. [Square-coset lemma](AFFINE_OUTPUT.md#the-square-condition-along-decimal-powers) · [Related forced alternating gaps](DENOMINATOR_NINE_OUTPUT.md)

## Example with ordinary preimages at arbitrarily large exponents

Take \(P(X)=2X-2\), and \(k=22t\). Then \(n=(2\cdot10^k-2)/11\) is a nonnegative integer. Putting \(Z=10^k\), the triangular target is \(T_n=(Z-1)(2Z+9)/121\). Its decimal word is \(w_2^t w_9^t\) with the single initial zero discarded. A direct digit-walk count gives 32 ordinary inverse paths of initial run one at each of \(t=12,13,40,41\). For \(t=12,13\), both long runs contain at least ten complete periods even after discarding the leading zero of the first. Each such walk therefore reaches the unique recurrent cycle in each run. Insert two full periods there in both runs without changing any outer boundary digit; this constructs a walk at \(t+2\). The two seeds give ordinary decimal preimages for every \(t\ge12\). The proved finiteness concerns the triangular subset of those preimages. This example supplies no new member of A087597.

The executable records each edge and multiplicity, both cyclic emitted words, all rotated remainder checks and the literal example counts. W870 independently enumerated the actual emitted words on all 88 relevant blocks and verified the pole and bounded-transient argument. Root independently computed the four representative graphs by literal depth-first search and checked the classification by transition matrices on all 110 unit numerators, including the excluded branching orbit. These are ordinary mathematical and exact computational proofs. [Certificate](denominator-121-certificate.json) · [Replay](denominator-121-output.mjs)
