# Balanced fixed masks through half the terminal bit length

Let \(Q\) be the larger terminal order of a positive affine family for @kamijyojapan's adjacent-support problem. Its orientation, smaller power \(K=2^A\) with \(A\ge4\), terminal gap and moving speeds are unrestricted. Fix \(\epsilon>0\) and put \(H=\lfloor(\log_2 Q)/2\rfloor\). Except on a set of \(Q\) of natural density zero, **each fixed mask contains between \((1/2-\epsilon)(H-1)\) and \((1/2+\epsilon)(H-1)\) of the exponents \(1,\ldots,H-1\)**. In particular, for any \(\delta>0\), both sides of every such family require at least \((1/4-\delta)\log_2 Q\) fixed marks for density-one \(Q\).

At the endpoint \(H\) above the same exclusion holds for any word family of at most \(2^{(1-\eta)H}\) binary words for fixed \(\eta>0\). At \(H=\lfloor\gamma\log_2 Q\rfloor\) for any \(0<\gamma<1/2\), it suffices to have \(o(2^H/H)\) words. In particular, each fixed binary word of length \(t\) occurs in each mask with frequency within any prescribed error of \(2^{-t}\), apart from a density-zero set of orders. Thus each fixed exceptional mask typically contains about \((H-1)/4\) overlapping adjacent pairs of ones. Consequently a fixed bound on the number of marks or the number of runs on either fixed side gives density zero among all positive larger terminal orders, odd and even. The bounds are necessary conditions for affine families. Both signed residuals of the registered problem also allow isolated finite configurations.

## One residue per prescribed mask

As before write \(F(n)=\operatorname{oddpart}(n!)\). Use \(C,B\) for the ordinary and exceptional fixed masks, and \(D,E\) for the smaller- and larger-terminal fixed masks. Fix a prefix of either mask below \(H\). In the constant equation \(W_1(C)=W_3(B)\), inserting a new weight \(2^e\) changes \(W_d(U)\) by \(d\,2^eW_{d+1}(U)\). For \(d=1,3\) the coefficient of \(2^e\) is odd. Matching consecutive bits therefore fixes the other entire prefix below \(H\), uniquely.

Write \(s=\nu_2(Q)\), allowing \(s=0\), and \(b=H+\min(A,s)\). Adding marks at or above \(H\) does not change \(W_K(D)\) or \(W_Q(E)\) modulo \(2^b\), by the same insertion identity. The top equation now prescribes just one unit
\[
 F(Q-1)\equiv F(K-1)\,W_K(D)/W_Q(E)\pmod{2^b}.
\]
After fixing \(Q\bmod 2^{H+s}\), its right side depends only on the two fixed prefixes, the orientation and \(A\). Every \(A\ge H+s\) gives the same choice of residue and modulus: \(W_K(D)\equiv1\), the smaller factorial unit has stabilized by the complete odd-product recurrence, and \(b=H+s\). Thus there are \(O(H+s)\) choices of order regime and orientation even when the smaller terminal is entirely unrestricted. Requiring a named prefix on either side introduces at most a factor two.

When \(A\ne s\), these residues for the \(2^{H-1}\) free prefix words are distinct. If one chosen mask first differs at exponent \(e\), the constant equation makes the other first differ at exactly \(e\) too. The two terminal moments then first differ at \(A+e\) and \(s+e\), since the new least weight has odd remaining multiplier after division by its order. In the quotient the lower of these unequal valuations survives. All prescribed residues already agree modulo \(2^{1+\min(A,s)}\); counting shows they exhaust precisely that congruence class at modulus \(2^b\). Hence, for a fixed order regime and orientation with unequal valuations, the formal candidate fixed prefix is exactly uniform among its binary words, conditional on passing the initial factorial-unit test. This is a statement about finite necessary congruences and their probabilities as \(Q\) ranges through the progression.

## Exact cancellations for the odd factorial unit

Use the [odd-window factorization](EvenTerminalOrders.md). For every primitive character \(\chi\) modulo \(2^a\), \(a\ge3\), write \(d=a-1\). The character of \(F(n)\) is a product of factors on consecutive windows of \(a\) bits. Select two bits at distance \(d\). Exactly one window contains both. In that window put \(x\) for its value when both bits vanish, so \(x\) is even and the upper bit is zero. The multiplicative cross ratio between the four substitutions is
\[
 \frac{J(x+2^d+1)J(x)}{J(x+2^d)J(x+1)}
 =\frac{x+2^d+1}{x+1}\equiv1+2^d\pmod{2^a}.
\]
The character takes this element to \(-1\) because it is nontrivial on the order-two kernel of reduction to \(2^{a-1}\). All other windows contribute cross ratio one. At conductor four the explicit sign formula in the earlier paper has its quadratic term \((-1)^{\sum b_i b_{i+1}}\), giving this same cross phase \(-1\) for adjacent bits. There is no nontrivial character of conductor two.

Divide consecutive bits into low-to-high blocks of \(d\) bits. Every window touches at most two neighboring blocks. The products of all terms crossing an interface form a square matrix \(U\) of order \(M=2^d\) indexed by a left word and a right word, with entries of absolute value one. For any two distinct left rows choose the highest differing position \(i\). Toggling position \(i\) in the right word changes the ratio of those rows by \(-1\). Indeed its distance from the paired differing left bit is exactly \(d\), and all other differing left bits lie farther away. The cross ratio is independent of every intervening bit. The inner product of the distinct rows thus cancels in pairs, so \(UU^*=MI\). Neighboring interface matrices and any unary factors, absorbed as diagonal unitary matrices, give an exact norm computation.

Suppose a low word \(y\) of \(d\) bits is free immediately before \(L\) more free high bits. Fix all exterior digits, including any known high prefix. Let \(b_y(\chi)\) be the conditional average of \(\chi(F(n))\) over these \(L\) bits. Then
\[
             \mathbb E_y |b_y(\chi)|^2=2^{-L}.
\]
To see this, for \(L=\ell d\) propagate a vector of unit-modulus endpoint factors with squared norm \(M\) through \(\ell\) interface matrices. Each multiplies the squared norm by \(M\). Divide by \(M^{2\ell}\) for the high-bit average and by \(M\) for the \(y\)-average. If \(L=\ell d+t,\ 0<t<d\), use one more interface with an endpoint vector supported on \(2^t\) columns and of squared norm \(2^t\). All omitted high positions in that column are fixed. The same normalization gives \(1/(M^\ell 2^t)\). Low exterior factors have absolute value one and do not affect the result. Any character on the larger unit group is treated at its own conductor.

More generally fix a longer low part, leaving the preceding high \(L\) bits free. Suppose as this low part varies its top \(a-1\) digits are uniform, independently of its remaining lower digits, for every possible nontrivial conductor \(2^a\) of the unit group \(G\). Let \(T_y\subset G\) be an arbitrary set depending on the whole low part, with at most \(M_0\) elements. Fourier inversion, Cauchy–Schwarz in the low part and the characters, and Parseval give
\[
 \left|\Pr(F(n)\in T_y)-\mathbb E(|T_y|/|G|)\right|
 \le \sqrt{M_0\,2^{-L}}.
\]
Indeed the sum of expected squared conditional biases over nontrivial characters is \((|G|-1)2^{-L}\); the sum of squared Fourier transforms of the target indicators is \(|G|\mathbb E|T_y|\). This permits arbitrary dependence of the target on the low bits.

## Applying the bound at half of the full bit length

In a dyadic shell \(2^N\le Q<2^{N+1}\), the floor \(H=\lfloor(\log_2 Q)/2\rfloor\) is exactly \(\lfloor N/2\rfloor\). For a general fixed \(0<\gamma<1/2\) at most two adjacent choices of \(H=\lfloor\gamma\log_2 Q\rfloor\) occur; test both on the whole shell. Shifting from \(Q\) to \(n=Q-1\) changes the aligned shell in two endpoints. Discard \(s=\nu_2(Q)>\sqrt H\), which has relative frequency \(O(2^{-\lfloor\sqrt H\rfloor})\). At a remaining fixed \(s\), reserve \(P=H+2s+1\) low bits and leave \(L=N-P\) free bits above them, below the prescribed leading one. The number \(s\) fixes only the bottom \(s+1\) bits of \(n\). The top \(a-1\) digits of the \(P\)-bit low word therefore remain free for every \(a\le H+\min(A,s)\).

On each order regime and orientation, for every low word the possible target units from a family \(\mathcal A_H\) of specified fixed prefixes form a set of size at most \(|\mathcal A_H|\). The target is already determined by these low bits. The preceding bound and the unit-group size give the shell probability at most
\[
 O(H+s)\bigl(|\mathcal A_H|/2^{H-1}+
                   \sqrt{|\mathcal A_H|\,2^{-(N-H-2s-1)}}\bigr).
\]
This is uniform in \(s\le\sqrt H\), so the estimates may be averaged over valuations. At \(H=\lfloor N/2\rfloor\), every family of at most \(2^{(1-\eta)H}\) words has vanishing contribution. For \(H=(\gamma+o(1))N,\ \gamma<1/2\), the second summand is exponentially small even with \(|\mathcal A_H|=2^H\), so \(o(2^H/H)\) suffices. The elementary binomial tail bounds words with a deviation of \(\epsilon(H-1)\) from half by \(2^H\exp(-c_\epsilon H)\). For a prescribed length-\(t\) binary pattern, divide its starting positions modulo \(t\). In each of the \(t\) classes the tested blocks are disjoint independent words under uniform sampling. A deviation in their combined count implies a proportional deviation in at least one class, so the same exponential bound applies for every fixed pattern. A fixed bound \(r\) on runs gives \(O_r(H^{2r})\) words, and a bound on cardinality gives \(O_r(H^r)\). Summing across smaller shells and bounding the last partial shell by its full excluded count proves natural density zero.

The [integer Hadamard verifier](verify-factorial-hadamard.cjs) explicitly constructs 10,795 row pairs and checks all 593,725 required sign reversals, without floating-point characters. Independent digit-frequency recurrences verify 210 conditional energy inequalities and 140 exact averaged energy identities across 3,472 boundary histograms. [The saved receipt](factorial-hadamard-check.json) records those counts. The exact averaged identity tested is \(\sum_y |G|\sum_z N_{y,z}^2=2^{a-1}(2^{2L}+(|G|-1)2^L)\) over all boundary words at the largest actual conductor, where \(N_{y,z}\) counts high words in residue \(z\).

The same entropy estimate controls the weighted sum of the occupied low exponents. For fair independent bits its mean is \(H(H-1)/4\); the squared ranges sum to \(O(H^3)\), so a deviation by \(\epsilon H^2\) has probability at most \(2e^{-c_\epsilon H}\) by the weighted bounded-sum inequality. A missing final block of \(\epsilon H\) low bits is exponentially unlikely as well. Therefore, for every \(\delta>0\) and apart from a density-zero set of orders, each fixed support has an exponent at least \((1/2-\delta)\log_2 Q\), and its exponent sum is at least \((1/16-\delta)(\log_2 Q)^2\). In particular the exact fixed moment common to both sides is at least \(2^{(1/16-\delta)(\log_2 Q)^2}\), by its full-support term.

## Additional cancellation when the terminal valuations tie

If \(s=A\), let \(\rho=Q/K\), an odd integer. The constant equation gives \(M_C\equiv3M_B\bmod8\) for the sums of fixed dyadic weights: every fixed pair has distinct positive exponents, so its product is a multiple of eight. The same property gives \((W_d(U)-1)/d\equiv M_U\bmod8\) for every positive \(d\). Consequently \(W_K(D)/W_Q(E)\equiv1\bmod 2^{A+2}\) in both orientations. If \(\rho\equiv3\bmod4\), then \(M_C-\rho M_B\) and \(M_B-\rho M_C\) are both zero modulo eight, so the ratio is one modulo \(2^{A+3}\). These are stronger necessary tests than the general factorial-unit bound on this tied stratum.

Combining these two tests with the earlier tests on the other valuations gives, for fixed \(A\), an explicit filter passing exactly \(1/3+4^{-A}/24\) of the even larger orders. Indeed the old tied contribution to the even-order density was \(4^{-A}\). Conditional on the odd multiplier modulo four, the stronger tied congruences retain respectively one half and one quarter of that old contribution. The equidistribution on each prescribed low progression justifies this replacement.

The [prefix checker](verify-terminal-mask-density.cjs) exhausts its named masks, checks that arbitrary chosen high extensions leave both terminal residues unchanged at the required modulus, and separately verifies the extra tied cancellations. Its [receipt](terminal-mask-density-check.json) covers 14,880 mask pairs and 29,760 high extensions. The asymptotic result follows from the proof above.

## The lower-cardinality exact base when adjacency is present

In a family whose full supports have the registered odd cardinalities, remove its \(k,j>0\) moving marks. The remaining nonempty fixed supports satisfy the exact integer equation \(W_1(C)=W_3(B)\). Whenever the original order is outside the exceptional set for the two-bit word \(11\), sufficiently large orders have an adjacent pair already in \(B\). At least one of \(|C|,|B|\) is even, because the moving count on the smaller-terminal side is \(2^A-1\) or \(2^A-3\), both odd. More precisely, if \(Q\) is odd the two fixed supports have opposite parities; if \(Q\) is even they are both even. This gives a smaller nonempty fixed pair with the stated adjacency and parities. No unrestricted exclusion of these parity classes is assumed here.
