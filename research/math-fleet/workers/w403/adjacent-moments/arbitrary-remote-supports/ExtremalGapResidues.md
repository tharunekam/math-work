# Two dyadic gap residues at the maximal leading order

Let \(K=2^A\) and \(Q=K+g\) be the smaller and larger moving terminal orders of a positive affine collision in the registered adjacent-support problem. Fix its orientation, according as the smaller terminal is ordinary or exceptional. For each \(h\ge1\) there is **one residue \(r_h\bmod 2^h\)** in that orientation such that
\[
 \limsup_{\substack{A\to\infty\\g\not\equiv r_h\ (2^h)}}\frac{gA}{K}
 \ \le\ 1-2^{-h-9}.
\]
The assertion bounds every sequence of eligible families subject to the subscript. It allows all stationary exponents, all positive speeds, and arbitrary moving counts. The compatible residues are the reductions of two dyadic integers. In the smaller-ordinary and smaller-exceptional orientations, respectively, they are \(46,54\bmod256\). Both equal \(6\bmod8\). Thus outside \(g\equiv6\bmod8\), the leading constant is at most \(4095/4096\) in either orientation.

The [stationary-mass theorem](StationaryMassAndGap.md) already gives the universal denominator \(A+\log_2 A-O(1)\). Our conclusion improves its leading constant on specified progressions. The inputs for the argument are its product inequality and the two minimum-velocity endpoint identities of [LinearCardinalityStrip.md](LinearCardinalityStrip.md). The result constrains unbounded affine families under @kamijyojapan's registered H1. It leaves both general residuals, including isolated numerical collisions, open. The moment and cardinality precedents are due to @RoaringRagnar, @YizhiJiao and @jknollm.

## A real restriction on both ends of the minimum-speed group

Write \(k,j\) for the counts of moving ordinary and exceptional marks, and \(C,B\) for their respective stationary supports. The two terminals are \(k+1,j+3\); the surviving case has both terminals even. Let \(D,E\) be the stationary supports at the smaller and larger terminals, \(t=|D|,\ v=|E|\). Put \((a,b)=(0,2)\) for \(D=C\) and \((2,0)\) for \(D=B\). We use \(t\le2v+5\), \(g=O(K/A)\) and the exact factorial comparison
\[
 {1\over8}<2^H K
 \prod_{i=1}^q{t+a+i\over v+b+i}\Big/
 \prod_{i=q+1}^{q+g+a-b}(v+b+i),
 \quad q=K-1-a,\quad H=\nu_2((g-1)!)+a-1.
\]
See [StationaryCountGrowth.md](StationaryCountGrowth.md) and [FixedGapOrderSpacing.md](FixedGapOrderSpacing.md) for the orientation and normalization. Here \(H=O(g)\) uniformly. Each remaining denominator is at least \(K-2\). As \(A\to\infty\), this gives
\[
          gA/K\ \le\ K^{-1}\sum_{i=1}^q
             \log_2((t+a+i)/(v+b+i))+o(1).
\]

Fix \(C_0=2^{h+4}\), \(\epsilon=1/(32C_0)\). Suppose along a sequence \(gA/K\ge1-\epsilon\). On a subsequence with \(v\le C_0 K\), for \(i\ge q/2\) the ratio in the sum is at most \(2-1/(4C_0)\) for all sufficiently large \(K\): its deficit from 2 is at least \((i-7)/(v+b+i)\). All earlier ratios are at most \(2+7/(v+b+i)\); their total excess in logarithms is \(O(\log K)\). Hence
\[
  \limsup gA/K\le1+\tfrac12\log_2(1-1/(8C_0))
                  \le1-1/(16C_0),
\]
which contradicts the sequence assumption. Thus \(v>C_0K\) eventually. Because \(t>v\) for these large gaps, each matched ratio is also at most \(t/v+O(1/v)\). It follows that \(\liminf t/v\ge2^{1-\epsilon}>2-1/(16C_0)\).

Let \(L_S,L_T\) be the sums of the weights \(2^e\) of the minimum positive speed on the two sides, and \(P_S,P_T\) the sums of the reciprocals of those same weights. For \(W_d(U)=\sum_{I\subseteq U}(d)_{|I|}\prod_{e\in I}2^e\), put \(G_U(d)=dW_{d+1}(U)/W_d(U)=d+|U|-\delta_U(d)\), \(0\le\delta_U(d)<1/d\). The [endpoint identities](LinearCardinalityStrip.md) are
\[
 W_1(C)=W_3(B),\qquad L_S/L_T=G_B(3)/G_C(1),\qquad P_S/P_T=G_C(k)/G_B(j+2).
\]
The offset minima agree on both sides, as do the maxima, because \(k,j\) are odd. The larger of each sum pair divided by its smaller is eventually \(>2-3/C_0\). For the direct comparison this follows from the limit lower bound on \(t/v\). For the reciprocal comparison the large-population side has at least \(t-O(1)\) in its numerator and the other at most \(v+K+g+O(1)\), giving a limiting lower bound of \(2^{1-\epsilon}/(1+1/C_0)>2-3/C_0\). The orientations of these two near-doublings are opposite.

Normalize each real sum by its largest summand, which is common in each comparison. Both resulting numbers are in \([1,2)\) and the larger exceeds \(2-3/C_0\). The smaller is less than \(2/(2-3/C_0)<1+2^{-h-1}\). The larger must contain every binary place \(2^{-i}\), \(0\le i\le h+1\), since \(3/C_0<2^{-h-1}\). The smaller contains only the initial 1 in that range. Applied to the reciprocal pair this determines the bottom \(h+2\) bits of the direct sums after dividing out their common least power. Applied to the direct pair it determines the bottom \(h+2\) bits of the reciprocal sums after multiplying by the common greatest weight. The integer sums on each side are odd. Consequently both rational quotients \(L_S/L_T\) and \(P_S/P_T\), as dyadic units, are \(-1\bmod2^{h+2}\).

## Unique stationary masks and gap lift

There are unique infinite binary masks \(C_*,B_*\) on the positive exponents satisfying in \(\mathbb Z_2\)
\[
 W_1(C_*)=W_3(B_*),\qquad W_2(C_*)+3W_4(B_*)=0 .
\]
The moments converge modulo every power of 2; a newly inserted exponent \(e\) changes \(W_d(U)\) by \(d\,2^eW_{d+1}(U)\), whose last factor is odd. At stage \(e\ge1\), the second equation modulo \(2^{e+2}\) uniquely fixes the ordinary bit, and the first modulo \(2^{e+1}\) uniquely fixes the exceptional bit. The initial congruences for the empty prefix are \(0\bmod4\) and \(0\bmod2\), respectively. Bits above the current one preserve these congruences.

For the near-doubling families the direct coefficient equation \(W_2(C)L_S=3W_4(B)L_T\) gives the second mask congruence modulo \(2^{h+2}\). The exact stationary constant equality gives the first. Thus both actual prefixes through exponent \(h\) equal the unique ones above. All their integer-order moments may be replaced modulo \(2^h\) by the universal masks.

In the reciprocal endpoint equation insert \(K=0\bmod 2^h\) and \(Q=g\bmod2^h\). Since each rising factorial is an integer polynomial in its starting order, this substitution is valid also at order \(-1\). Cross multiply the equation \(P_S/P_T=-1\bmod2^h\), using that \(W_0=1\). In either orientation it gives
\[
 R(g):=W_{g-1}(E_*)-(g-1)W_{-1}(D_*)W_g(E_*)=0\bmod2^h ,
\]
where \((D_*,E_*)=(C_*,B_*)\) for smaller ordinary and the reversal for smaller exceptional. A change \(d\mapsto d+2^n\) changes \(W_d(U)\) by a multiple of \(2^{n+1}\): all nonconstant subset terms carry an even dyadic product. Consequently
\(R(g+2^n)-R(g)=2^n\bmod2^{n+1}\) for either orientation, because the visible linear factor multiplies two odd moments. Modulo 2 the unique root is even. Each root has exactly one lift, proving the claimed residue theorem. In particular every sequence with \(gA/K\to1\) in a fixed orientation converges to its prescribed gap in the dyadic topology.

The [JavaScript verifier](verify-extremal-gap.cjs) uses ordinary moment insertion. An [independent Python verifier](verify_extremal_gap.py) builds the elementary-symmetric polynomials and exhausts all four bit choices at each stage. They agree on both full masks and both gap roots through 128 bits. Python also checks every residue modulo 4096 separately. [Exact results](extremal-gap-check.json)
