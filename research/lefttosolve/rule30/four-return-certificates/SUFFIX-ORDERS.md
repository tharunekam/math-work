# The order of a periodically driven suffix

Let a western two-track boundary repeat after P ticks. Its first and second bits may both vary. A complete western period acts as a permutation M on the following L sites. Write r for the exponent of 2 in P. Then
\[
M^{2^{L+1}}=1\qquad(1\le L<2^r+2^{r+2^r}).
\]
In particular the three-site suffix maps for the actual western cycles of period \(2^{27}\) used in the rank-seven proof have order dividing 16. Sixteen lifts per starting suffix suffice there. The bound controls the number of possible lifts. Determining which lifts produce white observations still requires the actual prefix and suffix maps.

There is an explicit bound for every width. Set \(q_0=r\), \(q_{i+1}=q_i+2^{q_i}\), and \(C_r(e)=\#\{i:q_i<e\}\). Let \(e\ge r\) be the least exponent such that \(2+2(e-r)-C_r(e)>2L+1\). Then the order of M divides \(2^{e-r}\).

## Degrees on blocks of physical time

Put \(h=P/2^r\). On each phase modulo h, use the block index n as the time variable. A bit of period \(2^r\) in n is a binary linear combination of \(B_k(n)=\binom nk\bmod2\) for \(k<2^r\). These functions are periodic modulo \(2^r\) and the matrix of their first \(2^r\) values is triangular with diagonal ones. Binary digits give \(B_i B_j=B_{i\mathbin{\rm OR}j}\). Pascal's identity gives \(\Delta B_{k+1}=B_k\), and a unit shift of n preserves the degree bound.

If a physical bit has an XOR increment of degree at most d on every phase, its cumulative block increment also has degree at most d. Summation in n gives degree at most d+1 at the first phase, and adding the previous physical increments inside the block recovers each other phase with the same bound. At the last phase a next-time value uses n+1 in the following phase; the shift property applies.

Start with both western degrees bounded by \(D_0=D_1=2^r-1\). Order the subsequent physical bits by site, with the first track before the second. The two Rule 30 updates give the majorant
\[
D_{j+2}=1+\max_{0\le a\le D_{j+1},\,0\le b\le D_j}(a\mathbin{\rm OR} b).
\]
The earlier fixed-boundary W383 degree envelope uses the same recurrence. Working separately on every phase of the chosen physical block supplies the uniform periodic-boundary conclusion.

The envelope first reaches \(H=2^r\) at index 2, after \(H-1\). If it reaches a power H immediately after H−d, its next term is \(2H-d+1\): the maximum OR is obtained with H and H−d. For d=1 this gives the next power immediately and the new deficit is H. For d>1 the next term is below 2H. H and H−1 are available at the following step to produce 2H, with new deficit d−1. The one-position gaps between powers thus occur precisely at the exponents \(q_i\), and all remaining gaps are two positions long. Degree \(2^e\) is first reached at index \(2+2(e-r)-C_r(e)\). On an L-site suffix the last relevant degree is \(D_{2L+1}\); a degree below \(2^e\) gives a period dividing \(2^e\) blocks. This yields the claimed one-period order. Under the displayed width condition at most two exceptional exponents are below \(r+L+1\), making that exponent sufficient.

## Exact finite group exponents

For binary control the western first bit is fixed at zero. An odd-length control word acts on its first site as \((a,b)\mapsto(a\oplus g,b\oplus ca\oplus k)\). Here g is the parity of black western bits and c is the parity of white western bits. They differ, so the square of the first-site transformation is the identity. On each phase of this word both first-site tracks have degree at most one in the complete-word counter. Apply the preceding degree calculation with initial degrees 1,1 and \(L-1\) remaining pairs.

For an even-length binary word, use blocks of half its length. Each western phase again has degree at most one, since it repeats every two blocks. Let \(e_1(L)\) be the excluded exponent in the general formula with r=1. The odd- and even-length bounds are respectively \(2^{e_1(L-1)}\) and \(2^{e_1(L)-1}\). The former divides the latter because successive powers of two in the degree envelope are at most two bit positions apart. This gives an upper bound on the order of every binary-control group element; inverse generators are positive powers on a finite strip.

Direct physical witnesses attain the binary-control bound for every width from 1 through 15. Its exact group exponent is \(2^{L+1}\) for \(1\le L\le9\) and \(2^{L+2}\) for \(10\le L\le15\). At width ten the 22-tick word 1011101000110111001110 gives order 4096 from the two initial tracks 415 and 334. For arbitrary pairs of western bits, group a whole control word into a single block and use the r=0 calculation. The supplied witnesses attain its bound at every width from 1 through 26. This proves exact group exponents on those widths with the larger western input alphabet.

Run `node verify-suffix-orders.js` for every witness, both physical update encodings, the half-return mismatch and the full return. The receipt gives the input word, both initial tracks, period and halfway state for each case. The actual singleton center-frequency claim stays open.
