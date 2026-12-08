# Mixed six- and seven-slot intervals for Erickson avoidance

Write \(T(j)=j(j-1)/2\). For integers \(k\ge362\) put
\[
 d(k)=
 \begin{cases}
 \lfloor9k/16\rfloor,&362\le k<675,\\
 \lfloor14k/25\rfloor,&k\ge675.
 \end{cases}
\]
For each integer \(T(k-1)\le m<T(k)\) with \(m\le T(k+1)-2d(k)+1\), and every integer \(c>m\), there is an exact \(c\)-edge-coloring of the countably infinite complete graph in which every infinite induced clique avoids \(m\) colors. Compared with the [earlier two- and three-pair intervals](../balanced-low-targets/TRIANGULAR-INTERVALS.md), this includes 46,510 additional targets through 434,999. The comparison counts the union with the earlier full intervals at even orders and multiples of three. Other proofs can overlap these targets.

## The support parameters

The [earlier near-ratio certificate](../independent-gap-sieve-20261208/MORE.md) handles \(c\le100m\), since \(m\ge T(361)=64,980\). Known triangular offsets handle \(m\le T(k-1)+3\). Otherwise apply the [two-pair argument](../balanced-low-targets/TRIANGULAR-INTERVALS.md). Choose \(h\in\{2,3\}\) so \(m-h\) and \(T(k)\) have opposite parity. Choose the first \(n\) with \(T(n)+h\ge c\) and \(T(n)+h\equiv c\bmod 2\). Then \(q=\lfloor n/4\rfloor\) and the required number of supports \(e=(T(n)+h-c)/2\) obeys \(0\le e\le6q\).

In fact \(q\ge q_0=99k/40\). Otherwise \(n\le4q+3<99k/10+3\), whereas
\[
200[100(T(k-1)+4)-3-T(99k/10+3)]=199k^2-34950k+98800>0
\]
for \(k\ge362\). Hence \(T(n)+h<c\), a contradiction.

Put \(S=k+1\), \(r=d(k)+1\). Suppose that \(6q\) available four-role supports have no shared recolored edge and no \(S\) anchors contain \(r\) complete supports. Keep any \(e\). Identifying two pairs of opposite edges in each reduces the internal palette on \(j\) anchors to \(T(j)-2b\), where \(b\) supports are complete. With all attachment colors present, sizes through \(k-1\) are too small, size \(k\) misses by parity, and \(S\) anchors use at least \(T(k+1)-2d(k)>m-h\) internal colors. Larger sets contain such an \(S\)-subset. Missing an attachment color omits a whole role and leaves the internal edges rainbow. Every smaller possible shift lies strictly between triangular exceptions as in the cited two-pair proof.

## Conflict and occupancy estimates

Use the [mixed-slot sample](../balanced-gap-bridge-20261208/README.md). Each role has six slots on \(q-60\) labels and seven on 60 labels. Independently permute the \(M=6q+60\) slots onto the same \(M\) positions in each role. The probability of agreement in one role is \(p=(30q+720)/(M(M-1))\). A conflict has probability \((2p-p^2)^2\le4p^2\), so its expected count is at most \(2(51/10)^2 M/(M-1)<53\). Here \(30q+720\le51M/10\) since \(q\ge895\).

Let \(x=8/15\), \(y=q_0/(107q)\le1\), \(B_i=(1+x)^i-1\), and \(Z_i=1+yB_i\). For a given role the coefficient of \(X^r\) in
\[
 F(X)=[1+y((1+X)^6-1)]^{q-60}[1+y((1+X)^7-1)]^{60}
\]
counts \(r\)-slot sets with weight \(y^{\#\text{occupied labels}}\). Each role samples a uniform \(r\)-slot set independently. A dense \(r\)-tuple occupies at most \(S\) labels across the four roles, giving weight at least \(y^S\). Summing over choices of the positions bounds its expected count by \(([X^r]F)^4/[y^S\binom Mr^3]\).

To bound the coefficient, independently tilt each factor by \(x\). For a factor with \(i\) slots the resulting integer variable has probabilities \(p_0=1/Z_i,\ p_j=y\binom ijx^j/Z_i\) for \(1\le j\le i\). The probability that their sum is \(r\) equals \(x^r[X^r]F/F(x)\). Write \(V=\sum p_0p_1\). For the characteristic function of each variable,
\[
 |\phi(\theta)|^2
 =1-2\sum_{a<b}p_a p_b(1-\cos((b-a)\theta))
 \le \exp(-4p_0p_1\sin^2(\theta/2)).
\]
Fourier inversion, \(\sin(|\theta|/2)\ge |\theta|/\pi\) on \([-\pi,\pi]\), and the Gaussian integral bound the mass of any sum by \(\sqrt{\pi}/(2\sqrt{2V})\le1/\sqrt{2V}\). Since \(Z_i\le1+B_7/107\),
\[
 V\ge \frac{6x q_0}{107(1+B_7/107)^2}>\frac{k}{20}.
\]
The fourth power of this concentration bound is at most \(100/k^2\).

The resulting upper bound on the expected dense count is
\[
 E(q)=\frac{100}{k^2}\,
 \frac{Z_6^{4q}(Z_7/Z_6)^{240}}{x^{4r}y^S\binom{6q+60}{r}^3}.
\]
It decreases for real \(q\ge q_0\), using falling products for the binomial. The ratio \(Z_7/Z_6\) decreases as \(y\) decreases. With \(w=yB_6\), the log derivative of \(Z_6^{4q}\) is \(4(\log(1+w)-w/(1+w))\le2w^2\), by integration. Since \(q\ge99k/40\), the exact inequality \(2 B_6^2(99/40)/107^2<1/10\) gives \(2w^2\le k/(10q)\). The \(y^{-S}\) term contributes \(S/q\). The denominator subtracts at least \(3r/(q+10)\), larger than \((S+k/10)/q\) since \(q\ge895\) and \(3(14/25)(895/905)>363/362+1/10\).

## Integer bounds at the first admissible role size

Now set \(z_i=1+B_i/107\), \(N=297/20\) and \(\alpha=a/b\) equal to \(9/16\) or \(14/25\). Rounding the numerator exponent up and the binomial top down gives
\[
 E(q_0)\le
 \frac{100\,z_6^{\lceil99k/10\rceil}(z_7/z_6)^{240}
 107^{k+1}x^{-4r}}{k^2\binom{\lfloor Nk\rfloor+60}{r}^3}.
\]
The [integer verifier](bounds.py) checks this is below one in the two finite ranges \(362\le k<1600\) and \(675\le k<2750\), respectively. Large positive numerators use 96-bit mantissas with every truncation rounded upward. The denominators are exact integers.

For the infinite tails put \(v=\alpha/N\). The binomial distribution on \(\lfloor Nk\rfloor\) trials with probability \(v\) has mode \(\lfloor\alpha k\rfloor\), since \(v<1/b\). Its modal probability is at least \(1/(Nk+1)\). The raw binomial coefficient at \(r=\lfloor\alpha k\rfloor+1\) is at least the modal coefficient, as \(r\le\lfloor Nk\rfloor/2\). Using the lower bounds \(Nk-1\) and \(\alpha k-1\) on the floors yields \(E(q_0)\le C(Nk+1)^3R^k/k^2\), where
\[
 C=100z_6(z_7/z_6)^{240}107x^{-4}(1-v)^{-3}((1-v)/v)^3,\qquad
 R=z_6^{99/10}107x^{-4\alpha}(1-v)^{3N}(v/(1-v))^{3\alpha}.
\]
The verifier proves \(C<3\cdot10^{15}\) in both cases and \(R<77/80,\ 979/1000\), respectively. It checks each envelope at its cutoff and bounds its successive ratio by a number below one for every later order. All constants and endpoint tests use rational arithmetic.

The expected sum of conflicts and dense tuples is below 54. Some sample has at most 53 bad pairs and tuples together. Deleting a still-present position from each surviving bad configuration leaves at least \(M-53\ge6q\) positions. Deletions preserve both exclusions, completing the coloring construction. Run the verifier with Python 3 in isolated mode. [Verification source](bounds.py)
