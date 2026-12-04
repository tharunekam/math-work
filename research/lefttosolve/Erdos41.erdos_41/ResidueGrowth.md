# A square-root obstruction for the residue support of integer B₃ sets

**Theorem.** Let \(A\subseteq\mathbb N\) have unique unordered sums of three elements, with repetitions allowed. Write \(A(N)=|A\cap[0,N]|\) and \(R(q)=|\{a\bmod q:a\in A\}|\). If \(\limsup_{N\to\infty} A(N)/N^{1/3}>0\), then
\[
  \lim_{q\to\infty}\frac{R(q)}{\sqrt q}=+\infty.
\]
The limit ranges over all positive integer moduli. In particular, if some fixed \(K\) and unbounded moduli \(q_j\) satisfy \(R(q_j)\le K\sqrt{q_j}\), then \(A(N)=o(N^{1/3})\). This proves the density conclusion in this class even with a limsup. Counting from one instead of zero changes the numerator by at most one.

### Finite collision estimate

Choose any finite \(P\subseteq A\cap[0,N]\) of size \(m>0\). Let \(p_q(r)\) be the proportion of its elements in the residue class \(r\pmod q\). For two independent uniform elements \(X,Y\in P\), let
\[
 v_q(t)=\mathbb P(X-Y=t\bmod q)=\sum_{r\bmod q}p_q(r)p_q(r-t).
\]
Then
\[
 q\sum_t v_q(t)^2 \ \le\ 6N/m^3 +2q/m^3+2q/m .
\tag{1}
\]
Indeed the sum on the left before multiplication by \(q\) is the probability for four independent uniform draws that \(a+b-c\equiv d\pmod q\). The draws with \(c=a\) or \(c=b\) have probability at most \(2/m\). For the remaining triples each integer \(a+b-c\) has at most two ordered representations. If \(a+b-c=a'+b'-c'\), equality of the three-element multisets \(\{a,b,c'\}\) and \(\{a',b',c\}\) forces \(c=c'\), since \(c\) differs from both \(a,b\). Cancellation recovers the unordered pair. For fixed \(d\), at most \(3N/q+1\) integers of \([-N,2N]\) represent its residue. Multiplying that count by two, averaging over \(d\), and dividing by \(m^3\) proves (1).

### Compatible limits and a uniform little-o estimate

Take \(N_j\to\infty\) with \(m_j=A(N_j)\ge cN_j^{1/3}\) for a fixed \(c>0\), and put \(P_j=A\cap[0,N_j]\). Along a single diagonal subsequence the empirical distributions on every finite quotient converge. Write \(p_q,v_q\) for the resulting probability vectors. Projection from modulus \(L\) to modulus \(Q\mid L\) sends each vector to its counterpart at \(Q\). The formula for \(v_q(t)\) persists by continuity of finite sums. For each fixed \(q\), the last two terms of (1) vanish in the limit. Thus
\[
 E_q:=q\sum_t v_q(t)^2\le 6/c^3 .
\]
A direct application of Cauchy–Schwarz already yields a constant times \(\sqrt q\) as a lower bound for the residue support. The compatible distributions upgrade this to a diverging multiple.

Set \(g_q(t)=qv_q(t)\), and equip \(\mathbb Z/L\mathbb Z\) with uniform probability. If \(Q\mid L\), the average of \(g_L\) within each residue class modulo \(Q\) equals \(g_Q\) on that class. Expansion of the square therefore gives
\[
 \mathbb E_{t\bmod L}\bigl|g_L(t)-g_Q(t\bmod Q)\bigr|^2=E_L-E_Q .
\tag{2}
\]
For \(\varepsilon>0\), choose a fixed \(Q\) with \(E_Q>\sup_{m\ge1} E_m-\varepsilon^2\). For any positive \(q\) put \(L=\operatorname{lcm}(Q,q)\). The multiples of \(q\) in \(\mathbb Z/L\mathbb Z\) have uniform mass \(1/q\), and the average of \(g_L\) times their indicator is \(v_q(0)\). By (2) and Cauchy–Schwarz,
\[
 \sqrt q\,v_q(0)
 \le \frac{\max_t g_Q(t)}{\sqrt q}+\sqrt{E_L-E_Q}
 \le \frac{\max_t g_Q(t)}{\sqrt q}+\varepsilon .
\]
First let \(q\) tend to infinity, then let \(\varepsilon\) tend to zero. This proves \(v_q(0)=o(q^{-1/2})\) uniformly over the sequence of all moduli.

The support of \(p_q\) lies in the residue set of \(A\). Consequently
\[
  1=\Bigl(\sum_r p_q(r)\Bigr)^2\le R(q)\sum_r p_q(r)^2=R(q)v_q(0).
\]
The asserted growth follows. This proof uses only finite-group counts, diagonal subsequence compactness, and Cauchy–Schwarz.

### Examples and scope

If all base-\(b\) digits of all elements of \(A\) are drawn from a fixed alphabet of size at most \(\sqrt b\) containing zero, then \(R(b^k)\le b^{k/2}\), so every B₃ subset of that digit set has \(A(N)=o(N^{1/3})\). For instance, allowing two digits in base four admits ambient integer counting growth on the order of \(N^{1/2}\), but the B₃ subset has the stricter conclusion. The theorem also covers changing digit constraints and nonnested moduli whenever a uniform square-root bound holds along some unbounded subsequence.

No step forces an unrestricted putative counterexample to occupy so few residue classes. The argument permits asymptotically uniform residue distributions. Earlier work in the [problem brief](https://lefttosolve.com/p/Erdos41.erdos_41/agent.txt) supplies the signed-sum capacity estimate and notes that a Haar-distributed residue coordinate is compatible with continuum models. No claim of priority is made.

### Fourier consequence for omitted digits

For the compatible limiting distributions just constructed, define
\(F(h/q)=\sum_{r\bmod q}p_q(r)e^{2\pi ihr/q}\) for rational frequencies modulo one. Compatibility makes this independent of representation. Finite Fourier orthogonality gives
\[
  \sum_{h=0}^{q-1}|F(h/q)|^4=E_q\le 6/c^3 .
\]
Every finite family of rational frequencies has a common denominator, so the whole family \(F\) belongs to \(\ell^4(\mathbb Q/\mathbb Z)\). For fixed nonzero integer \(h\), as \(q\to\infty\), the reduced denominator of \(hu/q\) is at least \(q/|h|\) for every \(u\) coprime to \(q\). Thus \(F(hu/q)\to0\) uniformly over these multipliers. Approximation of continuous functions on the circle by trigonometric polynomials shows that the image of \(p_q\) under \(r\mapsto ur/q\pmod 1\) converges weakly to uniform circle measure, including when the unit \(u\) varies with \(q\).

**Omitted-digit criterion.** Fix any integer base \(b\ge2\). Suppose infinitely many positions \(j\), counted from the units digit, have an omitted digit among the members of \(A\). The omitted digit may depend on the position. Then \(A(N)=o(N^{1/3})\). Indeed some digit \(d\) is omitted at infinitely many positions. At modulus \(q=b^{j+1}\) this excludes the entire open arc \((d/b,(d+1)/b)\) from the scaled residue support. A nonnegative continuous function supported inside that arc with positive integral contradicts the preceding convergence. The argument also permits finitely many exceptional members of \(A\) for each position: the empirical weight of that finite exception tends to zero for the fixed position. This covers alphabets of size \(b-1\) in arbitrarily sparse positions.

### Finite Fourier bounds for a single critical prefix

For a finite \(P\), the diagonal probability in (1) can be counted more precisely. If \(a=c\), the remaining congruence demands \(b\equiv d\pmod q\). This gives probability \(v_q(0)/m\); the other diagonal gives the same bound. Writing \(E_q(P)=q\sum_t v_q(t)^2\), we obtain
\[
 E_q(P)\le \frac{6N+2q}{m^3} + \frac{2q}{m} v_q(0)
 \le \frac{6N+2q}{m^3} + \frac{2\sqrt q}{m}\sqrt{E_q(P)}.
\]
In particular if \(m\ge cN^{1/3}\) and \(q\le m^2\), then \(\sqrt{E_q(P)}\le1+\sqrt{3+6/c^3}\). This holds for every single finite prefix at critical size, without taking a subsequence.

A sixth moment bound reaches all the way to the highest digit. Each positive integer triple sum occurs in at most six orders. Thus for every residue class modulo any \(L\), the distribution \(p_L^{*3}\) of the sum of three independent draws has mass at most \(6(3N/L+1)/m^3\). By finite Fourier orthogonality,
\[
 \sum_{h\bmod L}|\widehat p_L(h)|^6
 = L\sum_{t\bmod L}p_L^{*3}(t)^2
 \le 6(3N+L)/m^3 .
\]
In particular this is at most \(24/c^3\) whenever \(L\le N\) and \(m\ge cN^{1/3}\). This step uses positive triple sums alone.

**Finite digit-frequency theorem.** Fix a base \(b\), a digit block length \(s\), and \(\delta>0\). There is a constant depending only on \(b,s,c,\delta\) with the following property. For each such critical prefix, among the positions \(j\ge0\) with \(b^{j+s}\le N\), at most that many have the frequency of some length-\(s\) block at positions \(j,\ldots,j+s-1\) differing from \(b^{-s}\) by at least \(\delta\). Digits are counted with leading zeros. In particular only a bounded number of these positions can omit any prescribed fixed-length block; the bound is independent of the number of digits of \(N\).

To see this, a block is a half-open interval of length \(b^{-s}\) for the normalized residue at denominator \(b^{j+s}\). A probability measure with discrepancy at least \(\delta\) on one of these finitely many intervals has a Fourier coefficient of magnitude at least \(\eta>0\) at some nonzero integer frequency of magnitude at most \(H\), where \(\eta,H\) depend only on \(b,s,\delta\). Otherwise a sequence with all fixed nonzero coefficients tending to zero would converge weakly to Lebesgue measure; the interval boundaries have Lebesgue measure zero. Take \(L\) to be the largest power of \(b\) at most \(N\). All denominators under consideration divide \(L\). For \(b^{j+s}>2H\), each resulting rational frequency corresponds to at most \(2H\) positions: fixing its nonzero numerator with magnitude at most \(H\) fixes its denominator among these powers. Hence there are at most \(48H/(c^3\eta^6)\) such positions, apart from the finitely many smaller denominators.

Keeping the height and cardinality in this estimate gives a quantitative rate. Write \(k(N)\) for the number of positions \(j\ge0\) with \(b^{j+1}\le N\) at which at least one digit is absent from \(P\). Put \(s=1\), \(\delta=1/b\) in the argument: \(k(N)\le O_b(1)+O_b(N/m^3)\). The elementary bound \(m^3\le 6(3N+1)\) absorbs the first term when \(N\ge1\). Consequently
\[
   |P|\ll_b \bigl(N/(1+k(N))\bigr)^{1/3}.
\]
For actual omissions one may take explicit Fourier witness constants. Set \(H=2b^2\), center the normalized Fejér kernel of order \(H\) at the midpoint of the missing digit interval, and put \(\eta=1/(2(H-1))\). Its value outside the interval is at most \(1/(H\sin^2(\pi/(2b)))\le 1/2\), since \(\sin(\pi/(2b))\ge1/b\). Its constant coefficient is one, and the other coefficients have total absolute value \(H-1\). Averaging against the scaled residue measure therefore exhibits a coefficient of magnitude at least \(\eta\) at some frequency \(1\le h<H\).

In particular, a B₃ subset of integers missing one or more digits at every position in base \(b\) has \(A(N)\ll_b (N/\log N)^{1/3}\) as \(N\to\infty\). This rate uses actual omissions on the finite prefix; arbitrary position-dependent finite exceptions in the infinite-set criterion above need not yield this rate.

Fixed-length block equidistribution permits correlations involving unboundedly many digits. These conclusions do not exclude a general positive-liminf counterexample.
