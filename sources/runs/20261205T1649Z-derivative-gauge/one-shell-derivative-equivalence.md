# A one-shell arithmetic criterion for a finite positive totient-ratio derivative

For a real \(0<x<1\) and squarefree \(m\), set \(R_m=\varphi(m)/m\), \(p_m=P^+(m)\) with \(p_1=1\), and \(T_m=1/|R_m-x|\) when \(R_m\ne x\). Define the finite sums
\[
 S_\sigma(H,x)=
 \sum_{\substack{m\ {\rm squarefree},\ H<T_m\le 2H,\ p_m\le T_m\\
                   \sigma(R_m-x)>0}}\frac1m,\qquad \sigma=\pm1 .
\]
Only primes at most \(2H\) enter this formula. Let \(F\) be the asymptotic distribution function of \(\varphi(n)/n\). Then for every \(d>0\),
\[
 F'(x)=d
 \quad\Longleftrightarrow\quad
 \lim_{H\to\infty}\frac{H S_+(H,x)}{\log H}
 =\lim_{H\to\infty}\frac{H S_-(H,x)}{\log H}
 =\frac{e^\gamma x d}{2}. \tag{1}
\]
The variable \(H\) ranges over positive reals. Existence of a common finite, strictly positive limit at one interior centre would disprove the interior assertion of Erdős 50. The proof below does not exhibit such a centre or exclude one.

**Distribution.** For independent Bernoulli bits \(B_p\) of means \(1/p\), let \(\mathcal X=\prod_p(1-1/p)^{B_p}\) and \(R_P=\prod_{p\le P}(1-1/p)^{B_p}\). The full product converges to a positive value almost surely since the expected sum of its negative log jumps is finite. For each fixed finite prime set the divisibility indicators of the natural numbers have this limiting joint law by the Chinese remainder theorem. The average log-tail up to an integer sampling bound \(N\) is at most \(\sum_{p>P}[-\log(1-1/p)]/p\), because \(\lfloor N/p\rfloor/N\le1/p\). Finite approximation proves weak convergence of the ratios to \(\mathcal X\). Different squarefree prime subsets give distinct Euler ratios by cancellation and inspection of the largest differing prime. A single finite-prefix atom has probability at most \(V(P)=\prod_{p\le P}(1-1/p)\), which tends to zero. Conditioning on the independent positive tail preserves this upper bound on the mass of any singleton. The law \(\mu\) of \(\mathcal X\) is therefore atomless and \(F\) is its CDF at every centre. The squarefree uniqueness argument appears in [Toulmonde, §2.1](https://www.impan.pl/shop/en/publication/transaction/download/product/83896).

Writing \(\nu_P\) for the law of \(R_P\), the exact probability of a pattern \(m\) is \(V(P)/\varphi(m)\). Its independent positive log-tail \(W_P=\sum_{p>P}-B_p\log(1-1/p)\) satisfies
\[
 |\mathcal X-R_P|\le W_P,\qquad \mathbb E W_P=O(1/(P\log P)).
\]
The expectation bound follows from partial summation and the prime number theorem. For \(P=cH\), each fixed \(c>0\) has \(V(P)\log H\to e^{-\gamma}\) by Mertens' theorem.

**A local tail comparison.** Put \(h=1/H\) and \(M(r)=\mu([x-r,x+r])\). Assume first that \(M(r)=O(r)\). For \(P=cH\), the probability that an independent copy of \(W_P\) is at most \(h\) tends to one. Hence \(\nu_P([x-r,x+r])\le 2M(r+h)\) for all \(r\ge0\) and large \(H\). If a full hit is in a fixed bounded normalized window about \(x\) and \(W_P>\epsilon h\), condition on \(v=W_P\) and use the preceding inequality with \(r=O(h)+v\). This contribution is
\[
 O\!\left(h\Pr(W_P>\epsilon h)+\mathbb E W_P\right)=o(h)
\]
for every fixed \(\epsilon>0\). One may extend the linear bound for \(M\) to all positive radii by increasing its constant. Prefix hits on a contracted window and \(W_P\le\epsilon h\) are independent events whose intersection implies a full hit. Full hits on the small-tail event imply prefix hits in the expanded window. These comparisons work with either sign and with any fixed positive cap factor \(c\).

**Necessity.** If \(F'(x)=d\), then \(M(r)=O(r)\). The local comparison shows that for each \(0<u<v<\infty\) the fixed-cap prefix on \(\{u\le \sigma H(R_P-x)\le v\}\) has mass \(dh(v-u)+o(h)\). For the shell \(H<T_m\le2H\), its self cutoff \(p_m\le T_m\) includes every pattern with \(p_m\le H\) and is included among those with \(p_m\le2H\). On that signed shell \(1/m=R_m/\varphi(m)\) with \(R_m=x+O(h)\). Apply the two deterministic cap estimates with normalized endpoints \(1/2,1\), using expanded and contracted endpoints if necessary. Both give the limit on the right of (1).

**Sufficiency.** Suppose both normalized shell sums tend to a common \(K>0\). For each sign the corresponding harmonic tail \(L_\sigma(H)=\sum_{T_m>H,\ p_m\le T_m,\ \sigma(R_m-x)>0}1/m\) is the sum of the disjoint dyadic shells starting at \(2^jH\). The convergence in the hypothesis controls all starts \(\ge H\), and \(\sum 2^{-j}=2,\ \sum j2^{-j}<\infty\). Consequently
\[
 L_\sigma(H)\sim 2K\,\frac{\log H}{H}.
\]
An attained centre \(x=R_n\) cannot obey this conclusion. Every sufficiently large prime \(p\nmid n\) yields \(R_{np}=x(1-1/p),\ T_{np}=p/x>p\), and the harmonic tail of these distinct patterns diverges. More precisely, restricting to \(xH<p\le 2xH\) gives \(S_-(H,x)\ge(\log 2+o(1))/(n\log H)\) by the prime number theorem. Thus the assumed criterion leaves only an unattained centre, so a prefix hit at \(x\) can be excluded.

Obtain the bound \(M(h)=O(h)\) directly from the shell data. Take \(P=H/2\). Each prefix hit in \([x-2h,x+2h]\) has \(p_m\le P\le T_m\). Its total mass is \(O(V(P)[L_+(H/3)+L_-(H/3)])=O(h)\), using \(R_m\ge x/2\) for large \(H\). Write \(D^*(r)=\sup_{u\ge r}M(u)/u\), finite for each \(r>0\). The independent-copy argument gives
\(\nu_P([x-h-v,x+h+v])\le 2M(2h+v)\le2(2h+v)D^*(h)\).
Integrating this for \(v=W_P>h\), and using the bound on the prefix when \(v\le h\), gives
\[
 M(h)/h \le C+O(1/\log H)D^*(h).
\]
This holds uniformly sufficiently near zero. Take the supremum over scales from \(h\) up to a fixed small bound \(h_0\), using \(D^*(u)\le D^*(h)\) on that range. Scales above \(h_0\) contribute a fixed bound. Absorb the coefficient, chosen smaller than \(1/2\). This proves \(M(h)=O(h)\), making the local tail comparison available.

For \(0<u<v\), subtract the harmonic tails at \(H/v\) and \(H/u\). The raw self-cutoff harmonic sum on \(u\le \sigma H(R_m-x)<v\), with consistent half-open endpoints, equals \((2K+o(1))(v-u)\log H/H\). Multiplication by \(V(cH)/R_m\) on that window turns the corresponding sum of cylinder weights into \((2Ke^{-\gamma}/x+o(1))(v-u)/H\), for every fixed \(c>0\). For a lower bound on the full measure, use a contracted signed window and a deterministic cap at least its largest \(T_m\). All the self-cutoff patterns occur in that prefix. For an upper bound use an expanded window and a deterministic cap at most its smallest \(T_m\), so all those prefix patterns occur in its self cutoff. Both caps have the form \(cH\). Apply the local tail comparison and then let the endpoint margins vanish. Each full signed shell \([h/2,h]\) now has mass \(dh/2+o(h)\), with \(d=2Ke^{-\gamma}/x\). Summing disjoint half-open shells at \(h/2^j\) gives \(dh+o(h)\) on each side. Atomlessness handles all endpoints. This proves (1).

**Endpoints of the registered problem.** The right derivative at zero vanishes because \(\mathbb E[\mathcal X^{-2}]<\infty\) since its Euler product has factors \(1+((1-1/p)^{-2}-1)/p=1+O(p^{-2})\), and Markov gives \(F(h)=O(h^2)\). At one the left difference quotient tends to infinity. Suppressing all selected primes through \(H=1/h\) has probability \(V(H)\asymp1/\log H\). With independent probability \(1-o(1)\) the remaining log loss is less than \(h/2\). This places the product above \(1-h\), and \(H/\log H\to\infty\). Thus existence of an \(x\) in the full registered interval with a finite positive derivative is equivalent to existence of an interior \(x\) with the common positive finite arithmetic limit in (1).

**Rational arithmetic.** At \(x=a/b\) in lowest terms, put \(e_m=b\varphi(m)-am\). Eligibility is exactly \(p_m|e_m|\le bm\). For integer \(H\), the signed shell requires \(\sigma e_m>0,\ H|e_m|<bm\le2H|e_m|\). The complete sum is an exact rational number with common denominator dividing \(\prod_{p\le2H}p\). For \(x=3/4\) the two limiting constants in (1) would both be \(3e^\gamma d/8\).

The [reciprocal-defect law](sharp-reciprocal-defect-law.md) further predicts how largest prime factors and accuracy jointly contribute at a rational centre. Both results concern the entire weighted collection of patterns on each side.


**Smaller cutoffs at unattained centres.** Let \(g\) be eventually increasing, \(\log g(T)\sim\log T\), and \(g(T)\log g(T)/T\to\infty\). At every nonattained centre (1) also holds with \(p_m\le g(T_m)\). In each use of a deterministic endpoint cap, take \(P=g(cH)\) at the matching fixed endpoint \(cH\). These caps satisfy \(V(P)\log H\to e^{-\gamma}\) and \(\mathbb E W_P=o(h)\), so the harmonic-tail proof and the supremum argument apply with \(P=g(H/2)\) in the central bound. For example \(g(T)=T/(\log T)^{1-\epsilon}\) works for every fixed \(0<\epsilon<1\). This extension assumes nonattainment explicitly, since a sublinear cutoff can omit the single-large-prime extensions of an exact anchor.
