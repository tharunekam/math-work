# Every finite dyadic-period prime family leaves positive Fibonacci shift density

Let \(T_p\) be the full period of the Fibonacci pair modulo the odd prime \(p\). For any finite set of primes with \(T_p\) a power of two, prescribe one residue \(r_p\bmod p\) independently. On the even-even index grid \(s=2i,t=2k\), the proportion of pairs for which
\[
 F_{2i}+F_{2k}^2\not\equiv r_p\bmod p\quad\hbox{for all selected }p
\]
is at least \(5478138034729/316659348799488>0.01729\). The proportion is over any full common period in \(i,k\); deleting the finitely many small indices does not change it. Imposing any fixed classes on \(i,k\bmod3\) preserves the proportion by CRT. Thus for either input parity one can require \(s,t>1\), at least one Fibonacci term odd, and a shift of parity opposite to the input. For example \(s\equiv0,t\equiv2\bmod6\) yields an odd shift; \(s\equiv t\equiv2\bmod6\) yields an even shift with both Fibonacci terms odd. No complete arithmetic-progression cover has true joint period a power of two, irrespective of the number of primes.

There is a direct consequence for actual prime representations in progressions. Suppose all odd prime divisors of \(M\) have dyadic Fibonacci period. For every residue \(a\bmod M\) choose an input parity compatible with \(a\bmod M\), and pick an admissible escaping shift \(b\) with \(r_p=a\bmod p\) for the odd \(p\mid M\). If \(M\) is even, the parity choice makes \(a-b\) odd. Thus \(\gcd(a-b,M)=1\). Dirichlet's theorem gives infinitely many odd primes \(P\equiv a-b\bmod M\); when \(M\) is odd one can apply Dirichlet modulo \(2M\) to prescribe the odd representative for \(P\). Each \(n=P+b\) is in the given progression and is an actual representation of the required shape. The same holds on choosing \(s,t\) beyond any prescribed fixed cutoff, by periodic lifting.

## The per-characteristic estimate

For \(D=2^j\), \(j\ge3\), the primes with \(T_p\mid D\) divide \(F_{D/2}\). This is the state gcd identity \(G_{2m}=F_m\) for even \(m\). The primes with exact \(T_p=D\) divide \(L_{D/4}=F_{D/2}/F_{D/4}\). The odd prime 5 has period 20 and does not occur.

Put \(h=D/2\). In the algebraic closure of the residue field, fix a root \(\alpha\) of \(z^2-z-1\). Its conjugate root is \(-\alpha^{-1}\). For \(D\ge8\) the order of \(\alpha\) must be \(D\): otherwise the two roots would both have order dividing \(D/2\), contradicting the state period. In the split case \(p\equiv1\bmod D\); in the nonsplit case \(\alpha^{p+1}=-1\), giving \(p\equiv D/2-1\bmod D\).

On the even-even grid, \(x=\alpha^{2i}\) is uniform on \(\mu_h\) and \(y=\alpha^{4k}\) is independently uniform on \(\mu_{h/2}\). On fixing the output residue, Binet gives \(ax+b/x+dy+e/y=c\), with \(ab/de=-5\) and all four coefficients nonzero. For \(p\ge7\) this ratio is different from 1, since \(p\nmid6\). As a quadratic in \(y\), the discriminant is a product of two coprime quadratics \(a x^2-(c\pm2\sqrt{de})x+b\), up to square factors. A square product would make both factors squares, hence \(c=0\) and \(ab=de\), impossible. Therefore the curve is geometrically irreducible, including the singular values of \(c\). Its four boundary corners are smooth with coordinate valuations \((\pm1,\pm1)\) in all four combinations. These valuations give multiplicative independence modulo constants. Its normalization has genus at most one by bidegree \((2,2)\), with four points at infinity, so the positive Euler characteristic parameter is at most 4.

Corvaja and Zannier's Theorem 2 (equivalently their Corollary 2) applied to \(x^h,y^h\) bounds the number of points on the larger grid \(\mu_h^2\) by
\[
 \max(3\sqrt[3]{32}\,h^{2/3},\,48h^2/p).
\]
The exponent \(h\) need not be prime; it is coprime to \(p\), so the differentials on the normalized curve are nonzero. Counting normalization points bounds the number of distinct affine points. Division by the actual grid size \(h^2/2\) bounds the hit fraction by \(\max(20h^{-4/3},96/p)\), using \(3\sqrt[3]{32}<10\). Fixing \(y\) leaves a quadratic in \(x\), yielding the simultaneous elementary bound \(2/h=4/D\). These estimates are uniform in the forbidden residue.

P. Corvaja and U. Zannier, *Greatest common divisors of u−1, v−1 in positive characteristic and rational points on curves over finite fields*, JEMS 15 (2013), 1927–1942, Theorem 2 and Corollary 2. https://doi.org/10.4171/JEMS/409

## The finite layers

The odd primes of period dividing 64 are exactly \(3,7,47,2207\), by factoring \(F_{32}\). For all \(32^2=1024\) even-index pairs modulo 64, take the exact masks on which each of these primes yields each possible value. Exhaust the attained residues at the first three primes (651 choices); for the fourth remove the largest remaining class. Exactly 344 points remain in the worst case. Unattained residues can only remove fewer points. This initial exact bound includes every interaction between the four small primes.

At level \(j=7\), \(L_{32}=1087\cdot4481\), both factors prime. Charge each \(4/128\). For \(8\le j\le19\) put
\[
 B_j=\max(10^7,\,8\cdot2^{\lceil4(j-1)/3\rceil}).
\]
Enumerate both permissible prime progressions through \(B_j\), testing \(L_{D/4}\equiv0\) by repeated Lucas doubling. Composite candidates may be retained as additional overestimates; skipping multiples of 3, 5 and 7 cannot discard relevant primes. Every enumerated factor is charged \(4/D\). The remaining factors each exceed \(B_j\). The elementary inequalities \(L_{D/4}<2\phi^{D/4}\) and \(\phi^{10}<128\), with \(\phi=(1+\sqrt5)/2\), bound their number above by
\[
 \left\lfloor\frac{40+7D}{40\lfloor\log_2 B_j\rfloor}\right\rfloor .
\]
Each costs at most \(\min(4/D,20h^{-4/3})\) because \(B_j\ge8h^{4/3}\). The checker rounds the latter fractional power **up** on a \(2^{-48}\) grid using only integer cubes. Across \(7\le j\le19\), the total density charged by this union bound is at most \(9950256484063/35184372088832\).

## Every higher layer

For \(j\ge20\), the number \(K\) of exact-period characteristics satisfies
\[
 K\le\frac{1+7D/40}{j-2}\le\frac{9D}{50(j-2)}
\]
since every factor is at least \(h-1>2^{j-2}\). Separate the per-prime bound as \(20h^{-4/3}\) for each characteristic, plus \(96/p\) for those with \(p<8h^{4/3}\). The first total is at most \(10\,2^{-j/3}/(j-2)\), since \(2^{4/3}<13/5\). Summing from \(j=20\) gives at most \(1/36\): \(2^{-20/3}<1/100\) and \(2^{-1/3}<4/5\).

In increasing order the two candidate progressions have \(i\)-th term at least \(ih-1\), hence at least \(iD/4\). There are at most \(9h^{1/3}\) candidates below \(8h^{4/3}\). The bound on harmonic sums by \(1+\log x\) shows that the second total at this level is at most \(384(4+j/3)/2^j\), using \(1+\log(9h^{1/3})<4+j/3\). The sum for \(j\ge20\) is \(384\cdot22/2^{20}\). The complete high tail is therefore bounded by \(1321/36864\). Subtracting both tail bounds from \(344/1024\) gives the stated positive fraction.

For an infinite simultaneous choice of one residue per dyadic-period prime, the same argument gives that fraction of *Haar measure* in \(\mathbb Z_2^2\), by countable subadditivity. The ordinary integer-index conclusion above concerns finite prime sets, as required for arithmetic-progression covers. This argument does not establish primality of any residual.

The companion `dyadic-cover.py` runs with the Python standard library. It checks the exact low masks and all finite numerical bounds; `dyadic-cover.json` gives a separately calculated integer transcript.
