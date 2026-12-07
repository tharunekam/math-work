# A cofactor with a bounded-rank remainder

Write every selected singleton modulus as \(q=mt\), where \(\Omega(t)\le r\) for a fixed integer \(r\ge1\), counting prime factors with multiplicity. Set \(g(x)=\log(3x)/(\log\log(3x))^r\) and \(T_B(x)=\sum_{q\le x,\,m>Bg(x)}1/q\). If
\[
\lim_{B\to\infty}\limsup_{x\to\infty}\min(1,T_B(x))=0,
\]
finite subfamilies approximate the delayed union in upper natural density. Its natural density equals the Haar measure of the union of full cylinders. No coprimality of \(m,t\) is necessary.

## The finite counting input

Take finitely many full cylinders \(C_i=[a_i]_{u_i}\) with \(\Omega(u_i)\le r\), of Haar union measure \(\beta\). Through \(T\) their delayed union contains at most \(2^rT\beta\) integers. Multiple residues at one modulus are allowed here. Assign each covered integer to one active witness. Let \(c_i\) be the fraction of the full interval assigned to \(i\), and write \(\alpha=\sum c_i\). For a face \([b]_v\), put \(s_{v,b}=\sum c_i\) over \(v\mid u_i,\ a_i\equiv b\bmod v\). Its assigned integers are disjoint and active above \(u_i\ge v\), so \(s_{v,b}\le1/v\). On Haar space put \(Z=\sum u_i c_i 1_{C_i}\). CRT and the identity \(\gcd(u,w)=\sum_{v\mid u,w}\varphi(v)\) give
\[
\mathbb EZ=\alpha,\quad \mathbb EZ^2\le\sum_v\varphi(v)\sum_b s_{v,b}^2
 \le\sum_i c_i \sum_{v\mid u_i}\varphi(v)/v\le2^r\alpha .
\]
The first inequality allows extra nonnegative terms from pairs incompatible at their greatest common divisor. Cauchy–Schwarz on the support yields the claim. This finite result and the fiber method below are adapted from the cited work.

## Counting on fibers

Take \(D=\lfloor Bg(x)\rfloor\). Color primes cyclically in increasing order with \(k\) colors, and color \(m>1\) by its largest prime factor. Assign one any color. The lcm \(L_i(D)\) of the \(m\le D\) of color \(i\) satisfies
\[
\log L_i(D)\le C D/k+C\sqrt D\log(2D)+C\log(2D)
\]
with absolute \(C\), by the proof in [NaturalCofactorEndpoint.md](NaturalCofactorEndpoint.md). Fix a finite head \(F_i\) in each color. Enlarge \(L_i(D)\) by taking its lcm with that fixed head period, and denote the result by \(L\). For near \(q=mt\) of this color, \(m\mid L\), so \(u=q/\gcd(q,L)\mid t\). On the fiber \(n=b+Lj\), \(0\le b<L\), strengthen activation to \(n\ge \operatorname{lcm}(q,L)=Lu\). If compatible, the cylinder then specifies one class for \(j\bmod u\) with \(j\ge u\). Every fiber outside the full head has count at most \(2^r(x/L)\) times the conditional Haar measure of the near union on that fiber, by the finite estimate and \(j\le\lfloor x/L\rfloor\). Sum over such fibers. Their total is at most \(2^r x\,\mu(U_i\setminus U_{F_i})\), where \(U_i\) is the full color union. The full and the delayed fixed heads eventually agree on integers.

Drop the first \(\varepsilon_x x\) integers once for all colors, with \(\varepsilon_x=1/\log(3x)\). Any subsequent actual hit lost to the stronger activation has \(t>Y=\varepsilon_x x/L_*\), where \(L_*\) is the largest enlarged lcm. Its original singleton contributes at most \(x/(mt)\). Summing over all colors once costs at most
\[
H_D\sum_{Y<t\le x,\,\Omega(t)\le r}1/t
\]
in relative count. For fixed \(r\), the counting function of the admissible \(t\le y\) is \(O_r(y(\log\log(3y))^{r-1}/\log(2y))\). Indeed, count their logarithmic weights by peeling off a prime (cost at most \(r\) with multiplicity), use \(\sum_{p\le z}\log p=O(z)\), bound the remaining reciprocal sum by \(O_r((\log\log(3y))^{r-1})\), and separate \(t\le\sqrt y\). Partial summation for \(Y\ge\sqrt x\) bounds the last prime-factor reciprocal sum by
\[
O_r\!\left((\log\log(3x))^{r-1}\frac{1+\log(x/Y)}{\log x}\right).
\]
Here \(\log(x/Y)\le CD/k+O(\sqrt D\log(2D)+\log\log(3x))+O_F(1)\). Thus \(Y\ge\sqrt x\) eventually and the total relative cost is at most \(C_r B/k+o_{B,k,F}(1)\). The constant is independent of \(k\), since each chosen pair was counted only once across all colors.

The proportion outside \(F=\bigcup F_i\) is consequently at most
\[
\min(1,T_B(x))+C_r B/k+2^r\sum_i\mu(U_i\setminus U_{F_i})+o_{B,k,F}(1).
\]
First choose \(B\) to bound the tail, next \(k\), finally the finite heads. This gives finite internal approximation and the density.

## Limit of logarithmic averaging

For the raw reciprocal bound, optimizing over \(B\) makes the averaged condition equivalent to the same tail criterion. For \(X\le x\le X^2\) one has \(g(x)\le 2g(X)\) for large \(X\), hence \(T_B(x)\ge T_{2B}(X)\). The logarithmic-time mean of \(\min(1,T_B(x))\) through \(X^2\) is thus at least \(\tfrac12\min(1,T_{2B}(X))\), using normalization \(\log(X^2)\). The converse limiting implication follows from the limsup bound.

This leaves unrestricted moduli open. For the set of all integers, products of \(r+1\) distinct primes between \(2B\log X\) and \(X^{1/(2r+2)}\) alone have divergent reciprocal sum as \(X\to\infty\) at fixed \(r,B\). At least one such prime remains in the cofactor in any permitted factorization. For \(r=1\) [the prime-coordinate argument](NaturalCofactorEndpoint.md) attains the stronger scale \(\log x\).

The finite rank estimate and the integer fiber refinement come from [bounded prime rank](https://erdosproblems.ai/wiki/research/erdos_25/bounded_prime_rank) and [squarefull kernel truncation, equations (13)–(20)](https://erdosproblems.ai/wiki/research/erdos_25/squarefull_kernel_truncation). This is a mathematical deduction with a cofactor-tail hypothesis. Historical priority has not been established.
