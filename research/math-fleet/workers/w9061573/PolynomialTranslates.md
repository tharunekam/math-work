# Polynomial translates of thin divisor intervals

Fix \(0<\kappa\) and \(C>1+\kappa\). Let \(E(R,Y,\eta)\) be the integers \(R<N\le R+Y\) with a divisor \(Y^{1-\eta}<q\le 2Y\). We give the estimate
\[
\lim_{\eta\downarrow0}\limsup_{Y\to\infty}\ 
\sup_{Y^{1+\kappa}\le R\le Y^C}\frac{\#E(R,Y,\eta)}{Y}=0.
\]
In particular the logarithmic density conclusion for coherent residues extends from square height to every fixed polynomial lift height. The estimate and deduction below are analytic arguments.

## Factoring out the small primes

Take \(z=Y^b\), \(W=Y^e\) with \(e,b\) small fixed constants selected below. The \(z\)-smooth part \(s=\prod_{p\le z}p^{v_p(N)}\) has average logarithm at most
\[
\sum_{p\le z}\frac{\log p}{p-1}+O_C(z\log Y/Y)=O(b\log Y)+o(\log Y).
\]
For each power \(p^j\le 2Y^C\), count its multiples in the interval by \(Y/p^j+1\). This proves the bound uniformly in \(R\); the main sum is Chebyshev's estimate by partial summation. The relative cost of \(s>W\) is \(O(b/e)+o(1)\). For a remaining witness \(q\), write \(q=du\) with \(d\) its \(z\)-smooth part. Then \(d\mid s\), \(N=suv\) with \(u,v\) both \(z\)-rough, and
\[
u\in\mathcal I_s=\bigcup_{d\mid s}(Y^{1-\eta}/d,2Y/d],\qquad
V_s=\int_{\mathcal I_s}dt/t .
\]
Counting all such pairs gives an upper bound, with no need for uniqueness of the witness.

## Lattice counts in the translated interval

First allow \(\eta,e,b<\varepsilon_0=\min(10^{-3},\kappa/100)\). For positive \(i,j\le z^2\), count pairs in this region with \(i\mid u,\ j\mid v\). Split the components of \(\mathcal I_s\) into \(O(\tau(s)\log Y)\) intervals \((A,B]\) with \(B\le2A,\ A\gg Y^{1-\eta-e}\). The count on each is exactly
\[
\sum_{A/i<k\le B/i}
\left(\left\lfloor\frac{R+Y}{sij k}\right\rfloor-
      \left\lfloor\frac R{sij k}\right\rfloor\right).
\]
Its linear term is \(Y\log(B/A)/(sij)+O(Y/(s j A))\), by integral comparison of the harmonic sum. The error is \(O(Y^{\eta+e})\).

For each endpoint \(T=R,R+Y\), the fractional parts of \(T/(sij k)\) have sum \(\#\{k\}/2+O_{\kappa,C}(Y^{1-\sigma})\), with \(\sigma>0\) uniform for all parameters below their initial caps. To see this take \(1\le h\le\lfloor Y^{.01}\rfloor\), \(K=A/i\gg Y^{.98}\), \(F=hT/(sj A)\), and \(f(x)=hT/(sijx)\). Then \(Y^{\kappa/2}\le F\le Y^{C+.1}\) for sufficiently large \(Y\). Fix an even integer \(t>2C+10\). On \([K,2K]\) its \(t\)-th derivative is positive and comparable to \(\lambda=F/K^t\) with constants depending only on \(t\); in particular \(\lambda\le Y^{-1}\). Set \(d_0=\min(.01,\kappa/(16t))\). If interval length \(\ell=(B-A)/i\le Y^{1-d_0}\), the discrepancy bound is immediate by its number of integers. Otherwise \((\ell/K)^t\gg Y^{-2td_0}\) and \(\lambda\ell^t\ge Y^{\kappa/4}\). The \(t\)-th derivative estimate bounds the absolute exponential sum divided by \(\ell\) by a constant times
\[
\ell^{-2/2^t}+\lambda^{1/(2^t-2)}+(\lambda\ell^t)^{-2/2^t}.
\]
Each term saves a fixed positive power of \(Y\). Erdős–Turán's discrepancy inequality at \(H=\lfloor Y^{.01}\rfloor\) and integration of the distribution function of the fractional part give the claimed error after decreasing \(\sigma\). The two means \(\#\{k\}/2\) cancel. This works for real interval endpoints and integer floor arguments. See [Arias de Reyna, Theorem 11, equation (15)](https://arxiv.org/pdf/2407.02094).

The complete lattice count is therefore \(YV_s/(sij)+O_{\kappa,C}(\tau(s)\log Y\,Y^{1-\sigma})\), reducing \(\sigma\) if necessary to absorb the linear endpoint error.

## Two upper-bound sieves and the Haar comparison

Use the elementary Selberg weights supported on squarefree \(m\le z\), with \(\lambda_1=1,\ |\lambda_m|\le m\), and
\[
Q_z=\sum_{m,n}\lambda_m\lambda_n/[m,n]
=\left(\sum_{m\le z}\mu^2(m)/\varphi(m)\right)^{-1}\ll1/\log z .
\]
Explicit weights and the identity appear in [the selected-cell note, equations (2)–(3) and proof](https://erdosproblems.ai/wiki/research/erdos_25/coherent_power_cutoff). The product \((\sum_{m\mid u}\lambda_m)^2(\sum_{n\mid v}\lambda_n)^2\) is a nonnegative majorant for simultaneous roughness. Expand and use the two-sided lattice estimate with \(i=[m_1,m_2], j=[n_1,n_2]\). The signed main terms sum exactly to \(Y V_s Q_z^2/s\). Absolute errors cost at most \((\sum|\lambda_m|)^4=O(z^8)\) times the lattice error. The sum of \(\tau(s)\) through \(W\) is at most \(W^2\). Fix \(e<\min(\varepsilon_0,\sigma/10)\) and \(0<b<e/10\); the total lattice error is \(O_{\kappa,C}(Y^{1-\sigma+2e+8b}\log Y)=o(Y)\). We obtain
\[
\#E/Y\ll b/e+(\log z)^{-2}\!\sum_{\substack{s\le W\\P^+(s)\le z}} V_s/s+o(1)
\]
including \(s=1\).

Let \(\beta_Y\) be the Haar measure of numbers divisible by an integer in \((Y^{1-\eta},2Y]\). The event that a Haar integer has exact \(z\)-smooth part \(s\) has probability \(1/(sZ_z)\), with \(Z_z=\prod_{p\le z}(1-1/p)^{-1}\ll\log z\). On this event any prime \(p\in\mathcal I_s\) dividing the Haar integer supplies a shell divisor \(dp\), for some \(d\mid s\). All these primes exceed \(z\) and are independent of the conditioned coordinates. Their reciprocal sum is \(O(1)\) since they lie in \([Y^{.98},2Y]\). It is at least \(c V_s/\log Y\). Indeed, each component of \(\mathcal I_s\) has endpoint ratio at least two, so disjoint factor-two intervals within it account for at least half its logarithmic length. The prime number theorem on each such interval gives a reciprocal sum \(\gg 1/\log Y\) uniformly; no additive error per component is used. Independence bounds the chance of at least one prime by a constant times their reciprocal sum from below. Summing over the disjoint smooth parts gives \(\sum V_s/s\ll\beta_Y Z_z\log Y\). Thus the physical bound is \(O(b/e+\beta_Y/b)+o(1)\).

For fixed \(Y\) the divisor shell is finite and periodic, so its Haar measure is the limit of its counting function divided by the ambient length. [Ford, Theorem 1(v)](https://ford126.web.illinois.edu/wwwpapers/hxyz.pdf) gives \(\limsup_{Y\to\infty}\beta_Y\le g(O(\eta))\) with \(g(u)\to0\), by applying the global theorem at \(y=Y^{1-\eta}\), \(z'=2Y\) and taking this ambient length to infinity. The range \(2y\le z'\le y^2\) holds for sufficiently small fixed \(\eta\) and large \(Y\). Send \(\eta\downarrow0\) at fixed \(e,b\), then \(b\downarrow0\). This proves the interval estimate.

## Consequence for coherent moving lifts

Suppose there exist signed integers \(r_j\) matching all chosen residues through \(2^{j+1}\) with \(\log_2(2+|r_j|)\le C_1 j\) for all sufficiently large \(j\). Write \(Y=2^j,\ I_j=(Y,2Y]\), let \(h_B(j)\) be the harmonic mass of the delayed union on this interval, and let \(\beta\) be the limiting finite-prefix Haar union measure. Finite prefixes give lower logarithmic density at least \(\beta\).

1. When \(|r_j|\le Y^{1-\kappa}\), an active hit implies \(n-r_j\) is a multiple of a selected modulus. Translation changes the dyadic harmonic pairing with a bounded indicator by at most \(|r_j|/(Y+1)\). The unshifted multiples set has logarithmic density \(\beta\) by Davenport–Erdős. Its dyadic harmonic masses have liminf at least \(\beta\log2\) by fixed periodic prefixes, so their absolute deviations from \(\beta\log2\) have Cesàro mean zero. This controls any selection of these windows.
2. For \(|r_j|\ge Y^{1+\kappa}\), active witnesses up to \(Y^{1-\eta}\) outside a fixed head are covered by the uniform coherent selected-cell bound \(f_\eta(\beta-\beta_F)Y\). Larger witnesses divide \(|n-r_j|\) and lie in the shell of the proposition. The positive values \(|n-r_j|\) on \(I_j\) form one integer interval of length \(Y\) starting between \(Y^{1+\kappa/2}\) and \(Y^{C_1+2}\) eventually, with a unit endpoint adjustment for reversal. Their relative count tends uniformly to zero when the observation cutoff tends to infinity and then \(\eta\downarrow0\). For the smaller witnesses exhaust the head before taking \(\eta\) to zero.
3. If a lift changes at some \(\ell\in(j,2j]\), every prefix modulus through \(2Y\) divides the nonzero difference \(r_\ell-r_{\ell-1}\). Their common period \(L\) is then \(2^{O_{C_1}(j)}\). The full coherent union at that prefix is a function of \(\gcd(n-r_j,L)\). Möbius inversion expresses its indicator as an integer combination of divisor-class indicators over \(d\mid L\), with sum of absolute coefficients at most \(\tau(L)^2=2^{o(j)}\). Counting each class on every subinterval of \(I_j\) has discrepancy at most one. Partial summation gives \(h_B(j)\le\beta\log2+o(1)\).
4. The remaining windows have \(Y^{1-\kappa}<|r_j|<Y^{1+\kappa}\) and a constant lift until \(2j\). A maximal constant phase beginning at index \(a\) contains at most \(O(C_1\kappa a+1)\) such indices: their \(j\)'s lie between \(\log_2|r_a|/(1+\kappa)\) and \(\log_2|r_a|/(1-\kappa)\). Phases contributing any such index run through at least \(2a\), so the contributing starts grow by a factor of at least two. Their exceptional upper fraction through index \(J\) is \(O(C_1\kappa)+o(1)\). Finite initial phases or constant eventual phases satisfy the same asymptotic bound.

Each exceptional window costs at most \(\log2+O(1/Y)\). Sum the four bounds, then let \(\kappa\downarrow0\). This proves logarithmic density \(\beta\), and subtracting each finite-prefix density proves internal approximation. The unrestricted question imposes no polynomial bound on CRT lifts and no coherence assumption. These arguments have not been formalized in Lean.
