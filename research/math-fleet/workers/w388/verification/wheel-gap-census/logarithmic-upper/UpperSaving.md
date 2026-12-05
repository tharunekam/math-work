# A certified logarithmic upper bound for the genuine covering height

Put \(\delta_* = 1843/12500 = 0.14744\). The two upper estimates obtained here are
\[
 Y(x)\ll {x^2\over(\log x)^{2+\delta_*}},
 \qquad h(k)\ll {k^2\over(\log k)^{\delta_*}}.
\]
Here \(Y\) uses all primes up to \(x\) in the registered Erdős 687(i) definition. The unrestricted \(h(k)\) is the least interval length guaranteeing a coprime integer for any positive modulus with at most \(k\) distinct prime divisors. No matching lower bound for \(Y\) is obtained.

Rahil Banthia established \(1/8\) in both estimates. He identified the continuous constant \(Q=-1/100+2I/M_g\), proved that every fixed exponent gain below \(Q\) works, and reported the numerical prediction \(Q\simeq0.147449\). His constants appendix expressly distinguished the numerical mass \(M_g\simeq4.564586\) from its proved upper bound. The calculation below gives rigorous rational enclosures for that mass and for the omission integral, sufficiently tight to certify \(\delta_*<Q\). The sieve and its transfer to \(Y\) and \(h\) are due to OpenAI, Banks–Ford–Tao and Banthia as cited. [Banthia, original constants and scope](https://github.com/anotb/erdos-687-log-gain/blob/1b78f00d1768d89b44c1c0e077a87b4d5bc76d1e/constants.md) · [Banthia, paper and transfer](https://github.com/anotb/erdos-687-log-gain/blob/1b78f00d1768d89b44c1c0e077a87b4d5bc76d1e/note.tex) · [Palomar package for the prior exponent](https://github.com/anotb/erdos-687-palomar/tree/448df91424da4b0908348bfaa4b92a6275d7cfb0)

François Brunel's earlier archive already proves a stronger formula. The exact identities are \(I=47/24-3\log2+(\log2)^2\) and \(M_g=4e^{2\gamma}-4e^\gamma-1\). By varying the positive root-displacement constant he obtains the \(Y\) bound for every fixed \(0<s<2I/M_g=0.1574490185\ldots\). His file CoutFerme687.lean states the limit as an exact real expression and invokes the variable-displacement theorem. Our separate mesh and omission-series computation is an independent reproducible check inside this established range. This note does not improve Brunel's extremal exponent. [Brunel, exact calculation and variable displacement](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L2095-L2154) · [Brunel, exact formal conclusion](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/CoutFerme687.lean)

### Enclosing the invariant mass

Write \(A=2e^\gamma,\ g(s)=\log(1+1/s)\), with normalized even derivative weight \(E(s)=\phi_{\rm e}(s)/A\) for \(s\ge2\) and odd weight \(O(s)=\phi_{\rm o}(s)/A\) for \(s\ge1\). OpenAI's derivative-integral lemma gives positive nonincreasing weights. Their initial conditions are \(E(2)=2\) and \(O(s)=1\) on \([1,3]\). Indeed \(f(s)=A\log(s-1)/s\) near \(2\) and \(F(s)=A/s\) up to \(3\). Differentiating the lemma's integral with lower limit \(s-1\) gives
\[
 E'(s)=-{s\over(s-1)^2}O(s-1)\quad(s>2),\qquad
 O'(s)=-{s\over(s-1)^2}E(s-1)\quad(s>3).
\]
The kernel is \((t+1)/t^2\) at \(t=s-1\). The integrands are continuous on each step, so the integrated equalities suffice across the integer endpoints. [OpenAI, derivative weights and invariant densities](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/functions.tex#L241-L274)

Let \(d_1(s)=1/s-g(s)\), \(d_2(s)=1/s-(1-s^{-2})g(s)\), and
\[
 K=\int_2^\infty E(s)d_1(s)\,ds+\int_1^\infty O(s)d_2(s)\,ds .
\]
Both deficits are nonnegative and decreasing: \(d_1'=-1/[s^2(s+1)]\) and \(d_2=d_1+s^{-2}g(s)\). The invariant identities used by OpenAI and Banthia give the **equality** \(M_g=A(2-K)\). The unweighted sum of the two integrals of \(\phi_i(s)/s\) equals \(2A\) by the future-integral identities; subtracting the displayed deficits gives precisely the even density \(\phi_{\rm e}\) and the odd density \((1-s^{-2})\phi_{\rm o}\) times \(g\). [OpenAI, invariant-mass comparison](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/functions.tex#L504-L590)

Use mesh \(s_i=i/n,\ n=32768\), up to \(T=9\). Keep integer lower and upper bounds \(E_i^-,E_i^+,O_i^-,O_i^+\) with unit \(10^{-18}\). On a cell \([s_j,s_i]\), \(i=j+1\), the derivative loss for \(E\) lies between the right and left endpoint loss estimates. The right coefficient times the cell width is \(i/(i-n)^2\), and the left one is \(j/(j-n)^2\). Thus a valid next lower and upper pair is
\[
 E_i^-=\max(0,E_j^--\lceil j O_{j-n}^+/(j-n)^2\rceil),\qquad
 E_i^+=E_j^+-\lfloor i O_{i-n}^-/(i-n)^2\rfloor .
\]
Beyond \(3\) use the same formulas with \(O\) and \(E\) interchanged. The initial data are exact. Monotonicity of the kernel and the opposite weight proves the enclosure by induction. The initially undefined even values below \(2\) are never integrated or read by the odd recurrence.

Compute a lower Riemann sum for both nonnegative, nonincreasing integrands using their lower endpoint values at each *right* cell endpoint. Compute an upper sum with upper values at the left endpoint. All reciprocals and logarithms are enclosed with directed integer rounding. At \(s_i\), the atanh argument in \(g(s_i)\) is \(n/(2i+n)\le1/3\); nine terms and the positive geometric remainder enclose its twice-atanh series. The omitted tail of \(K\) is nonnegative and at most
\[
 {E(T)\over2T}+O(T)\bigl({1\over2T}+{1\over2T^2}\bigr).
\]
This follows from \(d_1\le1/(2s^2)\) and \(d_2\le1/(2s^2)+1/s^3\), using \(\log(1+t)\ge t-t^2/2\) and \(g(s)\le1/s\). In the bound \(O(T)\) denotes the odd derivative weight, not order notation.

An independent reading of the two primary derivative and invariant identities confirmed the shifts, signs and normalization above. The integer calculation gives \(K>0.7185595\). With \(H_n=\sum_{j=1}^n1/j\), use \(H_n-\log n-1/(2n)\le\gamma\le H_n-\log(n+1/2)\). For the first inequality, upper-bound \(\int_j^{j+1}dt/t\) by its trapezoid and telescope the harmonic correction from \(j=n\) to infinity. For the second use that \(H_n-\log(n+1/2)\) decreases to \(\gamma\), by \(\log((1+r)/(1-r))>2r\) at \(r=1/(2n+2)\). At \(n=128\) rational logarithm enclosures give \(1.78106<e^\gamma<1.7811\). Therefore \(M_g<4.564748\).

### Enclosing the signed omission integral

OpenAI's first-omission expansion is \(I=8/3-\sum_{m\ge1}L_m\), with all \(L_m\ge0\). We integrate each of \(L_1,\ldots,L_9\) exactly as a rational polynomial in \(\lambda=\log2\). The integral is over \(2\ge x_1\ge\ldots\ge x_m\ge1\) with integrand
\[
 {2\over x_m}\left({A_m^3-(A')^3\over24}
              -{\bf1}_{2\mid m}{A_m-A'\over2}\right)
          \prod_{j=1}^m{1\over x_j},
\]
where \(A_m=x_1+\cdots+x_{m-1}+2x_m\), and \(A'=0,2,A_{m-2}\) for \(m=1,2,m\ge3\), respectively. The implementation expands the degree-three differences and integrates one variable at a time using integration by parts on \(x^k\log^e(2/x)\); exponent \(k=-1\) has primitive \(\log^{e+1}(2/y)/(e+1)\) for the integral from \(y\) to \(2\). This follows Banthia's exact polynomial procedure. Positive denominator log brackets come from the atanh series. The first four polynomials agree with Banthia's displayed closed forms. [OpenAI, omission expansion and factorial majorant](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/reference.tex#L343-L433)

For \(m\ge q=10\) use the source bound
\[
 L_m\le {(m+1)^2\lambda^m\over2m!}
 \left({1\over\lambda^2}+{3/(2\lambda)-1/\lambda^2\over m}\right).
\]
The coefficient of \(1/m\) is positive. Bound the bracket by its value at \(q\); the remaining terms have consecutive ratio at most \(\lambda(q+2)^2/(q+1)^3<1\). The resulting geometric upper bound on all omitted losses is below \(0.000000965\). Exact rational arithmetic gives \(I>0.3593446\). It follows that
\[
 Q>-\tfrac1{100}+{2(0.3593446)\over4.564748}>
 {1843\over12500}.
\]
The final displayed difference is exactly \(23867/7132418750>0\) if its rational endpoints are used.

### Applying the published transfer

Banthia's theorem allows every fixed \(2\kappa<Q\). At \(N=\lfloor z^2/(\log z)^2\rfloor\), the initial survivor coefficient can be chosen arbitrarily close below \(Q\); extending from \(z\) to \(x=z(\log z)^\kappa\) costs at most \((2\kappa+o(1))N\log\log z/(\log z)^2\). A survivor remains for every residue assignment, so \(Y(x)<N\). The corresponding unrestricted bound for \(h(k)\) follows from Banthia's separate large-factor estimate. Take \(2\kappa=1843/12500\), with the positive margin just certified. [Banthia, transfer to the unrestricted modulus](https://github.com/anotb/erdos-687-log-gain/blob/1b78f00d1768d89b44c1c0e077a87b4d5bc76d1e/note.tex) · [Banks–Ford–Tao, progression loss inequality in §2.3](https://doi.org/10.1007/s00222-023-01199-0)

Run `python3 certify_reference.py` for a fully rational, deterministic check of the endpoints and the final comparison. The Python file is self-contained. Independent exact-integer calculations in JavaScript were used to cross-check the stated lower and upper thresholds. This is a certified numerical component in a paper argument, not a Lean-kernel acceptance of the complete \(1843/12500\) transfer.
