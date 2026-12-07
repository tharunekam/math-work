# Uniformly nonsaturated shorter sides need only a linear long dimension

For every \(\epsilon>0\) there is a finite constant \(C_\epsilon\) such that the original physical matching transform is zero-free everywhere on \(|u|<1\), \(u=kz/(mn)\), for every rectangular board with
\[
                     m\ge n\ge(1+\epsilon)k,\qquad m\ge C_\epsilon k .
\]
The dimensions may be transposed. This is a single linear threshold with no upper bound on \(n/k\) and no required difference between the side lengths. The proof extends the [balanced-board saddle](BALANCED_LINEAR_FULL_DISK.md) to boards whose two dimensions can be arbitrarily close without being equal.

Write \(\beta=(n-k)/n,\ \tau=k/m,\ \Delta=1-\beta-\tau\ge0\). By [the separated-side theorem](UNBOUNDED_SHORT_SIDE_ASPECT.md), \(m\ge C'_\epsilon n\) is already sufficient. In the other region
\[
                   0\le\Delta\le C'_\epsilon\tau,\qquad 1-\beta\le(1+C'_\epsilon)\tau.
\]
Restrict \(\tau\) to be sufficiently small depending on \(\epsilon\), so that \(\beta\ge3/4\). Constants in the remainder can depend on \(\epsilon\); the bounds on \(\tau\) and the fixed cap \(\delta_*>0\) are chosen independently of \(k\). We prove nonvanishing on \(|1-u|\le\delta_*\), \(|u|<1\). The [complemented interval theorem](COMPLEMENTED_CLUSTER_DISK.md) covers the rest at a further fixed linear threshold.

## The complex conditional kernel with a variable V rate

Put \(\delta=1-u,\ t=k\delta/(\beta-\delta),\ h=\beta-\delta=\beta k/(k+t)\). After the [physical normalization and division of rates by \(n/k\)](UNIFORM_POLYLOG_FULL_DISK.md), U has rates \(k\delta+h e\), V has constant tilted rate \(u-\tau\), each V survivor at a U event receives factor \(q=(u-\tau)/u\), and the continuous killing is \((\tau/n)e d_{\rm alive}\). Divide these rates by \(h\). U now has rates \(t+e\), V has rate
\[
  \chi=1+g,\quad g=g_0(1+t/k),\quad g_0=\Delta/\beta,\qquad
  \alpha=\alpha_0(1+t/k),\quad \alpha_0=\tau(1-\beta)/\beta.
\]
The continuous exponent is \(-\alpha\int e d_{\rm alive}/k\). Also \(d=1-q=\tau/u=\tau[1+O(|t|/k)]\), \(|q|\le1-c\tau\), \(0\le g_0\le C_\epsilon\tau\), \(\alpha_0\le C_\epsilon\tau^2\). These bounds hold uniformly for \(|t|/k\) below a sufficiently small constant. In particular all the introduced scalar denominators are nonzero.

The same gamma and exponential spacings as in the balanced proof give \(x\sim\mathrm{Beta}(t,k)\), one U endpoint fixed at \(y=\log(1/x)\), and \(k-1\) independent uniform coordinates on \([x,1]\) for the other labels, initially for real \(t>0\). The exact bridge transform \(R_k=F/(H_0 z_0^k)\), \(z_0=1/q\), obeys \(\mathrm B(t,k)R_k=\int_0^\infty e^{-t y}G(y,t)dy\), with the same mark/continuous weight and V now at rate \(\chi\).

Use the [complex-contour pair expansion](BALANCED_HOLOMORPHIC_CUTOFF.md) in \(|\arg y|<\pi/3\). Its V density is now \(\chi y e^{-\chi y r}dr\). With \(Y=\Re y,\ R=|y|\), we have \(\Re(g y)\ge c g_0R\), also when \(g_0=0\). Its total variation and the needed local first moments are bounded. Define entire functions of \(y\) by \(B_g(y)=(1-e^{-g y})/g\), interpreted as \(y\) at \(g=0\). The new ordinary one-body factor times \(1-e^{-y}\) is \(1-e^{-y}[1+d B_g(y)]\); the distinguished one is \(1-d e^{-\chi y}\). This follows by averaging \(e^{-\chi U}\) over an ordinary U, giving \(e^{-y}B_g(y)/(1-e^{-y})\). Both single-label factors used to normalize the measures are within \(C\tau\) of one; for \(\Re y>0\) in this sector use \(|B_g(y)|\le C R\).

The directed retained-edge calculation of the pair expansion now includes the factor \(\int_0^1e^{-s\Re(g y)}ds\le C/(1+g_0R)\). In detail it is at most
\[
 \frac{C R^3 e^{-Y}}{(1-e^{-Y})(\Re(\chi y))^2}
                 \int_0^1 e^{-s\Re(g y)}ds
   \le C\left(1+\frac{R}{1+g_0R}\right)e^{-Y}.
\]
The endpoint U contributes at most \(C e^{-Y}\). All other tree edges still charge just the first moment at each child. Stability holds since \(\Re(\alpha y)\ge0\). Thus for \(Y\) sufficiently large the complete conditional partition is \(G=\exp[-k e^{-y}D(y)]\) with
\[
 \begin{split}
 H_R&=R/(1+g_0R),\\
 D(y)&=(1-1/k)[1+d B_g(y)]+d e^{-g y}/k\\
 &\hspace{7mm}+O_\epsilon\big(\tau^2(1+H_R)+(1+\tau H_R)^2 e^{-Y}\big).     \tag{1}
 \end{split}
\]
On the positive real \(y\)-axis the V measure for complex \(t\) need not be positive. Its total absolute density over all \(k\) labels relative to \(k\) independent real V variables of rate \(\Re\chi\) is at most
\((|\chi|/\Re\chi)^k\le\exp[C k g_0^2(|t|/k)^2]\). Therefore on that axis
\[
        |G|\le (1-e^{-y})^{k-1}\exp[C g_0^2 |t|^2/k].                       \tag{2}
\]
This replacement of the balanced real-axis inequality is sufficient even for unbounded \(|t|\).

## The saddle estimates remain uniform as the side difference vanishes

On the smaller sector \(|\arg y|\le0.95\), \(B_g(y)\) has modulus comparable to \(H_R\) and real part at least \(c H_R\), for the specified small \(|t|/k\). For small \(|g y|\) use \(B_g(y)=y(1+O(|g y|))\); for larger \(|g y|\) use \(\Re(1-e^{-g y})\ge1-e^{-c|g y|}\) and the small argument of \(g\). One can first do the bound for \(|g y|\ge c_1\) with fixed small \(c_1\), then decrease the bound on \(|\arg g|\). When \(\Im y\) is bounded, \(|\arg B_g(y)|=O(|t|/k+1/Y)\): for \(z=g y\) use \(|\Im(1-e^{-z})|/(1-e^{-\Re z})\le |\Im z|/(\Re z)\). The statements hold by continuity at \(g=0\).

It follows from (1) and the same sector Cauchy disks of radius \(cY\) that \(D,U=D-D'\) have positive real parts and moduli comparable to \(1+\tau H_R\); also \(|D^{(j)}|\le C_j(1+\tau H_R)/Y^j,\ 1\le j\le3\), for all sufficiently large \(Y\). For bounded imaginary part the arguments of \(D,U\) are as small as required by first decreasing \(\tau,|t|/k\) and then increasing \(Y\). The function \(H_R\) is increasing, \(H_{R/2}\ge H_R/2\), and \(H_{R+x}/H_R\le1+x/R\).

Consequently the proof of the nonlocal saddle in [the balanced theorem](BALANCED_LINEAR_FULL_DISK.md) applies with the following explicit choices. Here \(u=[k+(1-\beta)t]/(k+t)\), so the physical disk gives \(\Re t>-(2-\beta)|t|^2/(2k)\) and the same angular bound. With \(L=\log(k/|t|)\), construct \(y_*=L-i\arg t+\log U(y_*)\) by contraction about \(L+\log(1+\tau H_L)-i\arg t\). The three comparability properties of \(H_R\) give the same bounded initial discrepancy, the outgoing ratio bound \(C(1+x/Y)\), and the incoming horizontal lower bound \(c\) for \(\Re[D(y)/U(y_*)]\) on \(Y/2\le\Re y\le Y\). The bounded-displacement reference-phase error still vanishes through first order and costs \(C|t||h|^2/Y\). All two-ray and Gaussian estimates therefore hold unchanged. In evaluating the initial real segment by (2), its extra exponent costs at most \(C|t|\) since \(g_0\) is bounded and \(|t|/k\) is small. This is absorbed by the original bound \(-ck e^{-Y/2}\). Holomorphic deformation is allowed on the same fixed ray of argument \(-\pi/4\) using the preceding continuation of \(G\). Thus the saddle integral has a nonzero leading term with relative error \(O_\epsilon(|t|^{-1/2})\). This proves the fixed cap for \(|t|\) above a sufficiently large fixed \(T_0\).

## The bounded-\(t\) transition between positive and zero side difference

It remains to prove eventual nonvanishing uniformly for \(|t|\le T_0\) in the physical cap, by contradiction and subsequences. If a sequence with \(k\to\infty\) has a positive limit of \(g_0\), then \(\tau\) is bounded below by the near-balance restriction. Also \(1-\beta=\tau+\Delta\) is bounded away from zero and \(\beta\ge3/4\); the positive side-gap \(1-n/m=\Delta/(1-\beta)\) is bounded below. The [positive-gap immigration profile](IMMIGRATION_FIRST_POLE_LIMIT.md) thus applies uniformly with its parameter \(n\delta\) bounded and \(\Re(n\delta)>0\). It excludes a zero on such a sequence.

It suffices to consider \(g_0\to0\); pass to a further subsequence with \(\tau\) converging. Put \(L=\log k,\ b_0(v)=(1-e^{-g_0 v})/g_0\) (or \(v\) if \(g_0=0\)), and
\[
                   P=1+(\tau+\alpha_0)b_0(L),\qquad x=s/(kP).
\]
At fixed real \(s>0\), \(T=\log(1/x)=L+\log P-\log s\). In conditional estimates one may replace the complex V law by the real rate \(\chi_0=1+g_0\) at error \(o(1)\) for bounded observables: the squared joint likelihood norm is
\([|\chi|^2/(\chi_0(2\Re\chi-\chi_0))]^k\le\exp(C/k)\), and its mean is one. The marks and the killing factor have modulus at most one. The exact one-label marking probabilities under this real law are \(x b_0(T)/(1-x)\) and \(x^{1+g_0}\) at the distinguished endpoint.

If \(\lim\tau>0\) then \(b_0(L)\to\infty,\ P\to\infty\) and \(kx\to0\). The empirical-loss estimate of the compact balanced proof remains \(O(\sqrt{kx}+xT/(1-x))=o(1)\) in mean absolute error after replacing \(e^{-y}\) by \(e^{-(1+g_0)y}\), which only improves the fluctuation bounds. The deterministic loss is \(kx[b_0(T)+O(1)]/(1-x)\), since \(\int_0^T p(y)dy=O(1)\) at \(p(y)=x(e^y-1)/(1-x)\) and the other endpoint correction is bounded. As \(|b_0(T)-b_0(L)|\le |\log(P/s)|\), the binomial mark and the continuous exponential together tend to \(e^{-s}\), since \(q=1-\tau+O(1/k)\), \(\alpha=\alpha_0+O(1/k)\). The beta cutoff tends to one.

If \(\tau\to0\), omit the continuous loss at an \(o(1)\) cost: its mean weighted by \(|\alpha|\) is at most \(C_\epsilon\tau^2 kx b_0(T)/(1-x)=o(1)\). In this case the logarithm of the binomial mark times \((1-x)^{k-1}\) is \(-s[1+\tau b_0(T)]/P+o(1)=-s+o(1)\), using \(\alpha_0/\tau\to0\), \(\tau\log P/P=o(1)\), and the vanishing single-label Taylor remainders. In either case the conditional integrand including the cutoff converges to \(e^{-s}\).

For the Mellin domination use the real absolute comparison V rate \(\Re\chi=1+\Re g\); its joint factor is at most \(\exp(C/k)\). In the small-\(s\) subtraction use that the original complex V mass integrates to one; bound the difference of its marked exponential from one by integrating \(|1-q|N+|\alpha|J_k\) against the absolute measure. The means are at most \(C kx[1+b_0(T)]/(1-x)\): here \(b_{\Re g}(T)\le C b_0(T)\) since \(\Re g/g_0=1+O(1/k)\). Including the beta cutoff yields \(C s(1+|\log s|)\) at \(s\le1\). At \(1\le s\le\sqrt k\), the absolute mark and beta cutoff give \(C\exp[-c kx(1+\tau b_0(T))]\le C e^{-c' s}\); use \(T\ge L/2,\ b_0(L/2)\ge b_0(L)/2\). At larger \(s\) use \(P\le C\log k\) and the beta cutoff alone. The regularized Mellin formula with this \(P\) now yields \(P^t R_k(t)\to1\) along the sequence, by dominated convergence. It applies on bounded \(t\) with \(\Re t\ge-1/4\), including the physical parameters at large \(k\). Hence this sequence cannot have zeros either. Compactness exhausts all possible bounded-\(t\) sequences.

This proves the cap eventually and uniformly. Choose the long-side constant to handle the separated aspect case, the complement of the cap, and the bounds on \(\tau\) above. Increase it to cover the finitely many remaining ranks by the established uniform quadratic theorem. This proves the assertion.
