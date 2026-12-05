# Local counts at the full covered height, in prescribed residue classes

Let \(Y(u)\) be the largest covered interval in the registered Erdős 687 problem. Let \(K(x)\) be the number of distinct actual gap sizes in the finite unit list for the primorial of prime cutoff \(x\), as in Erdős 854. For fixed \(0\le A<6\) and \(0<c<6-A\), set
\[
 L=\log x,\quad L_2=\log L,\quad u=\lfloor x/2\rfloor,\quad
 H=Y(u),\quad v=cL_2,\quad Q=\prod_{p\le v}p,\quad \theta=\phi(Q)/Q .
\]
For all sufficiently large \(x\), every window \([d,d+V]\subset[1,H]\) of width \(V\gg H/L^A\) and every even residue \(g\bmod Q\) contains
\[
  \gg_{A,c} {V\over Q}\left({L_2\over L}\right)^2
\]
distinct realized gap sizes in that residue class. The constants can also depend on the fixed positive lower constant in the width assumption. In particular
\[
                  K(x)\gg Y(\lfloor x/2\rfloor)(\log\log x/\log x)^2.
\]
One can take, for example, a width \(H/2+O(1)\) and sum over all even residue classes. This bound has no fixed power-saving hypothesis on \(H\). It compares two genuine extremal quantities. Identifying an explicit matching order for \(Y\) remains open here.

### Uniform survivors on each allowable residue class

Fix an actual old covering of \([1,H]\). The published cover lower bound gives \(H\ge x\) eventually. The September 2026 Jacobsthal upper bound gives \(H\ll x^2/L^2\), since only \(\pi(u)\ll x/L\) primes occur. Put \(\ell=\lfloor V/8\rfloor\), \(J=\ell/Q\), and \(z=\sqrt J\log J/4\). Then \(Q=L^{c+o(1)}\), \(\log J,\log z,\log H\asymp L\), and \(v<z<u\) eventually: the last inequality follows from the upper bound on \(H\) and \(Q\to\infty\). Use arms \([1,\ell]\), \([d+2\ell+1,d+3\ell]\). Their ordered differences belong to the requested window.

Let \(U\) be the points missed by the old rows through \(z\). Exactly \(\phi(Q)\) classes \(r\bmod Q\) avoid the old rows through \(v\). In either arm an eligible class comprises \(J+O(1)\) consecutive progression indices. Every prime \(v<p\le z\) forbids one class on these indices, since the step \(Q\) is invertible. Temporarily append one independent uniform forbidden class of indices for every prime \(p\le v\). For *every choice* of these artificial rows, the quantitative survivor theorem of OpenAI applies to any subinterval of \(\lfloor z^2/(\log z)^2\rfloor\sim J/4\) consecutive indices. It yields at least \(c_0 J L_2/L^2\) survivors. Each actual survivor before artificial thinning remains with probability exactly \(\theta\). Averaging shows that in each eligible \(r\) and each arm the real population is at least
\[
                    c_0 J L_2/(L^2\theta).                         \tag{1}
\]

The source theorem is the quantitative survivor estimate with one arbitrary forbidden class for each prime through \(z\). Its displayed \(YV_0/B^2\) is asymptotic to \(e^{-\gamma}Y\log w/(\log z)^2\) with \(w=\log z/(\log\log z)^2\). The argument above invokes the paper at exactly its interval length. The introductory source at the pinned commit has Git blob 9fbc0cb6a34f8b13f6973fe5e281a9f3f55b2dae. [OpenAI, Theorems 1.1 and 1.2, September 2026](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/introduction.tex)

### Keeping the cost of protecting two endpoints within the prime reserve

For an arm site \(a\in U\), define
\[
 C(a)=\sum_{z<p\le u,\ a\in R_p}|U\cap[1,H]\cap R_p|
\]
where \(R_p\) is the old row at \(p\). For an eligible class \(r\), the sum of \(C(a)\) over its arm sites is the sum over \(p>z\) of a global row count times the arm count in \(r\). For \(p\le H^{3/4}\), the global count is \(O(H/(pL))\) by the upper linear sieve on progression indices of length \(\asymp H/p\). The arm row count is \(O(\ell/(QpL\theta))\): the progression has step \(Qp\), so the sieve omits precisely the small primes dividing \(Q\). Its upper Euler product acquires the factor \(1/\theta\). The shortest such interval of indices has length at least \(H^{1/4}/L^{O_{A,c}(1)}\). On both progressions one may sieve up to a sufficiently small fixed power of \(H\) below \(z\) to keep the upper-sieve logarithm comparable to \(L\), and all summed rounding errors negligible. The bounds are uniform in the prescribed residues and in \(p,r\).

Since \(\sum_{p>z}p^{-2}\ll 1/(z\log z)\) by Chebyshev and partial summation, the contribution of this range divided by (1) is \(O(H/(zL^2L_2))\). For \(p>H^{3/4}\) use \((H/p+1)(J/p+1)\) and sum to \(u\). The numerator from this range is at most \(O(J H^{1/4}+(H+J)\log\log x+x)\), so its mean contribution is \(O(H^{1/4}L^{O_{A,c}(1)}+L^{O_{A,c}(1)})\). This is \(o(x/L)\). The first contribution is also \(o(x/L)\), since
\[
 {H\over z L^2L_2}\ll {x\over L_2}\,L^{(A+c)/2-4+o(1)}
\]
and \(A+c<6\). At least half the sites in every eligible class and arm have cost \(o(x/L)\), uniformly. Choose exactly \(N\gg J L_2/(L^2\theta)\) such sites in each eligible class of each arm, using a common \(N\).

Every selected left/right pair can be made the unique two holes of \([1,H]\). Erase and replace all old rows meeting either mark. Sites missed after erasure were originally covered, still avoid all untouched rows through \(z\), and beyond the marks have at most the sum of the two charges. The PNT gives \(\asymp x/L\) distinct new primes in \((u,x]\). Each nonzero repair-to-mark difference is at most \(H=o(u^2)\), so at most one new prime divides it. Cover each repair site with a distinct new prime avoiding both marks. Fill all remaining rows avoiding the marks, which agree in parity. CRT and the seam argument in Comparison.md give a gap in the actual finite list at their distance.

Brunel's prior rich-set lemma develops the full-scale strategy of selecting many cheap sites and realizing small subsets by row deletion. In particular his construction already yields a global distinct-difference bound by fixing one endpoint. We use the quantitative survivor theorem within each small-prime progression and uniform upper bounds for pair multiplicities to count distances by window and class. [Brunel, archived rich-set result](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L9498-L9523)

### Cancellation of the small-prime singular factor

For even \(g\bmod Q\), the eligible pairs of classes \(r,r+g\) number
\[
 \prod_{p\mid Q}(p-\nu_p(g))\asymp Q\theta^2 S_0(g),
 \qquad \nu_p(g)=\begin{cases}1&p\mid g,\\2&p\nmid g,\end{cases}
 \qquad S_0(g)=\prod_{\substack{2<p\le v\\p\mid g}}(1+1/(p-2)).
\]
This follows prime by prime, with a bounded positive twin-prime product for the baseline and a factor two at \(p=2\). Thus at least \(cQ\theta^2S_0(g)N^2\) ordered selected pairs have a difference in this class.

For an individual realized \(h\equiv g\bmod Q\), the pair multiplicity is at most \(C\ell S_0(g) S_{>v}(h)/L^2\), where
\[
 S_{>v}(h)=\prod_{p\mid h,\ p>v}(1+1/(p-2)).
\]
Apply the dimension-two upper sieve on the unrestricted left arm exactly as in DistinctLengths.md, using primes up to \(\min(z,\ell^{1/10})\). Its logarithm is comparable to \(L\). Including extra singular factors above that cutoff only increases the bound. Writing \(\Delta_g\) for the distinct realized differences supplied by the selected pairs, cancel \(S_0(g)\) between the upper and lower counts. Equation (1) gives
\[
          \sum_{h\in\Delta_g}S_{>v}(h)
             \gg {V\over Q}\delta,\qquad \delta=(L_2/L)^2.              \tag{2}
\]

Put \(t=\lceil4L_2\rceil\). The local weights in the positive divisor expansion of \(S_{>v}^t\) are \(b_t(p)=(1+1/(p-2))^t-1\ll_c t/p\) because \(p>cL_2\). Every divisor in the expansion is coprime to \(Q\), hence its count on the progression window is at most \(V/(Qe)+1\). Consequently
\[
 \sum_{\substack{d\le h\le d+V\\h\equiv g\bmod Q}} S_{>v}(h)^t
 \le {V\over Q}\prod_{p>v}(1+b_t(p)/p)+\prod_{v<p\le H}(1+b_t(p))
 \ll_c V/Q .
\]
The first product is bounded by \(\exp(O_c(t/v))\). The second is \(\exp(O_c(t\log\log H))=H^{o(1)}\), negligible against \(V/Q\). Hölder in (2) gives \(|\Delta_g|\gg(V/Q)\delta^{t/(t-1)}\gg(V/Q)\delta\), since \(\log(1/\delta)=O(L_2)\). This proves the assertion uniformly in the residue class and the window.

The gap-count deductions here have independent mathematical review. The new analytic bounds rely on the cited survivor estimate, the standard upper sieves and the PNT. These analytic statements have paper proofs. The Lean components in this directory encode finite portions of the argument; their individual checker status is tracked in the worker state. [Diamond and Halberstam, *A Higher-Dimensional Sieve Method*](https://doi.org/10.1017/CBO9780511542909) · [Ziller, primorial gap sets](https://arxiv.org/abs/2007.01808)
