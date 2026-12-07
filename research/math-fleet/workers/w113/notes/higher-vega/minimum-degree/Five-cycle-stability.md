# Equality, stability and a common sparse-interval order above one third

Let \(G\) be triangle-free on \(n\ge1\) vertices with \(\delta(G)>n/3\). Put \(c=359977/18000000\). If every \(\lfloor n/2\rfloor\)-vertex set spans more than \(cn^2\) edges, **every maximal triangle-free completion of \(G\) is a proper complete blow-up of the five-cycle**. At the exact upper bound \(n^2/50\), the only graphs are balanced complete five-cycle blow-ups with even part sizes. Both assertions continue to hold at \(\delta(G)\ge n/3\) if \(G\) has \(\mathcal D_2\). Quantitative estimates below give linear bounds in the edge deficit on imbalance and on missing cross-edges.

For the Andrásfai hosts the proof supplies a stronger interval theorem. Given arbitrary real probability weights, it finds one starting point which works simultaneously for every target size. Here \(\rho=2\sum_{ij\in E}w_iw_j\) is the normalized ordered edge density of the weighted host. Real intervals of mass \(q\) beginning at this point have unordered edge mass at most
\[
                    \frac12\bigl(q-(1-\rho)/2\bigr)_+^2 .
\]
In particular \(\beta\le\rho^2/8\). Under the closed degree condition on every host row, all Andrásfai indices \(i\ge3\) satisfy the explicit strict bound \(\beta\le120409/6223392<0.01935\).

## One seam for all prefix sizes

Write \(N=3i-1\). The Andrásfai graph \(A_i\) has cyclic labels \(0,\ldots,N-1\) with positive cyclic edge differences \(i,\ldots,2i-1\). Replace each site by its interval of mass \(w_j\) in cyclic order and periodically lift to the real line. At mass coordinate \(x\) inside site \(j\), let \(R(x)\) be the start of site \(j+i\) on this forward lift and put \(a(x)=R(x)-x\). Endpoints of zero-mass sites have no effect on integrals. The earliest possible later neighbour begins at \(R(x)\). This function is nondecreasing, and \(a\) is periodic with period one.

The mean of \(a\) is \(b=(1-\rho)/2\). Indeed, integrate over ordered forward pairs up to the indicated first neighbour. A pair in distinct nonadjacent sites has exactly one short forward order, and a pair inside a single site also has one. An edge has none. Equivalently, with \(D_j=\sum_{r=0}^{i-1}w_{j+r}\), the integral is \(\sum_j w_j(D_j-w_j/2)\). Choose a starting point \(u\) at a minimum of the periodic primitive of \(a-b\). Then \(\int_u^{u+h}a(x)\,dx\ge bh\) for every \(h\ge0\). Such a point can be chosen at a site boundary since the primitive is concave inside each site.

For \(0\le q\le1\), take the physical interval \([u,u+q]\), splitting its terminal fibre as needed. Count every internal edge in its increasing mass order. A starting coordinate can contribute only when \(R(x)<u+q\); these coordinates form a prefix of length \(h\). Its contribution is at most \(u+q-R(x)\). Hence the total is at most
\[
       qh-h^2/2-\int_u^{u+h}a(x)\,dx
         \le (q-b)h-h^2/2\le (q-b)_+^2/2 .
\]
This proves the common-seam inequality without a minimum-degree hypothesis. It is also valid for every spanning subgraph of the weighted complete host using that host's value of \(\rho\).

For context, Bedenknecht, Mota, Reiher and Schacht proved the sparse-half theorem for arbitrary Andrásfai blow-ups using circular intervals. The density-dependent inequality yields another proof of their \(1/50\) consequence together with Razborov's independence bound. Indeed \(\rho\le\alpha\), since every neighbourhood is independent. For \(\alpha\le2/5\) use \(\rho^2/8\); for \(2/5\le\alpha\le1/2\) use \(\beta\le\alpha(1/2-\alpha)/2\). For \(\alpha\ge1/2\) there is an independent half. Razborov's finite theorem extends to real weights by rational blow-ups and continuity in the range used here.

## A uniform gap away from the five-cycle host

Assume all weighted degrees on \(A_i\) are at least \(1/3\), and \(i\ge3\). Put \(s_j=D_j-1/3\), so \(s\ge0\) and \(\sum_j s_j=1/3\). Three consecutive length-\(i\) windows starting at \(j,j+i,j+2i\) cover the whole cycle and count \(j\) twice. Thus
\[
 w_j=s_j+s_{j+i}+s_{j+2i}.
\]
Conversely this formula from any such \(s\) gives \(D_j=1/3+s_j\), by summing the three disjoint blocks of slack entries and counting \(s_j\) twice. It describes the full degree polytope, including boundary weights. Every independent set lies in a block of \(i\) consecutive sites. To see this, fix one of its sites at zero. Write the extremal offsets to its right and left as \(p,r\le i-1\). If \(p+r\ge i\), then \(i\le p+r\le2i-2\), contradicting independence. As each such block is independent,
\[
       \alpha=1/3+\max_j s_j,\qquad
       \rho=1/3+\sum_j s_j^2+2\sum_j s_j s_{j+i}.
\]
The density identity follows by substituting \(D_{j+i}\) for the degree of \(j\).

If \(\max s_j\ge1/14\), then \(\alpha\ge17/42\) and Razborov's bound gives \(\beta\le17/882\) up to \(\alpha=1/2\), followed by zero. Otherwise maximize the displayed density quadratic on \(0\le s_j\le1/14,\;\sum s_j=1/3\). The step \(i\) is coprime to \(3i-1\) and defines one cycle. Under a transfer between two coordinates the quadratic is convex for non-neighbours in this cycle, and affine for neighbours. A maximum is attained at a vertex of the capped simplex. On the scale of \(1/42\), its nonzero entries are \(3,3,3,3,2\). Since \(N\ge8\), there is a zero, so the positive entries form linear runs. Removing zeros between runs and concatenating them can only increase adjacent products. On five sites the largest sum of squares plus twice the adjacent products is \(106\), attained with the 2 at an end. Thus \(\rho\le1/3+106/42^2=347/882\), giving \(\beta\le(347/882)^2/8=120409/6223392\). This exceeds \(17/882\) and is strictly below \(c\).

Now saturate \(G\). Above \(n/3\) the Brandt–Thomassé theorem gives a proper Andrásfai or Vega completion. The [all-index Vega gap](Above-one-third.md) covers every Vega variant at \(c\). The present bound covers every Andrásfai index \(i\ge3\); index one is bipartite. At the closed endpoint under \(\mathcal D_2\), the [separator classification](endpoint/Extremal-D3-separators.md) adds exactly one exceptional family, with upper bound \(1/64\). Thus every completion under the asserted strict lower bound is a proper \(A_2=C_5\) blow-up. A physical half is rounded to \(\lfloor n/2\rfloor\) without increasing edges by the usual concave two-coordinate transfer, so a lower bound on every discrete half also bounds every fractional half from below.

## Quantitative recovery of the five classes

Suppose every discrete half spans at least \((1/50-\varepsilon)n^2\) edges with \(0\le\varepsilon<23/18000000\). Fix any maximal completion, write its five fibre weights \(w_i\) in cycle order, and let \(d_i=w_{i-1}+w_{i+1}\). Their sum is two, and their maximum is the independence ratio \(\alpha\) of the complete blow-up. In this range \(\alpha\ge2/5\) and \(\alpha<1/2\). Razborov's upper bound for this completion and the assumed lower bound give
\[
 \alpha\le2/5+\eta,\qquad
 \eta=\sqrt{9/400+2\varepsilon}-3/20\le20\varepsilon/3 .
\]
Since \(w_i=1-d_{i-2}-d_{i+2}\), the sum and upper bounds on the five \(d_i\) yield
\[
            1/5-2\eta\le w_i\le1/5+3\eta\quad(0\le i<5).
\]

For each original cycle pair \(i\sim j\), let \(D_{ij}\) denote the number of missing edges between the two fibres divided by \(n^2\). Give the edge the orientation \(i\to j\), take all of fibre \(i\), and all of the unique fibre \(k\) nonadjacent to both \(i,j\). From \(j\) take the fraction \(\lambda_{ij}=(1/2-w_i-w_k)/w_j\). The weight bounds ensure \(0<\lambda_{ij}<1\); in particular
\[
              \lambda_{ij}\ge\lambda_*=\frac{1/10-6\eta}{1/5+3\eta}.
\]
The energy on the original graph is \(w_i(1/2-w_i-w_k)-\lambda_{ij}D_{ij}\). Summing the first terms over the ten orientations gives exactly \(\rho-\sum_iw_i^2\), which is at most \(1/5\). For the last inequality, write \(w=\mathbf1/5+z\). The largest eigenvalue of the five-cycle adjacency on the zero-sum space is \(2\cos(2\pi/5)=(\sqrt5-1)/2<1\), so \(z^\mathsf T(A-I)z\le0\). Comparing with the lower bound on each of these ten physical halves gives
\[
    \sum_{ij\in E(C_5)} D_{ij}\le 5\varepsilon/\lambda_* .
\]
Thus every near-extremal input itself is a spanning subgraph of the displayed complete five-part graph, with the number of missing cross-edges controlled linearly in the deficit.

At equality \(\eta=0\) and all \(D_{ij}=0\). All five fibres have size \(p=n/5\). When \(p\) is odd the floor half formed by two full nonadjacent fibres and \(\lfloor p/2\rfloor\) vertices of a third spans \(p\lfloor p/2\rfloor<n^2/50\) edges. When \(p\) is even, two-coordinate transfers reduce every minimum half to two full fibres and a half-fibre, and the exact optimum is \(p^2/2=n^2/50\). This proves the equality classification.

## Exact finite checks and literature

Run `python3 verify_andrasfai_seam.py`. The independent standard-library replay tests the same seam at six target masses for 798 weightings, including the closed degree parametrisation, and verifies 10,240 five-cycle template identities. The short analytic arguments above establish the all-index and all-real statements.

- [Bedenknecht, Mota, Reiher and Schacht, *On the local density problem for graphs of given odd-girth*](https://www.math.uni-hamburg.de/personen/schacht/2019/Andrasfai.pdf).
- [Razborov, *More about sparse halves in triangle-free graphs*, Theorem 3.6](https://people.cs.uchicago.edu/~razborov/files/halves.pdf).
- [Łuczak, Polcyn and Reiher, *Strong Brandt–Thomassé theorems*](https://arxiv.org/abs/2406.10745).