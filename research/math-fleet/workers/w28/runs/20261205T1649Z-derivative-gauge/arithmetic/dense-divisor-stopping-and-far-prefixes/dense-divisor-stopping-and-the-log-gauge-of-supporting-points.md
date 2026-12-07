# A log-gauge bound at all lower supporting points, via the final exceptional prime block

Let \(R=\prod_p(1-1/p)^{B_p}\) with independent ordinary Bernoulli probabilities \(1/p\), let \(\mu\) be its law, and write \(R_v=\varphi(v)/v\). Let \(\mathcal S\subset(0,1)\) consist of points satisfying the following two inequalities with positive constants depending on \(x\):
\[
 R_v>x\ \Longrightarrow\ R_v-x\ge c_x/[v\log^2(2v)]
       \quad(v\ {\rm squarefree}),\qquad
 \mu((x+h,x+2h))\ge c'_x h\quad(0<h<h_x).                             \tag{1}
\]
Every interior local minimum of \(F(z)-dz\), \(d>0\), for the Euler CDF \(F\), and every hypothetical finite positive ordinary derivative point satisfy (1) by the separation and translated-window estimates pinned in 58765911af660744398870851018cde63d817bab and c33108fae473d2adbbe175281f9006035230089f.

Each uniform class in (1), with \(x\) bounded away from zero, occupies only \(O(H/\log H)\) mesh cells of length \(1/H\), for all sufficiently large real \(H\). Consequently \(\mathcal S\) is sigma-finite for Hausdorff gauge \(g(r)=r\log(1/r)\) and null for every gauge \(o(g(r))\). This statement applies to the whole set of possible derivative points. It does not imply emptiness.

## A uniform count and the exact stopped law

Fix \(\theta(v)=C v(1+\log v)^4\) with a fixed sufficiently large \(C\ge4\). In \(\mathcal B_\theta\), the distinct increasing prime factors of an integer satisfy \(p_i\le\theta(\prod_{j<i}p_j^{e_j})\), using their entire exponents. We use, uniformly in integers \(d\ge2\) and real \(z\ge2\),
\[
       \#\{u\le z:du\in\mathcal B_\theta\}
                  \ll_C z\log(2d)/\log(2z).                            \tag{2}
\]
A. Weingartner, *Uniform distribution of \(\alpha n\) modulo one for a family of integer sequences*, Uniform Distribution Theory 18 (2023), no. 2, Lemma 4.1, p. 24, DOI 10.2478/udt-2023-0011, gives \(B(X)\ll X/\log X\) and \(B_d(X)\ll B(X)\log(2d)/d\) for every \(X,d\ge2\); apply these at \(X=dz\). Here \(B_d(X)\) counts multiples of \(d\) in the fixed family. The paper's hypothesis (3) holds with \(\eta=1/2\): \(\theta(n)\le\theta(mn)\ll_C m^5\theta(n)\) and \(\max(2,n)^{1/2}\le\theta(n)\ll_C n\exp(\sqrt{\log n})\), absorbing small \(n\) into constants.

Reveal all ordinary bits through \(b\ge2\) and let \(v_0\) be their squarefree product. Starting from \(v_0\), append the following selected primes, in increasing order, while each next prime \(p\le\theta(v_0 u)\), where \(u\) is the product already appended. Stop on the first failure and denote the product of the appended factors by \(D\). Write \(\mathcal C(v_0,b)\) for the admissible finite continuation products (all their prime factors exceed \(b\)). For a power of two \(d\) with \(\max(2,v_0)\le d\le2\max(2,v_0)\), each such \(u\) satisfies \(du\in\mathcal B_\theta\), since 2 can start the augmented product and \(\theta(dw)\ge\theta(v_0w)\) after each earlier odd prefix \(w\). Thus (2) bounds their count by \(O_C(z\log(2v_0)/\log(2z))\).

For finite \(D=u\) the selected primes in \((b,\max(b,\theta(v_0u))]\) must be exactly the divisors of \(u\). This condition is also sufficient for an admissible \(u\); the next selected prime almost surely exists. With \(V(y)=\prod_{p\le y}(1-1/p)\), the conditional stop probability therefore equals
\[
       \frac{V(\max(b,\theta(v_0u)))}{V(b)\varphi(u)}.                 \tag{3}
\]
For completeness there are almost surely no infinite admissible continuations, for every fixed seed and cutoff. To see this on \(R\ge a>0\), let \(Z\to\infty\). The first continuation \(u>Z\) in an infinite chain satisfies \(u\le Z\theta(v_0Z)<Z^3\) eventually. Except with probability \(o(1)\), there are at most \(K\log\log Z\) ordinary primes selected in \((b,Z^3]\), by Chernoff for large fixed \(K\). Hence \(P^+(u)\ge Z^{1/(K\log\log Z)}\). The initial-continuation probability of any such \(u\) is \(V(P^+(u))/(V(b)\varphi(u))\). On \(R\ge a\), \(R_u\ge a\), so \(1/\varphi(u)\le1/(au)\). The sum of \(1/u\) over admissible \(Z<u\le Z^3\) is \(O_C(\log(2v_0))\) by (2) and partial summation. Mertens gives crossing probability \(O_{a,b,C,v_0}(\log\log Z/\log Z)+o(1)\). As \(R>0\) almost surely, taking \(a\downarrow0\) proves the assertion.

Consequently, uniformly over revealed prefixes, for \(L=\log H\) sufficiently large,
\[
 \Pr(v_0D>\sqrt H,\ R\ge a\mid B_p,\ p\le b)
            \ll_{C,a}\frac{\log(2b)\log(2v_0)}{L}.                    \tag{4}
\]
For \(v_0>H^{1/4}\) this is the trivial bound. Otherwise success requires \(D>H^{1/4}\), and \(R_D\ge a\). Use (3), \(1/V(b)\ll\log(2b)\), \(V(\max(b,\theta(v_0u)))\ll1/\log(2u)\), and (2). The sum of \(1/[u\log(2u)]\) over admissible \(u>H^{1/4}\) is \(O_C(\log(2v_0)/L)\) by integration of \(ds/(s\log^2s)\).

## A localized exceptional event independent of the centre

Partition primes into \([2^j,2^{j+1})\), \(j\ge1\), and write \(C_j\) for the ordinary mark count in block \(j\). Flag block \(j\) if \(C_j>j^2\). Since its mean is \(O(1/j)\), Chernoff gives \(\Pr(C_j>j^2)\ll\exp(-c j^2\log(j+1))\) for large \(j\). There are almost surely finitely many flags. If \(j\) is the last one, take \(b=2^{j+1}\); take \(b=2\) when there are no flags. Beyond \(b\), every reciprocal tail starting at a prime \(p>b\) is at most \(C_1(1+\log p)^2/p\), by summing the ensuing dyadic block counts against \(2^{-i}\).

At a fine hit \(x+h<R<x+2h\), every selected prefix \(v\le\sqrt H\) has \(R_v>x\) and current gap at least \(c_x/[v\log^2(2v)]>4h\) for large \(H\). Thus the remaining ratio decrement is at least half the current gap. For its next prime \(p>b\), that decrement is at most the reciprocal tail starting at \(p\). It follows that \(p/(1+\log p)^2\ll v(1+\log v)^2\), whence \(p\le C v(1+\log v)^4\): substitute a sufficiently large constant times the latter quantity into the eventually increasing function \(t/(1+\log t)^2\). This is the fixed rule in (2), with \(C\) uniform when \(c_x\) has a class-wide lower bound. There are infinitely many selected primes almost surely, so the continuation from \(v_0\) is allowed until \(v_0D>\sqrt H\). If \(v_0\) already exceeds the threshold, this conclusion is immediate.

Fix a class with uniform lower bounds for \(x\ge a>0,\ c_x,c'_x,h_x\). For \(b=2\), use the event in (4). For each \(j\ge1\), use the intersection of the flag in block \(j\) and the successful stopped continuation in (4) at \(b=2^{j+1}\). Their union is an event independent of \(x\) containing every fine hit at every point in the class, up to a common null event. The last-flag property was used only for this deterministic inclusion. For the probability upper bound, we retain just the one flag, which is measurable in the prefix through \(b\); the future bits in (4) have their independent ordinary law. By Chebyshev's primorial bound every prefix through \(b\) has \(\log(2v_0)\ll b\). Hence the numerator in the sum of (4) is bounded by an absolute constant times
\[
        1+\sum_{j\ge1}(j+1)2^{j+1}\Pr(C_j>j^2)<\infty .
\]
Thus this one event has total probability \(O_{a,C}(1/L)\), while by (1) it carries \(\gg h\) of the Euler measure in each translated fine window. Taking one point per occupied \(h\)-cell gives windows of bounded overlap, and proves \(O(H/L)\) occupancy. Each uniform class therefore has finite Hausdorff \(g\)-measure; the countable union gives the stated sigma-finiteness. A null conclusion holds for every gauge \(o(g)\). No cofinal hypothesis appears in this proof.

The finite companion replay is check-stopped-prefix-and-far-window.cjs. Its exact integer outputs are pinned in stopped-prefix-and-far-window-receipt.json.
