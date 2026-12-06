# How many disjoint prime sets can each cover a linear interval?

Fix \(c_0>0\). Suppose \(S_1,\ldots,S_m\) are pairwise disjoint sets of primes up to \(x\). For each \(i\), allow arbitrary residues at its primes and an independently chosen interval of length at least \(c_0x\). If all \(m\) intervals are covered, then
\[
 m=O_{c_0}(1+\log^* x). \tag{1}
\]
Here \(\log^* x\) counts the iterated natural logarithms required to reach a fixed absolute threshold. A support shared by at most \(b\) sets, for fixed \(b\), satisfies the analogous bound \(O_{c_0,b}(1+\log^*x)\). The proof uses the same published interval-sieve inputs as [the dense-band estimate](LinearScaleSupport.md) and a separate argument about disjoint prime stocks. The packing statement concerns actual subcovers. It gives no asymptotic formula for the length of the longest unrestricted single cover.

## A bound on the effect of small primes

Write \(y=\lfloor c_0x\rfloor\), \(L=\log y\) and \(w=y^a\), with a sufficiently small *fixed* \(a>0\) chosen below. For \(2\leq u\leq w\), write \(V_i(u)=\prod_{p\leq u,\,p\in S_i}(1-1/p)\). Put
\[
 E_i=\frac{1}{\log w}\int_{\log 2}^{\log w}
                \frac{V_i(e^h)}{V_i(w)}\,dh.
\]
Except for \(O(1+\log^*x)\) of the sets, \(E_i\) is bounded by an absolute constant, independent of \(a\). To see this, substitute \(t=\log((\log w)/h)\). For \(0\leq t\leq T=\log((\log w)/\log 2)\), set
\[
 r_i(t)=\log\frac{V_i(\exp(e^{-t}\log w))}{V_i(w)} .
\]
Then \(E_i=\int_0^T e^{-t+r_i(t)}dt\). Disjointness and Mertens's ordinary prime product estimate imply
\[
 \sum_i r_i(t)\leq t+C,\qquad
 r_i(t)-r_i(s)\leq t-s+C\quad (0\leq s\leq t\leq T).
\]
The absolute constant \(C\) accommodates the ends of prime intervals, including the last interval at 2.

Take a sufficiently large absolute \(t_0\), then \(t_{j+1}=\exp(t_j/4)\). At \(t_j\leq T\) there is at most one \(i\) with \(r_i(t_j)>3t_j/5\). Outside this one index, throughout \([t_j,\min(t_{j+1},T)]\) the integrand for \(E_i\) is at most \(e^{C-2t_j/5}\). Its integral there is at most \(e^{C-3t_j/20}\). These errors sum to an absolute constant. Up to \(t_0\) the integrand is at most \(e^C\). Thus any index that is never selected has \(E_i\leq C_0\) for an absolute \(C_0\). Each stage selects at most one index, and there are \(O(1+\log^* T)\) stages. For instance \(t_{j+2}\geq\exp(t_j)\) once \(t_0\) is large. If each prime belongs to at most \(b\) supports, the first estimate becomes \(b(t+C)\), so every stage selects \(O(b)\) indices, with the same bound for every unselected integrand.

## Covering forces a fixed reciprocal mass on large primes

Set \(\kappa=1/4\) and keep all primes of \(S_i\) up to \(w\). Above \(w\), keep active primes in each dyadic band subject to a budget of \(\kappa\) of the available prime harmonic mass. This gives the same absolute local product condition as in the dense-band argument. Write \(V\) for the product over kept primes up to \(y\).

First choose a sufficiently small fixed \(\epsilon>0\), then a fixed large small-sieve parameter \(u_0\), and finally a sufficiently small \(a>0\). They are uniform in the normal indices \(E_i\leq C_0\). Sieve the two disjoint kept stocks \(p\leq w\) and \(w<p\leq y^{1-\epsilon}\) at levels \(D_0=w^{u_0}\) and \(D_1=y/(D_0L^3)\). The quantitative fundamental lemma makes the first upper and lower coefficients \(1+O(u_0^{-u_0/2})\). Taking \(u_0a<\epsilon/4\), the half-dimensional lower coefficient for the second stock is at least \(c\sqrt\epsilon\), and its upper coefficient is bounded. The vector lower weight and CRT error \(O(D_0D_1)\) leave at least \(c'\sqrt\epsilon\,yV\) sites. [Friedlander–Iwaniec, Appendix B](https://doi.org/10.1007/s11511-009-0033-z) · [Kurlberg–Lester–Rosenzweig, Theorem 2.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3CCB969E058792C1803466AE0EF29136/S2050509423000336a.pdf)

As in the dense-band estimate, debit every active \(q>y^{1-\epsilon}\). In dyadic groups \(H\leq y/q<2H\) with \(w^4\leq H\leq y^\epsilon\), the cost normalized by \(yV\) is at most \(C\epsilon^{1-\kappa}\), below \(c'\sqrt\epsilon/4\) for our choice of \(\epsilon\). For \(H<w^4\), the upper sieve through \(H^{1/4}\) gives, with an absolute constant,
\[
 \frac{\text{short-row cost}}{yV}
 \ll \frac{a^{-\kappa}}{L}
       \sum_{j\leq4\log w/\log2}
       \frac{V_i(\max(2,2^{j/4}))}{V_i(w)}
 \ll a^{1-\kappa}(1+E_i).
\]
The first bound uses the absolute outer product ratio \(V_i(w)/V\ll a^{-\kappa}\). In the second, the function \(V_i(e^h)\) is nonincreasing. Comparing its left-endpoint sum with its integral costs \(O(1/V_i(w))=O(\log w)\), by the ordinary Mertens bound. Bounded \(H\) is covered by the same error. Also \(V\gg a^{-(1-\kappa)}/L\), so primes \(y<q\leq x\), if present, cost \(O_{c_0}(a^{1-\kappa}yV)\). For \(E_i\leq C_0\), choose \(a\) so both short costs use less than \(c'\sqrt\epsilon\,yV/4\).

Consequently a fixed positive multiple of \(yV\) sites must be hit by omitted \(q\) with \(w<q\leq y^{1-\epsilon}\). Each such progression contains \(H=y/q\geq y^\epsilon\) indices; the kept sieve through \(H^{1/4}>w\) bounds its contribution by \(O_\epsilon(HV)\). It follows that
\[
 \sum_{\substack{w<q\leq x\\q\in S_i}}\frac1q \geq c_1>0
\]
for every normal index. The full harmonic mass on this interval is \(\log(1/a)+O_{c_0}(1)\). It can be spent at most once under disjointness, so only \(O_{c_0}(1)\) normal indices occur. With multiplicity bound \(b\) it can be spent at most \(b\) times. Adding the exceptional indices proves (1).

The dependence on iterated logarithms comes from the changes of dominant small-prime stock. Bounding their number by an absolute constant or constructing matching examples would require further work. All finite intervals may be translated independently in the argument.
