# Extremal translations on prescribed prime-adic sections

## Statement

Let \(D\) be a set of distinct positive integers. For each \(q\in D\) fix one residue \(a_q\bmod q\). Write \(G=\widehat{\mathbb Z}=\prod_p\mathbb Z_p\), with Haar probability \(\mu\), and put

\[
U=\bigcup_{q\in D}[a_q]_q,\qquad \beta=\mu(U),\qquad H_N=\sum_{n=1}^N\frac1n.
\]

For \(z\in G\), keep the activation threshold at the original modulus and define

\[
B_z=\{n\ge1:\exists q\in D,\ q\le n,\ n\equiv a_q+z\pmod q\},\qquad
F_N(z)=\frac1{H_N}\sum_{\substack{1\le n\le N\\n\in B_z}}\frac1n.
\]

Let \(M_N=\max_G F_N\), \(m_N=\min_G F_N\) and \(\Lambda=\limsup_N M_N\). Each \(F_N\) is locally constant, as only the finitely many moduli up to \(N\) occur.

For each prime \(p\), choose a nonempty set \(A_p\subseteq\mathbb F_p\) and an arbitrary function \(s_p:A_p\to\mathbb Z_p\) satisfying \(s_p(a)\equiv a\pmod p\). Suppose

\[
r_p=p-|A_p|=o(\log p)\qquad(p\to\infty\text{ through the primes}).
\]

Set \(K=\prod_p s_p(A_p)\), with its relative topology in \(G\). This includes the product of the ordinary digits \(0,\ldots,p-1\), the product of the nonzero ordinary digits, and the product of the nonzero Teichmüller representatives. The section and all forbidden digits may be specified in advance.

**Theorem.** For each nonempty relatively open set \(O\subseteq K\),

\[
M_N-\sup_{w\in O}F_N(w)\longrightarrow0,
\qquad
\inf_{w\in O}F_N(w)-m_N\longrightarrow0.
\tag{1}
\]

Consequently a comeager subset of \(K\) consists of translations satisfying

\[
\liminf_{N\to\infty}F_N(w)=\beta,
\qquad
\limsup_{N\to\infty}F_N(w)=\Lambda.
\tag{2}
\]

In particular, if the upper envelope exceeds \(\beta\), every one of the prescribed sections above contains oscillating translations in each of its nonempty relative open sets. For fixed \(D,(a_q)\), existence of logarithmic density at **every** point of any one such section forces uniform convergence to \(\beta\) over all of \(G\).

## The cost of changing coordinates

For a single full class, normalize its translated residue to \(0\le a<q\). Its active points are exactly \(a+kq\), \(k\ge1\). Its normalized harmonic mass through \(N\) is at most \(H_{\lfloor N/q\rfloor}/(qH_N)\le1/q\), also when \(a=0\). Hence if \(z,w\) agree modulo every selected \(q\le N\) outside a set \(\mathcal E\),

\[
|F_N(z)-F_N(w)|\le\sum_{q\in\mathcal E}\frac1q.
\tag{3}
\]

Indeed, points counted only on either specified side belong to the union of the changed classes on that side. Distinctness of moduli and the singleton assumption allow a single charge per modulus. For each positive integer \(d\), a convenient upper bound for the cost of all multiples of \(d\) is

\[
\sum_{\substack{q\in D,\ q\le N\\d\mid q}}\frac1q
\le \frac{H_{\lfloor N/d\rfloor}}d\le\frac{H_N}d,
\tag{4}
\]

where \(H_0=0\).

For an ordinary integer \(b\ge0\), \(B_z+b\subseteq B_{z+b}\), since any modulus active at \(n\) is active at \(n+b\). Translating all points of a set forward by \(b\) reduces its harmonic sum through \(N\) by at most \(H_{\min(b,N)}\). This follows by summing the nonnegative loss of each weight over the full interval. Thus

\[
F_N(z+b)\ge F_N(z)-\frac{H_{\min(b,N)}}{H_N},
\qquad
F_N(z-b)\le F_N(z)+\frac{H_{\min(b,N)}}{H_N}.
\tag{5}
\]

The second inequality is the first applied at \(z-b\).

## Approximating a peak or a trough inside a cylinder

Fix a nonempty relatively open \(O\subseteq K\). Each factor \(s_p(A_p)\) is finite and discrete. Consequently \(O\) contains a basic cylinder that prescribes the exact value \(w_p\in s_p(A_p)\) at each prime of a finite set \(S\). We construct a point inside that cylinder.

Take \(N\) large, \(H=\log N\), and define

\[
\epsilon(H)=\sup_{p>\sqrt H}\frac{1+r_p}{\log p},\qquad
g(H)=\min\{H^{1/4},(\epsilon(H)+H^{-1/2})^{-1/2}\},\qquad
y=H/g(H),\qquad T=H^3.
\]

Then \(g\to\infty\), \(g\epsilon(H)\to0\), \(y\ge H^{3/4}\), and \(\log y\asymp\log H\). In particular \(S\subseteq[1,y]\) eventually. For every \(p\le y\), put \(e_p=\lfloor\log T/\log p\rfloor\), and set \(L=\prod_{p\le y}p^{e_p}\). The elementary prime bound \(\pi(x)\ll x/\log x\) gives

\[
\log L\le\pi(y)\log T\ll y=o(H).
\tag{6}
\]

Choose \(w_p\in s_p(A_p)\) for all \(p\le y\), using the prescribed value at each \(p\in S\). Let \(z\in G\) be arbitrary, and choose \(\sigma=+1\) to approximate its value from below or \(\sigma=-1\) to approximate from above. By the Chinese remainder theorem there is \(0\le b_0<L\) such that

\[
z_p+\sigma b_0\equiv w_p\pmod{p^{e_p}}\qquad(p\le y).
\]

Take \(J=\lceil H^4\rceil\) and \(b_j=b_0+jL\), \(1\le j\le J\). These shifts retain all the congruences just imposed. By (6), \(\log(1+\max_j b_j)=o(H)\), so the cost in (5) is \(o(1)\), uniformly in \(z,\sigma,j\).

For each \(j\) complete the point \(w^{(j)}\) on primes \(p>y\) as follows. Let \(u_p^{(j)}\) be the first digit of \(z_p+\sigma b_j\). If it lies in \(A_p\), use \(w_p^{(j)}=s_p(u_p^{(j)})\). Otherwise choose any value of \(s_p(A_p)\). At the small primes use the already chosen \(w_p\). Then \(w^{(j)}\) belongs to the specified cylinder in \(O\).

A selected modulus where \(w^{(j)}\) differs from \(z+\sigma b_j\) is divisible by at least one of the following integers:

- \(p^{e_p+1}\) with \(p\le y\).
- \(p^2\) with \(p>y\).
- \(p\) with \(y<p\le N\) and \(u_p^{(j)}\notin A_p\).

For a fixed \(p>y\), the step \(\sigma L\bmod p\) is invertible. In the first \(J\) steps any one digit occurs at most \(J/p+1\) times, so the proportion of forbidden outcomes is at most \(r_p/p+r_p/J\), uniformly in \(z\). Using (3) and (4), and then averaging over \(j\), bounds the mean absolute error by

\[
H_N\left(\frac{\pi(y)}{T}
+\sum_{p>y}\frac{1+r_p}{p^2}
+\frac1J\sum_{p\le N}\frac{r_p}{p}\right).
\tag{7}
\]

The first term tends to zero since \(p^{e_p+1}>T\). For the middle term, partial summation of \(\sum_{p\le x}\log p\ll x\) gives \(\sum_{p>y}(\log p)/p^2\ll1/y\). Thus its contribution is \(O(H\epsilon(H)/y)=o(1)\). The same prime estimate gives \(\sum_{p\le N}(\log p)/p\ll\log N\). Since \(r_p=O(\log p)\) after adjusting for finitely many primes, the last contribution is \(O(H^2/J)=o(1)\). In these estimates \(H_N=H+O(1)\).

Some \(j\) therefore satisfies \(|F_N(w^{(j)})-F_N(z+\sigma b_j)|=o(1)\), with a bound independent of \(z\) and the sign. Apply the positive sign at a maximizer and the negative sign at a minimizer. Equation (5) gives both assertions in (1).

## Recovering the limits

For \(k\ge1\), put \(\beta_k=\mu(\bigcup_{q\in D,\ q\le k}[a_q]_q)\). Every finite delayed prefix has logarithmic density \(\beta_k\) uniformly in the translation, by periodicity after activation and the finite number of residue shifts modulo its period. It follows that \(\liminf_N m_N\ge\sup_k\beta_k=\beta\). On the other hand, Haar translation invariance gives

\[
\int_G F_N\,d\mu=H_N^{-1}\sum_{n\le N}\beta_n/n\le\beta.
\]

Thus \(m_N\to\beta\). Given any \(\xi>0\) and threshold \(N_0\), the union over \(N\ge N_0\) of the relatively open events \(F_N>\Lambda-\xi\) is dense in \(K\), by (1) along a maximizing subsequence. Likewise the union of the relatively open events \(F_N<\beta+\xi\) is dense. Baire's theorem on the compact metrizable space \(K\), applied to all \(N_0\) and all positive rational \(\xi\), proves (2). If \(\Lambda=\beta\), the global maximum and minimum bounds give uniform convergence.

## Relation to the existing translation theorem

The previously available *Translation dynamics* note proves Haar-almost-everywhere natural density, the directed inequality (5), and the global Baire dichotomy on \(G\). It obtains density of peak shifts in any **open subset of \(G\)** by a bounded ordinary translation. Each product section \(K\) here has Haar measure zero and empty interior already because its projection to any one \(\mathbb Z_p\) is finite. Results holding almost surely or on a comeager subset of \(G\) alone do not give a point of such a prescribed section. Equations (3), (4), and (7) supply the additional arithmetic comparison. They use the distinct singleton hypothesis, which the global dynamical theorem does not need. [Translation dynamics, especially lines 44–53, 69–96 and 114–133](https://erdosproblems.ai/wiki/research/erdos_25/translation_dynamics)

This gives a reduction of the unrestricted question to testing complete prescribed sections of translations. An estimate forcing \(\Lambda=\beta\) for every original singleton family remains open here.
