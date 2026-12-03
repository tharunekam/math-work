# Five possible exponent and order patterns for an unbounded family

**Theorem.** In an infinite family of distinct three-prime solutions with Euler exponent nine, after selecting a subsequence of fixed order and ordinary exponents, the following are the only possible choices. The ordinary bases are labelled \(p<r\).

| Order | Ordinary exponents \((a,b)\) that can occur in an unbounded family |
|---|---|
| \(p<q<r\) | \((4,2),(6,2)\) |
| \(q<p<r\) | \((2,2),(4,2),(4,4)\) |

Each other order and exponent pair gives an effectively finite set. This statement does not eliminate finite exceptions or establish that any of the five displayed patterns occurs. The test uses polygon intersections in two real variables. It never enumerates candidates \(n\).

## Passing to logarithmic prime sizes

The [exponent-nine reductions](exponent-nine-reductions.md) give those two orders, \(a,b\in\{2,4,\ldots,16\}\), \(a\ge4\) in the first order, and strict negativity of every pair coefficient \(N(x+y-1)-xy\). Here \(N=k+1\).

For fixed \(q\), there are only finitely many \(k,p,r,a,b\). To see the bounds, let \(A=N(q-1)\), \(B=kq\), and \(h=q-N\). Saturating the Euler factor gives \(B\sigma(M)/M>A\). It follows that \(\Delta=Bpr-A(p-1)(r-1)>0\) since the ordinary factors are strictly less than their infinite sums. The pair condition \(\ell=hp-A>0\) is the negative of the \(p,q\) pair coefficient. Thus

\[
 0<\Delta=A(p-1)-\ell r
 \quad\Longrightarrow\quad
 r<A(p-1),\qquad p<2A/h.
\]

For the last inequality use \(p<r\) to get \(\ell<A\). Also \(k<q\). In an infinite set of solutions we may therefore fix \(a,b\) and the order along a subsequence with \(q\to\infty\). Set \(x=\log_q p,\ y=\log_q r\), taking a convergent subsequence of these bounded coordinates. Put \(t=\min(x,1)\) for their limit. The actual exponent \(\log_q k\) is at most \(\min(\log_q p,1)\), so substituting \(t\) as an upper bound preserves all necessary inequalities below.

The limiting domain has \(0\le x\le2,\ y\ge x,\ y\ge1,\ y\le1+t+x\); the last inequality follows from \(r<A(p-1)<(4/3)kqp\). Use \(0\le x\le1,\ t=x\) in the middle-prime order and \(x\ge1,\ t=1\) in the smallest-prime order.

## The necessary inequalities

Write \(u=(x,y,1),\ c=(a,b,9),\ U=\sum_i c_i u_i\). The component identity \(s_i^{c_i}<2N(n/s_i^{c_i})\), proved in the ordinary-exponent argument, gives \(2c_i u_i\le t+U\) at each base.

Choose one of the three states omitted, saturated, or exact for each of the three primes. An omitted slot contributes representative 1, denominator 1 and local error \(O(1/s_i)\). A saturated slot contributes \(s_i/(s_i-1)\), denominator \(s_i-1\), and local error \(O(s_i^{-(c_i+1)})\). An exact slot contributes its actual finite abundancy, denominator \(s_i^{c_i}\), and zero error.

Let \(D_{\log}\) be the sum of \(u_i\) for saturated slots plus \(c_i u_i\) for exact slots. For a fixed profile the rational product \(L\) differs from \(T=N/k\):

* If a slot is saturated, its negative 2-adic valuation cancels at least as much as the exact Euler slot could contribute, so \(v_2(L)\le0<v_2(T)\).
* With no saturated slot \(L=\sigma(H)/H\), where \(H\) is a product of exact prime powers, possibly 1. Equality would force \(k\mid H\), impossible since all prime factors of \(H\) exceed \(k\).

The rational gap is therefore at least \(1/(k\,q^{D_{\log}})\) using the actual, unrounded \(\log_q s_i\) in the denominator bound. The difference of the exact abundancy and \(T\) is less than \(1/n\). The product error created by one local replacement is at most \(2/s_i\) for an omitted slot or \(2/s_i^{c_i+1}\) for a saturated one, since the other two local factors are at most \(5/4\) and \(s_i/(s_i-1)\le5/4\). Define the finite set

\[
 \mathcal E=\{U\}\cup\{u_i : i\text{ omitted}\}
                  \cup\{(c_i+1)u_i : i\text{ saturated}\}.
\]

Summing the four possible errors and taking logarithms gives, in the limit,

\[
                \min\mathcal E\le t+D_{\log}.                 \tag{1}
\]

All 27 profiles obey (1). Before taking limits each comparison loses at most \(\log_q 7\), since the sum of error coefficients is at most \(1+3\cdot2=7\).

## Checking the finite list of systems

For fixed exponents and base order, \(U,D_{\log},t\) and each member of \(\mathcal E\) are affine forms in \(x,y\) with integer coefficients. Condition (1) is a disjunction of closed half-planes. Intersecting the 27 disjunctions with the domain and component conditions gives a finite union of closed bounded polygons, possibly segments or points. Each nonempty member has a vertex at the intersection of two nonparallel boundary lines. The [exact certificate](exponent_patterns.py) enumerates these intersections using signed integer determinants and tests the inequalities with the positive common denominator cleared. There are 64 exponent pairs in each order before using the known exclusion \(a=2\) in the middle-prime order.

The nonempty systems are exactly the five listed above. For example the test gives the feasible points \((1,3),(7/11,25/11)\) in the two middle-prime cases, and \((2,3),(1,2),(6/5,16/5)\) in the three smallest-prime cases respectively. These are witnesses for necessary inequalities, not solutions of the original equation.

The resulting finiteness is effective. Each excluded system remains empty after relaxing every affine comparison \(f\ge0\) to \(f\ge-2^{-m}\) for some finite computable \(m\). Test successive \(m\) with the same rational intersection algorithm. Otherwise a sequence of feasible points in the enlarged bounded domains would have a limit solving the empty unrelaxed system. All finite-\(q\) losses are at most \(\log_q 7\): the upper bound \(p<2q^2\) loses \(\log_q 2\), the upper bound on \(r\) loses \(\log_q(4/3)\), the component bounds lose \(\log_q(8/3)\), and (1) loses \(\log_q 7\). Thus \(q>7^{2^m}\) is impossible for that exponent pair. This bound can be extremely large. No search up to it is asserted.
