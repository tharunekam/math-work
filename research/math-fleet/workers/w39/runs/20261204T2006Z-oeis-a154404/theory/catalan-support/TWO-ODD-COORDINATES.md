# A Catalan number supported at two specified odd primes

Let \(p,q\) be distinct odd primes and \(E\) any finite set of primes disjoint from \(\{p,q\}\). Write \(B_n=\binom{2n}{n}\) and \(C_n=B_n/(n+1)\). There are arbitrarily large positive \(t\) such that
\[
 p\nmid C_t,\quad q\nmid C_t,\quad 2\mid C_t,\qquad r\mid C_t\ \ (r\in E).
\]
The two unit residues are unspecified. The construction gives at least \(c\log X\) such indices \(t\le X\) for all sufficiently large \(X\), where \(c>0\) depends on the primes. It does not require any conjecture on simultaneous digits or on logarithms of three primes. The argument below concerns nonvanishing at two **odd** primes. It makes no assertion about simultaneous nonvanishing at 2 and an odd prime.

## 1. Balanced intervals

For odd \(b\ge3\), put \(D_b=\{0,\ldots,(b-1)/2\}\) and
\[
 K_b=\left\{\sum_{i\ge1}d_i b^{-i}:d_i\in D_b\right\}.
\]
Its convex hull is \([0,1/2]\). Every cylinder hull of length \(L\) has \((b+1)/2\) children, each of length \(L/b\), with adjacent children separated by open gaps of length \(L/b\). The leftmost and rightmost child contain the parent endpoints.

Take two such cylinder hulls for bases \(p,q\), with arbitrary translations, reflections and positive scaling. Suppose they intersect and each is at least as long as the other's first gap. Split whichever parent has the larger first gap \(g\). Some child still meets the other hull: otherwise that hull would fit strictly inside an open gap of length \(g\), or be outside the parent. The selected child's length is \(g\), at least the other hull's first gap. Its own next gap is smaller than \(g\), which was at most the other hull's length. Thus the invariant persists. For infinite tails both parents eventually split arbitrarily deeply (otherwise the unchanged positive gap would eventually become the larger gap). The two compact sets therefore meet. In particular \(K_p+K_q=[0,1]\): for every \(u\in[0,1]\), the hulls of \(K_p\) and \(u-K_q\) meet and have equal lengths. The corresponding difference set is an interval too because \(-K_q=K_q-1/2\).

For integer prefixes with \(m\ge0\) remaining base-\(b\) digits the padded hull is \([a b^m,(a+1/2)b^m]\). Its children satisfy the same length and gap identities. Stop splitting a hull at \(m=0\), and count its next gap as zero. Whenever a terminal hull meets a nonterminal hull, the invariant permits splitting the latter. At the end the hulls \([h,h+1/2]\) and \([h',h'+1/2]\) have integer left endpoints and meet, hence \(h=h'\). The result is one integer with allowed digits in both bases.

## 2. Finding robust leading digits on the logarithmic torus

Use the finite base set \(D=\{p,q\}\cup(E\setminus\{2\})\). Define
\[
 \omega_b=1/\log b,\qquad
 H=\overline{\{u\omega\bmod1:u\in\mathbb R\}}\subseteq\mathbb T^{D}.
\]
This is a connected compact subtorus. Its tangent space \(V\) at zero is a rational real subspace. In fact \(V\) is the common kernel of the integer relations \(m\cdot\omega=0\). The projection of \(V\) onto the coordinates of any two distinct bases is surjective: otherwise its rational projection would impose a nontrivial rational relation between their two reciprocal logarithms, contradicting multiplicative independence of the two distinct primes. These are only **pairwise** independence statements.

Choose a real linear right inverse to the projection \(V\to\mathbb R^2\) onto \(p,q\); write \(W\) for its kernel. In a small chart near zero parameterize points of \(V\) by
\[
 v=S(\log_p x,\log_q y)+w,\qquad w\in W,
\]
where \(x\in 1+K_p,\ y\in1+K_q\) lie in nondegenerate cylinders close to 1 and \(w\) lies in a small open ball in \(W\). The selected mantissas \(x,y\) have leading digit 1 and only permitted fractional digits.

For an external odd \(r\), let \(A_r\subset\mathbb R/\mathbb Z\) be the phases for which the mantissa \(r^{\{\theta\}}\in[1,r)\) has an expansion all of whose digits belong to \(D_r\). This set is closed and uniformly porous, also in a local chart on the circle. Indeed, before taking logarithms it is the finite union of \(d+K_r\) for \(1\le d\le(r-1)/2\). In any sufficiently short real interval, take a complete \(r\)-adic grid cell of length comparable to the interval (at least its length divided by \(2r\), up to an inessential fixed factor). The cell either has a forbidden prefix already or has a child with a forbidden digit. A subinterval of proportional length thus misses this finite union. Logarithms on the compact mantissa range are bi-Lipschitz, and an interval crossing the phase seam can first be restricted to one side. A phase outside \(A_r\) has an open neighborhood on which boundedly many leading digits suffice to witness a forbidden digit in all expansions. This follows also by nesting the closed unions of full real cylinders with each finite admissible prefix.

**Claim.** In the indicated product parameter space, \(v_r\bmod1\notin A_r\) is relatively open and dense for each external odd \(r\).

Openness follows from closedness. If evaluation at \(r\) is nonzero on \(W\), varying \(w\) in any neighborhood already gives a nonempty interval, which cannot lie in \(A_r\). Otherwise \(v_r=\alpha\log_p x+\beta\log_q y\); neither coefficient can vanish, by surjectivity of the projections of \(V\) onto \((p,r)\) and \((q,r)\).

Consider any pair of nondegenerate cylinder neighborhoods in the allowed \(x,y\) sets. If their image under \(f(x,y)=\alpha\log_p x+\beta\log_q y\) were contained in the periodic lift of \(A_r\), select a point \((x_0,y_0)\) in those cylinders, with nonzero derivatives \(A=f_x(x_0,y_0), B=f_y(x_0,y_0)\). For positive depths \(n,m\) passing to infinity take the subcylinders through the point, of the form \(x_n+p^{-n}K_p,\ y_m+q^{-m}K_q\). Irrationality of \(\log p/\log q\) permits taking \(n,m\) so that \(|B|q^{-m}/(|A|p^{-n})\to1\). The endpoints \(x_n,y_m\) tend to \(x_0,y_0\). Subtract \(f(x_n,y_m)\) and divide by \(|A|p^{-n}\). Uniform first-order Taylor approximation on the subcylinders gives Hausdorff convergence of the image sets to
\[
 \operatorname{sgn}(A)K_p+\operatorname{sgn}(B)K_q.
\]
Section 1 shows this is a nondegenerate interval. Uniform porosity rules this out: fix any closed interval strictly in the interior of the limiting interval. Its copy at each small original scale contains a hole of fixed proportional length in the periodic lift of \(A_r\), contrary to convergence to the full limiting interval. This proves the claim without assuming maximal dimension of the torus.

Intersect the finitely many relatively open dense conditions, then choose \(x,y\) off all cylinder endpoints (these exceptional points are countable and the remaining choices are dense in each cylinder). We obtain an ideal phase \(v\bmod1\) with both selected mantissas interior to all of their cylinder hulls and all external odd mantissas robustly forbidden.

## 3. Returning to integer scales

Set \(X=\exp u\). The base-\(b\) mantissa of \(X\) is \(b^{\{u/\log b\}}\). In each selected base choose a fixed deep prefix of the ideal mantissa. If its fractional depth is \(n\) in base \(p\), its integer hull at a return scale, divided by \(X\), has limiting width \(p^{-n}/(2x)\) as the phase tends to \(v\). The analogous width in base \(q\) is \(q^{-m}/(2y)\). Choose \(n,m\) large enough that both widths are as small as desired and their ratio lies strictly between \(1/2\) and 2; once more this follows from irrationality of \(\log p/\log q\). Both normalized ideal hulls contain 1 in their interior. For all sufficiently close returns they still overlap, their width ratio is between \(1/2\) and 2, and so each hull exceeds the other's first gap. Their normalized union can be made as close to 1 as desired by increasing the depths. Choose this closeness and the return neighborhood small enough to preserve an external forbidden leading digit whenever an integer and its two neighbors are taken in the resulting window at sufficiently large \(X\).

For large \(u\) in the return neighborhood there are nonnegative integers of remaining digits in both bases. Apply the finite balanced-interval construction to the two actual integer prefix hulls. It yields an integer \(h\) with all digits allowed in bases \(p,q\). Every one of \(h-1,h,h+1\) has some forbidden digit in every external odd base; the bounded leading test persists under the normalized displacement \(1/X\). Arbitrarily large returns exist. Indeed the flow is minimal on its compact orbit closure, so the return times to any fixed relatively open nonempty neighborhood are syndetic. Taking regularly separated returns in log scale yields disjoint multiplicative windows and at least \(c\log X\) distinct integers by height \(X\).

## 4. Converting central-binomial information to Catalan values

Kummer's criterion gives \(pq\) coprime to \(B_h\), while every external odd \(r\) divides each of \(B_{h-1},B_h,B_{h+1}\). Both \(C_h\) and \(C_{h-1}\) are units at \(p,q\), because
\[
 (h+1)C_h=B_h,\qquad 2(2h-1)C_{h-1}=B_h.
\]
The identity \(2C_j=4B_j-B_{j+1}\) gives divisibility by every external odd \(r\) for both \(j=h-1,h\). An odd Catalan has index \(2^a-1\); hence for \(h\) large at least one of \(C_{h-1},C_h\) is even. Choosing that index proves the result.

## Consequence for the original progression

Let \(S\) be all prime factors of a target progression modulus, with 2 adjoined to fix the parity. If for some allowed Fibonacci index \(s\) the only zero coordinates of \(R-F_s\) on \(S\) are two odd primes \(p,q\), take the constructed Catalan. It is a unit at those two primes and zero at every other prime in \(S\). Consequently \(R-F_s-C_t\) is coprime to the refined modulus, and Dirichlet's theorem produces infinitely many represented targets in that progression. The argument does not prescribe the values of the two nonzero coordinates. It also leaves open simultaneous nonvanishing at 2 and an odd prime, as well as the unrestricted three-odd-prime problem.

### References

- P. Erdős, R. L. Graham, I. Z. Ruzsa, E. G. Straus, *On the prime factors of the central binomial coefficient* (1975), Theorem 1. Their theorem proves simultaneous allowed digits in two bases. https://fanchung.ucsd.edu/ron/papers/75_03_prime_factors.pdf
- Han Yu, *Fractal projections with an application in number theory*, ETDS 43 (2023), 1760–1784, Theorem 2.4 and Section 3.1. The former provides a logarithmic count without external conditions; the latter discusses why joint reciprocal-log independence cannot simply be assumed. https://doi.org/10.1017/etds.2022.2
