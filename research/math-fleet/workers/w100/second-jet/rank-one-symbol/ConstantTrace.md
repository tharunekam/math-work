# Constant traces and angular variation about any cubic value

Let \(C\) be a smooth field of real symmetric cubics on a connected open set in a real Euclidean space \(E\). Suppose \(Q_C(DC)=0\) for JD Jones's fourth midpoint symbol. Fix a constant cubic \(B\) and let \(N=\operatorname{rad}B\). The following statements require the fourth equation alone.

* If \(C=B\) on a smooth hypersurface, then \(C-B\) vanishes to infinite order there. In particular a real-analytic solution with a constant trace on an open piece of any smooth hypersurface is constant throughout its connected domain.
* Wherever \(C\ne B\), write \(g=\|C-B\|\) and \(A=(C-B)/g\). There are constants \(\epsilon_B,K_B>0\), depending only on \(B\) and the Euclidean norms, such that
\[
 |\nabla\log g|\le K_B\|DA\| \qquad (0<g<\epsilon_B).
\]
This estimate holds at every reference value, including a value where the flattening rank jumps.
* For a smooth locally o-minimally definable solution, a constant hypersurface trace forces global constancy. More generally the same follows if the field agrees at a point with the constant \(B\) in derivatives up to order
\[
 L_B=\max\left(3,\ \dim\operatorname{Sym}^3 E^*-\dim\operatorname{Sym}^3 N^*-1\right).
\]
In particular every nonempty fiber of a nonconstant smooth definable solution has dimension at most \(\dim E-2\).

These W100 consequences use the real rank-one classification, the elementary self-symbol bound and the finite-contact result in the companion papers. Definability is used only to control the variation of the normalized difference near its zero set. The argument uses a solid-angle average of the full derivative norm.

## Repeated division by a defining function

Near any point of the hypersurface choose a smooth defining function \(t\) with \(dt\ne0\). Hadamard division gives \(C=B+tD\) with \(D\) smooth. Suppose inductively \(C=B+t^m D\), \(m\ge1\). By bilinearity, the fourth equation, divided by \(t^{m-1}\) and restricted to \(t=0\) by continuity, gives
\[
 m Q_B(dt\otimes D)=0 .
\]
At any hypersurface point with \(D\ne0\), the real rank-one theorem therefore puts both \(dt\) and all cubic slots of \(D\) in \(N\), using the Euclidean identification of covectors.

For every \(v\in N\) we have \(Q_B(J)(v)=0\) for every tensor \(J\), since \(B(v,\cdot)=0\). This holds at every nearby point with the same fixed \(B,N,v\). Thus before taking a limit, division of the remaining equation by \(t^{2m-1}\) gives
\[
 m Q_D(dt\otimes D)(v)+t Q_D(DD)(v)=0 .
\]
Here \(DD\) denotes the spatial derivative of the field \(D\). At \(t=0\), the former term is precisely the self-symbol of \(D\) on the real Euclidean space \(N\), since both the direction and cubic are supported there. That symbol cannot vanish for \(D\ne0\) and \(dt\ne0\). Hence \(D=0\) on the hypersurface. Smooth division again gives \(C=B+t^{m+1}\widetilde D\), completing the induction. Infinite divisibility implies all derivatives vanish at every hypersurface point. Real-analytic continuation yields the analytic assertion.

The same leading-term argument excludes ordinary real divisor poles. If on one side of a smooth hypersurface \(C=t^{-m}D\) with \(m>0\) and smooth \(D\) having a nonzero boundary value, multiplication of the fourth equation by \(t^{2m+1}\) gives \(-mQ_D(dt\otimes D)+tQ_D(DD)=0\). The self-symbol bound contradicts the nonzero limit. For example, an irreducible denominator of a real rational solution with a nonsingular real zero cannot occur in reduced form: away from the other factors, a nonzero residue must occur at some smooth point of that real divisor, whose smooth real locus is Zariski dense in the irreducible hypersurface.

## Uniform scalar reconstruction at a fiber

For \(g>0\), the actual tensor \(T=d\log g\otimes A+DA\) satisfies both
\[
 Q_{B+gA}(T)=0,\qquad Q_A(T)|_{v\in N}=0.
\]
The second identity follows by restricting the first to \(N\) and dividing by \(g\). At the limiting parameter \(g=0\), consider the pair of linear outputs
\[
 \bigl(Q_B(\xi\otimes A),\ Q_A(\xi\otimes A)|_N\bigr),
 \qquad \|\xi\|=\|A\|=1 .
\]
Vanishing of the first puts \(\xi,A\) entirely on \(N\), so the second is the nonzero real self-symbol on \(N\). The joint output never vanishes on this compact parameter space. By continuity its norm has a positive lower bound even with the first operator replaced by \(Q_{B+gA}\) for sufficiently small \(g\ge0\). The operator norm of the same pair on all first derivative tensors is uniformly bounded. Applying the lower bound to \(\xi=d\log g\) by homogeneity and bounding the two outputs on \(DA\) proves the claim. The case \(N=0\) permits a zero-dimensional second target.

## Finite determination in the tame class

At any zero of \(C-B\) approached by its nonzero set, the proof in *AngularVariationAtZeros.md* applies verbatim to the local estimate above. Choose a cap \(\Gamma\) of directions whose endpoints at a fixed radius have \(g\ge m>0\). A bound \(g(p+x)\le L_j|x|^j\) and a truncation of \(\log g\) at \(\log(L_jr^j)\) give, on that cap,
\[
 \log(m/(L_j r^j))\le K_B\int_r^R \|DA(p+s\omega)\|\,ds .
\]
For locally definable \(A\) on its nonzero domain, cell decomposition uniformly bounds the number of intervals on which each coordinate-line directional derivative has fixed sign. Since the components of \(A\) are bounded, Fubini gives \(\int_{B_s\cap\{g>0\}}\|DA\|\le M s^{n-1}\), with \(M\) independent of small \(s\). Integrating over the cap and geometrically summing the dyadic shells thus bounds the right side by a constant times \(\log(R/r)+1\). The cap, \(M\) and this constant are independent of \(j\). Dividing by \(\log(1/r)\) and passing to the limit proves a finite bound on \(j\). Therefore an infinitely flat point about \(B\) must have a neighborhood on which the field equals \(B\). The same reasoning applies whenever this local annular estimate is known by another means, including locally weak \(L^n\) control for \(n\ge2\).

Repeated division supplies flatness in the hypersurface case. For the pointwise finite-jet version, *FrozenQuartic.md* shows that any first nonzero Taylor term about \(B\) has degree at most \(L_B\), including when the support rank changes near the base point. Thus agreement through that order gives flatness and then local constancy. Finally the set of points with a neighborhood of constancy equal to \(B\) is open. At any point in its closure all derivatives agree with those of \(B\) by continuity, giving the same local conclusion, so it is also closed. Connectedness finishes the propagation.

For the dimension statement, a definable fiber of dimension at least \(n-1\) on an open \(n\)-dimensional domain has either interior or a regular hypersurface piece. In the hypersurface case one can use a definable \(C^p\) cell at any prescribed finite order \(p\), even in o-minimal structures with no global \(C^\infty\) cell decomposition. Taking \(p>L_B+1\) suffices: repeated division through order \(L_B+1\) loses at most one derivative each time and gives the required vanishing jet at an interior cell point. Thus a nonconstant field has no such fiber.

[Real rank-one symbol](RankOneSymbol.md) · [Elementary self-symbol](CharacterFields.md) · [Finite contact at a point](FrozenQuartic.md) · [Critical angular variation](AngularVariationAtZeros.md)
