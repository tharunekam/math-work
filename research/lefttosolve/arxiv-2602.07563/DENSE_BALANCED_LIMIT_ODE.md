# A four-scalar boundary problem for the dense balanced limit

Take m=n=2k, \(v=2u\), and every fixed real \(0<v<2\). The limiting log transform relative to its value at \(u=1/2\) has a unique entropy maximizer. Its two survival functions give a trajectory on \([0,T]\) satisfying
\[
 X'=-YE,\quad Y'=XD,\quad E'=(v-Y)E,\quad D'=(X-v)D,
\]
with \((X,Y,D)(0)=(1,1/2,1/2)\) and \((X,Y,E)(T)=(1/2,1,1/2)\). The trajectory carries the invariant
\[
                       (X-E)(Y-D)=v(X+Y-3/2).
\]
This is a real limiting system inside the fixed-width neighborhoods already proved. Extending its relevant solution and the underlying finite-rank saddle throughout the complex disk is unresolved.

## Empirical-measure pressure

In the convex cutoff integral of DENSE_INTERIOR_VARIANCE_TUBE.md let \(M=\min(U,V)\). For a probability density \(\mu\) on \([0,T]\times\mathbb R_+\), let H denote differential entropy, and use an independent copy for primes. Define
\[
 P(v)=\sup_{T,\mu}\Big\{-T+H(\mu)+(v-1)\mathbb EU-v\mathbb EV
             +\tfrac12\mathbb EM+\tfrac12\mathbb E\min(U,M')\Big\}.
\]
Entropy and the negative linear V term can equivalently be combined as minus relative entropy against uniform U and rate-v exponential V, plus \(\log(T/v)\). Then for the normalized physical transform
\[
 \lim_{k\to\infty}\frac1k\log\frac{F_k(v/2)}{F_k(1/2)}
                       =\log v+P(v)-P(1).
\]
Indeed the pair sum divided by \(k^2\) integrates \(\min(U,M')\) exactly against the empirical product measure, including diagonal labels. At fixed T the iid Laplace variational principle for the bounded continuous single and pair reward gives the displayed entropy supremum. It also follows without unbounded test functions: clip V at T, use the product base of uniform U and exponential V (which gives one atom after clipping), approximate the bounded Lipschitz reward by its values on a finite partition of the clipped square, and apply multinomial counting and Stirling. Relative entropy is minimized by leaving the independent exponential overshoot at its original law. Refining the partition gives the same supremum and attainment on the compact clipped space. The previous real scalar tail comparisons localize the T integral to a compact positive interval for every fixed v. On such an interval the finite-rank log integrands divided by k are equicontinuous: scale U=Ts at fixed V, differentiate the Jacobian and exponent, and bound the per-label total by a constant. The elementary scalar Laplace principle then gives P, with the power \(v^k\) supplying the first term in the formula. These limits also have analytic continuations locally at the positive real references, by the previously proved nonzero neighborhoods, scalar saddle estimates and local normal families.

Every maximizer is positive on the entire strip \(0<U<T, V>0\). More explicitly let
\[
 A(t)=\Pr(U>t),\quad B(t)=\Pr(M>t),\quad
 f(s)=\exp[(v-1)s+\tfrac12\int_0^s B(t)dt],\quad
 g(s)=\exp[\tfrac12\int_0^s(1+A(t))dt].
\]
Its density is
\[
             Z^{-1} f(U)e^{-vV}g(\min(U,V)).
\]
This follows by varying one copy in each argument of the bounded pair functional. Rigorously, if the measure with density proportional to the resulting exponential differs from a maximizer, interpolation of the two measures has a strictly positive first-order gain from relative entropy (possibly infinite), whereas the quadratic error from the pair term is second order. Equivalently this is the equality case of the one-site Gibbs variational principle applied to the directional derivative. In particular the marginal and conditional densities are positive and continuous.

There is only one maximizing pair \((T,\mu)\). Between any two, make the triangular increasing conditional-quantile coupling, first for U, then for V conditionally on U, and take the midpoint of corresponding coordinates. The support fits within the midpoint cutoff, and all linear terms interpolate exactly. The two rewards are concave under this coupling, using an independent copy of the same coupling for the pair term. The entropy exceeds the average endpoint entropy by the nonnegative sum \(\sum\mathbb E\log[(1+d_i)/(2\sqrt{d_i})]\), where the two \(d_i>0\) are the diagonal derivatives of the triangular transport. This is the entropy Jacobian of the midpoint transport; the V tails are exponential with the same rate, ensuring integrability. Equality is necessary at two maximizers. Thus each increasing transport has slope one almost everywhere. The U interval starts at zero for both, so the U coordinates and cutoffs are identical, and the conditional V half-lines both start at zero, so the conditional V transports coincide as well.

The marginal U density at T is exactly 1. For this boundary condition, dilate U and T by \(1+s\), leaving V fixed. The entropy derivative is 1. The linear and reward variations equal \(\mathbb E[U\partial_U\log\mu(U,V)]\) by the stated one-site equation and independent-copy differentiation; ties of independent continuous coordinates have measure zero. Stationarity yields \(T=1+\mathbb E[U\partial_U\log\mu]=T\mu_U(T)\) by one-dimensional integration by parts.

## Reducing the two survival functions

Put \(H(t)=\int_0^t e^{-v y}g(y)dy+S(t)\), \(S(t)=e^{-vt}g(t)/v\), and \(C(t)=Z^{-1}\int_t^T f(y)dy\). Then \(A'=-fH/Z\) and \(B=A-C(H-S)\), by integrating the Gibbs density at \(U\ge t,V\ge t\). With
\[
 p=fH/Z,\quad b=fS/Z,\quad c=CS,\quad q=b+v c,\qquad x=A,\quad y=1-B,
\]
one obtains
\[
 x'=-p,\quad y'=q,\quad b'=\tfrac12(x-y)b,
\quad p'=(v-1/2-y/2)p+(1+x)b/2,
\quad q'=(1/2+x/2-v)q-(1+y)b/2 .
\]
At T, \(x=0,y=1,p=1,q=b\); at zero, \(x=1,y=0,p=b\). Two integrations now remove b:
\[
 p+q-b=v+1/2-(v-1/2)(x+y)+xy/2,\qquad
 pq/b=(1+x)(1+y)/2.
\]
For the first, differentiate \(p+vc\) or the displayed five equations. For the second differentiate \(pq/b\) to get \(((1+x)q-(1+y)p)/2\). The integration constants in both follow from the terminal data. In particular \(q(0)=1\). Define
\[
                  X=(1+x)/2,\quad Y=(1+y)/2,\quad E=p/(1+y),\quad D=q/(1+x).
\]
The second identity cancels the cross terms in the logarithmic derivatives of E and D and gives the four differential equations in the statement. The first identity becomes the asserted invariant on using \(b=2ED\). The boundary conditions follow from \(q(0)=p(T)=1\). The equations and displayed data themselves are symmetric under time reversal accompanied by \(X\leftrightarrow Y\) and \(E\leftrightarrow D\); the derivation above selects the trajectory arising from the maximizing probability measure.
