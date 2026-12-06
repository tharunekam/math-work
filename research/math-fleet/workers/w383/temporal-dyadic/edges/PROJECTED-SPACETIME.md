# Two point sources on the entire dyadically sampled Rule 30 lattice

Retain the definitions and good-offset conditions of [the interior-neighbor theorem](ALL-Q-INTERIOR-NEIGHBORS.md). Write $M_L(t)$ and $M_R(t)$ for the mask sums of the removed left and right periodic pair diagonals. Let $I_{q,z}(t)$ denote the **physical** Green response to all retained source pairs at the target position $zN$ and time $qN+t$, from source times $t,\ldots,t+qN-1$. The empty response is zero for $q=0$. Set $P(Y)=1+Y+Y^2$ and $Q_q(Y)=\sum_{d<q}P(Y)^d$. Coefficients outside a polynomial's support vanish.

For all $q\ge0$, all $z\in\mathbb Z$ and every good offset $t$,
$$\begin{aligned}
x(qN+t,zN)={}&c(t)[Y^{q+z}]P(Y)^q+I_{q,z}(t)\\
 &+M_L(t)[Y^{q+z-1}]Q_q(Y)+M_R(t)[Y^{q-z-1}]Q_q(Y)
 \qquad\pmod2 .
\end{aligned}$$

The unrestricted Green coefficient for a pair at $(s,j)$ is the coefficient at lag $d=qN+t-1-s$, at either of the reflected exponents $d\pm(zN-j)$. For a left pair $j=-s+r$, take the plus sign to obtain $(q+z)N+t-r-1$. For a right pair $j=s-1-r$, take the minus sign to obtain $(q-z)N+t-r-2$. The single surviving coefficient argument on the good offset interval gives exactly the respective $Q_q$ coefficients above. For the homogeneous term, Frobenius places all displacements on multiples of $N$. The only occupied input site at time $t<N$ on this sublattice is zero if its center bit is true, and no site otherwise. This proves the formula even at coarse locations beyond the light cone.

Both complete expanding borders therefore collapse to point sources of the coarse additive Rule 150. In the transition from macrotime $q$ to $q+1$ the left source has amplitude $M_L(t)$ exactly at $z=-q$ and the right source has amplitude $M_R(t)$ exactly at $z=q$. To see this, expand the contribution from source times $h<q$ to the target $(q,z)$: for the right point source, its Green coefficient is $[Y^{q-1-z}]P(Y)^{q-1-h}$, independent of $h$ in its exponent. Summing yields $[Y^{q-1-z}]Q_q(Y)$. Spatial reflection gives the left source. The retained interior forcing is the genuine $N$-step response of the omitted-pair complement at every macro-cell, so this is an exact projection of the physical decomposition.

## A two-mode sufficient estimate for center density

For a fixed $N$ with $B$ bad offsets and $Q$ even, let $Z(q,t)=(-1)^{I_{q,0}(t)}$ on good offsets. Put
$$A_0(t)=Q^{-1}\sum_{q<Q}Z(q,t),\qquad
A_1(t)=Q^{-1}\sum_{q<Q}(-1)^{\tau(q)}Z(q,t).$$
At good $t$ the average of the genuine center signs over $q<Q$ is
$(-1)^{c(t)}A_{M(t)}(t)$, where $M=M_L+M_R\bmod2$. Cauchy–Schwarz thus bounds the full signed center mean through $QN$ by
$$\frac BN+\left(\frac1N\sum_{t\ {\rm good}}\bigl(A_0(t)^2+A_1(t)^2\bigr)\right)^{1/2}.$$
In particular just two explicitly specified correlations of the strict interior suffice; the mask values themselves need not be computed to use this upper bound. For fixed $N$, passing between arbitrary prefixes and multiples of $2N$ costs at most $2N$ samples. A sequence of scales with $B/N\to0$ and vanishing limsup of this mean squared projection would prove registered H2.

There is a version using unrestricted four-fold interior correlations. If $G$ is the set of good offsets, take uniform probabilities on $q<Q$ and $t\in G$, and define
$$\mathcal B=\mathbb E_{t,t'\in G;\ q,q'<Q}
 Z(q,t)Z(q',t)Z(q,t')Z(q',t').$$
The quantity is nonnegative since it averages squared row correlations. Constants and $(-1)^{\tau(q)}$ are orthonormal for even $Q$. For the normalized positive matrix $H(q,q')=\mathbb E_{t\in G}Z(q,t)Z(q',t)$, the two contributions $\mathbb E_t A_i(t)^2$ sum to its inner product with the orthogonal projector onto these two normalized vectors. The projector has Hilbert–Schmidt norm $\sqrt2$, while $\|H\|_{\rm HS}=\sqrt{\mathcal B}$. For nonempty $G$ this gives the simpler bound $B/N+2^{1/4}\mathcal B^{1/4}$ for the absolute center mean. For empty $G$ the elementary bound one applies. These sufficient estimates do not supply an asymptotic bound on the actual strict interior.

The independent program directly enumerates the three disjoint physical source regions, their unrestricted Green coefficients, the actual orbit at each target, and the resulting two coarse point sources. Its 4,158 field identities and 3,168 paired point-source tests supplement the general proof.
