# Finite Wilson estimates and their continuum scope

Let $G$ be the registered matrix image, with normalized Haar probability $m$. Write $V$ for the number of sites. There are $4V$ directed positive links and $6V$ positively oriented elementary plaquettes. For $u\in G$, set

$$
a(u)=1-\operatorname{Re}\operatorname{tr}(u)/(g.n+1),\qquad
S(U)=\sum_{(x,d)}a(P_{x,d}(U)).
$$

Unitarity gives $0\le a\le2$. Equality $a=0$ holds exactly at the identity. The finite Wilson measure has density $e^{-\beta S}/Z$ relative to product Haar probability.

## Changing a single link

A positive directed link occurs in at most six cells. There are three possible pairs of coordinate directions containing its direction. For each pair there are two possible origin sites. Some coincide when the lattice period is one. Therefore $|S(U)-S(U')|\le12$ whenever the configurations agree off that link. The normalized density on one link with all others fixed lies between $e^{-12|\beta|}$ and $e^{12|\beta|}$ relative to Haar.

When the period exceeds one, the four links defining a plaquette are distinct. Left multiplication on its first link multiplies the observed plaquette by the same group element. The product Haar prior is invariant under this operation. The energy estimate compares the two Wilson densities pointwise. Averaging over the multiplier and using right invariance identifies the averaged observation with a Haar sample. Thus for any nonnegative measurable test $f$ on $G$,

$$
\int f\,dm\ \le e^{12|\beta|}\,\mathbb E_\beta f(P),
\qquad
\mathbb E_\beta f(P)\ \le e^{12|\beta|}\int f\,dm.
$$

For a continuous real test this yields
$\operatorname{Var}_m(f)\le e^{12|\beta|}\operatorname{Var}_\beta(f(P))$, by applying the first inequality to the square centered at the Wilson mean. For $f=\operatorname{Re}\operatorname{tr}$ and a simple gauge group, the Haar variance is strictly positive. The numerical lower bound depends on the coupling and is independent of the number of sites.

## Large positive coupling

The exact identity $\mathbb E_\beta e^{\beta S}=1/Z$ and Jensen's inequality give $\beta\mathbb E_\beta S\le-\log Z$. Fix $\varepsilon>0$. Continuity at the identity supplies a single open neighborhood $B\ni1$ such that $a(uv w^{-1}z^{-1})<\varepsilon$ whenever $u,v,w,z\in B$. Put $b=m(B)>0$. The event that all links belong to $B$ has product-prior probability $b^{4V}$. On this event $S\le6V\varepsilon$. For $\beta\ge0$ this gives

$$
Z\ge b^{4V}e^{-6V\beta\varepsilon},
\qquad
\beta\frac{\mathbb E_\beta S}{6V}\le\beta\varepsilon-\tfrac23\log b.
$$

Expected action per plaquette converges to zero uniformly over volumes as $\beta\to\infty$. For one chosen direction, lattice translations give the same expected action at every site. This expectation is bounded by six times the mean over all directions. On the compact complement of any open identity neighborhood, $a$ has a strictly positive minimum. Markov's inequality gives convergence of the bare elementary holonomy to the identity in probability, uniformly over the volume, site and six directions. The registered positive running slope makes $\beta(N,p)\to\infty$ uniformly in $p$.

These estimates concern bare elementary plaquettes. Constructing renormalized curvature fields, proving joint smeared limits, Wightman reconstruction, and uniform spectral decay require additional estimates.

## Choosing observables together

The finite regular family makes every continuous, gauge-invariant, uniformly local insertion available as a token. Its regularity permits arbitrary dependence on the mesh and on the marked site. For example, the token supported at the marked site zero with value $N(\mathrm{mesh}\,N)^{-4}$ has an empty link stencil. With a smooth one-point test equal to one at the origin, its finite one-point smear is exactly $N$ in every box. A simultaneous continuum construction must select an appropriate token family. The retoken construction preserves each retained finite moment and smear exactly.
