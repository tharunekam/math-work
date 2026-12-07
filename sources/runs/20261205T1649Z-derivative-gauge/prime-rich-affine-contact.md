# A sequence of prime-rich approximation parameters

Let F be the limiting distribution function of the Euler totient ratios. For each interior x, real L, and either sign, one has

    limsup_{h→0+} |F(x±h)−F(x)∓Lh| / h^β = ∞

for every β>1.865569789197932… (the exact threshold is below). This strengthens the previous unconditional exponent 6600/3481=1.89600689… in [the two-prime argument](two-prime-affine-obstruction.md). It leaves the existence of a finite positive derivative open.

## Source for prime counts

Fix θ near 0.464 and ε>0 sufficiently small. Put τ=X^(1−θ). Outside a set of O_ε(X^(1.23−θ+ε)) integer starts y in [X,3X], the interval [y,y+y/τ] contains at least c X^θ/log X primes with an absolute c>0 for large X. This is the intermediate prime-counting estimate (2.10) in Stadlmann's proof of Theorem 1. Its range X^(0.475−ε)≤τ≤X^(0.77−ε) includes our parameters. The terminal mean-square theorem alone would only control empty gaps. [Stadlmann, pp. 8–9](https://arxiv.org/pdf/2212.10867#page=9).

Call z regular if each of [z+z^θ,z+20z^θ] and [z−20z^θ,z−z^θ] contains at least c₀ z^θ/log z primes, taking c₀ sufficiently small. For z in [X,2X], failure on the right makes every integer start y in [z+2z^θ,z+3z^θ] exceptional in (2.10). On the left use [z−10z^θ,z−9z^θ]. In both cases [y,y+y/τ] fits inside the relevant band, and contains too few primes. At a dyadic edge use the estimate also with base X/2, so y belongs to a valid range [X/2,3X/2] or [X,3X]. Both choices give y/τ≤6z^θ and a uniform positive prime-count constant for large X. Therefore, among any collection of candidates z in a fixed multiplicative range about Y with separation ≫Y^κ, κ>θ, at most O(Y^(1.23−2θ+ε)) are irregular. Each irregular candidate forces ≫Y^θ distinct exceptional integer starts. The patches for distinct candidates are disjoint, and finitely many dyadic scales suffice.

## Propagating regularity indefinitely

For a finite squarefree prefix m with r=φ(m)/m>x, write q=r/(r−x). A prime p>q makes a new upper prefix with parameter

    z = q + q(q−1)/(p−q).

At a regular q choose p in the right band. Then z≍Y=q^(2−θ) and two candidates are separated by ≫q^(2−2θ)=Y^(1−δ), where δ=θ/(2−θ). This follows by differentiating the displayed formula. The number of candidates is ≫Y^δ/log Y. For θ near 0.464 one has 1−δ>θ. If

    2θ + θ/(2−θ) > 123/100,

a sufficiently small ε makes the irregular candidates o(Y^δ/log Y). In particular the choice of an upper successor can always preserve regularity. At each regular q we can also retain a lower sibling by choosing any prime in the left band. For either p the new absolute parameter Q=q(p−1)/|p−q| satisfies Q≍q^(2−θ). In particular the next upper parameter exceeds the most recently chosen prime. For the lower band p=q−O(q^θ) we must also avoid the previously selected primes. All such primes are ≪q^(1/(2−θ)), except at the seed transition, where they are ≪q^(1/(2−21/40)). Thus either side uses new primes at every regular step once q is large.

To seed the iteration, form an upper prefix by taking consecutive Euler factors starting above a large fixed bound until the next factor would produce a ratio ≤x. Then q is at least that next prime and hence arbitrarily large. Initially take p in [q+q^s,q+3q^s] with s=21/40. Baker–Harman–Pintz gives ≫q^s/log q choices. The new z≍Y=q^(2−s) have separation ≫Y^(1−s/(2−s)); the candidate-count exponent s/(2−s)=21/59 exceeds 1.23−2θ and the separation exponent exceeds θ. Hence a regular upper successor exists at this first step as well. [Baker–Harman–Pintz, final displayed estimate, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31).

## Denominator cost and affine contact

Put b=2−θ. If z_j=log q_j and w_j=log m_j on the upper path, then

    z_{j+1}=b z_j+O(1),  w_{j+1}=w_j+z_j+O(1).

Consequently w_{j+1}−z_{j+1}/(b−1)≤w_j−z_j/(b−1)+O(1). Since j=O(log z_j), this gives m≤Q^(1/(1−θ))(log Q)^O(1) on that path and on every lower sibling by the same final-step estimate. The jump locations r_m approach x strictly from their respective sides with |r_m−x|≍_x 1/Q.

Fix β>1/(1−θ). Choose M>β+2 and prescribe exactly the selected primes through Q^(2M), which eventually exceeds m. The cylinder has probability ≫1/(φ(m) log Q) by Mertens. The expected remaining ratio loss is O(Q^(−2M)), hence a fraction tending to one lies in [r_m−Q^(−M),r_m]. This interval is on the same side of x as r_m and both endpoints are at distance ≍_x 1/Q. A one-sided O(h^β) affine remainder would bound its mass by O(Q^(−M)+Q^(−β)), contradicting the cylinder lower bound.

The equality 2θ+θ/(2−θ)=123/100 has smaller root θ₀=(623−√191329)/400. Taking θ just above this root gives threshold 1/(1−θ₀)=1.865569789197932…. The proof also works for every fixed positive prime-odds parameter s₀, since the sparse path has O(log log Q) selected primes and the altered cylinder factors cost only powers of log Q.