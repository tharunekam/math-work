# Saturated mean: fourth-moment spectral concentration

This extends clipped_spectral_energy.md, not the earlier leave component classifications. The prize root remains open. Fix j>=0, eta=0 or 1, and let actual simple C4-free graphs of minimum degree d tend to infinity at N=(d+j)^2+floor((d+j)/2)+eta. Use the notation of the clipped-energy note: u=degree-d, alpha=mean u, sigma=2j+3/2, H={u>=j+1}, L=V-H, F=((dI-A^2)(I-E))^2/d, where E is the principal spectral projection, and B is A clipped at +/-sqrt(d) with principal eigenvalue zero. For fixed gamma>0 put T=min(F,gamma I), D=gamma I-T. Normalize traces by N.

Assume the high mean saturates: alpha -> j+1/2. Along any subsequence on which |H|/N -> p, we know p>=1/2, tr(F)/N -> 1/2 and tr(P_H F)/N -> 0. At j=0 (or under trace-gap equality) p=1/2; at higher offsets mean saturation alone need not force that equality. In particular tr(P_H T)/N -> 0.

## Exact fourth moment from actual graph incidence

Write X=P_L A P_H as the rectangular L-by-H block. C4-freeness says all off-diagonal entries of X^t X are binary, so exactly

 tr((X^t X)^2) = sum_{h in H} deg_L(h)^2
                  + sum_{l in L} deg_H(l)(deg_H(l)-1).

Centered adjacency mixing from the previous note implies mean-square errors o(d^2) for the respective degrees from (1-p)d and pd. Thus the normalized fourth moment (divide by Nd^2) tends to q=p(1-p).

Let C0=X-(d/N)1_L 1_H^t. The centered matrix A-dJ/N has operator norm O_j(sqrt(d)): on the nonprincipal spectral subspace this follows from the centered adjacency bound; lambda E-dJ/N is O_j(1) since lambda=d+O_j(1) and the principal vector differs from 1/sqrt(N) by O_j(1/d). Consequently C0 has this bound too. The rank-one mean has singular value d sqrt(|H||L|)/N. Expanding the quartic trace, its pure term, normalized by Nd^2, tends to q^2. Every mixed term contains a rank-one factor and at least one C0 factor, so has absolute value O_j(d^(7/2)), negligible compared with Nd^2. Therefore

 tr((C0 C0^t)^2)/(Nd^2) -> q(1-q).

For C=P_L B P_H, both C and C0 have operator norm O_j(sqrt(d)), and ||C-C0||_F=O_j(sqrt(N)) by the clipped-energy estimate. Hence ||CC^t-C0 C0^t||_F=O_j(sqrt(Nd)); the individual squared-product Frobenius norms are O_j(sqrt(N)d). The difference of their fourth traces is O_j(N d^(3/2)). It follows that tr((CC^t)^2)/(Nd^2) -> q(1-q), while ||C||_F^2/(Nd) -> q.

## Fourth-moment capture

The existing cross leakage inequality tr(T CC^t)<=4d tr(P_H T) gives tr(D CC^t)/(Nd) -> gamma q. Since 0<=P_L D P_L<=gamma P_L, Hilbert-Schmidt Cauchy gives

 (tr(D CC^t))^2 <= tr((P_L D P_L)^2) tr((CC^t)^2)
                  <= gamma tr(P_L D) tr((CC^t)^2).

If 0<q, dividing by N^2 d^2 and taking limits yields liminf tr(P_L D)/N >= gamma q/(1-q). Also tr(P_H D)/N -> gamma p. Thus

 limsup tr(T)/N <= gamma (1-p-q/(1-q))
                 = gamma (1-p)^3/(1-q) <= gamma/6.

For p=1 the small low class and vanishing high trace directly give zero. The last inequality uses 1-p<=1/2 and 1-q>=3/4. Subsequences suffice, since the bound is uniform in p>=1/2.

## Consequences

For every fixed gamma>0, at most (1/6+o(1))N nonprincipal adjacency roots, counted with multiplicity, have f_mu=(d-mu^2)^2/d >= gamma. Equivalently at least (5/6-o(1))N roots have |d-mu^2|<sqrt(gamma d). This forces concentration arbitrarily close to the square-root magnitude, despite the nonvanishing mean energy 1/2. Also the excess energy E_gamma has liminf >= max(0,1/2-gamma/6).

On sequences d=h^2+theta h+o(h), 0<theta<2 fixed, the least distance of d to an integer square divided by sqrt(d) tends to min(theta,2-theta). Choose sqrt(gamma) strictly smaller: at least (5/6-o(1))N roots are nonintegral.

A finite fixed list of real quadratic factors X^2-t_i X+B_i-d with every t_i nonzero can account for at most (1/6+o(1))N roots (choose gamma below min t_i^2). Thus the exception count is at least (5/6-o(1))N. For a mixed list allowing t_i=0 with max |t_i|=T0, its zero-trace roots have f=o(1), and nonzero-trace roots have f=t_i^2+o(1) with total multiplicity <=(1/6+o(1))N. Each other nonprincipal root has f<=(sigma^2+o(1))d. Using tr(F)/N -> 1/2 shows liminf r/d >= max(0,1/2-T0^2/6)/sigma^2. At j=0 and T0<=1 the coefficient is 4/27.

These are conditional on mean saturation, not a proof that every witness saturates. No spectral integrality assumption is needed for the concentration theorem itself. The six HighMeanFourth.lean declarations verify the binary Gram identity and scalar consequences (in particular the half-class budget); the graph asymptotics and operator estimates above remain mathematical proofs, not end-to-end Lean theorems.
