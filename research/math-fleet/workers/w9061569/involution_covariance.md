# Involution covariance: strengthened universal clipped-energy bound

Continuation of clipped_spectral_energy.md and high_mean_fourth.md. Not a root proof. At N=(d+j)^2+floor((d+j)/2)+eta, fixed j>=0, eta=0,1, for arbitrary actual simple C4-free graphs of min degree >=d, retain their notation: A adjacency, F=((dI-A^2)(I-E))^2/d with principal projector E, T=min(F,gamma I), tau=lim tr(F)/N=3/2-2x, x=lim(mean degree surplus-j)<=1/2, H={u>=j+1}, P=P_H, p=lim |H|/N, b=lim tr(P T)/N, t=lim tr(T)/N. Pass to convergent subsequences. For x>=0, p>=x and 0<=b<=p(1/2-x) from the previous degree-class bound. For x<0 use E_1>=tau-1>=1/2. All limits below are along such subsequences. The new claim is liminf E_1>=13/80, improving 7/50. Therefore r_1/d has liminf at least 13/(80 sigma^2), sigma=2j+3/2, or 13/180 at j=0, including arbitrary mixtures of fixed quadratic factors with |trace|<=1. Also E_gamma>=13/80-(gamma-1) for gamma>=1.

## Orthogonal involution

Set U=sign(A) in the full adjacency eigenbasis, assigning +1 at zero. U is symmetric orthogonal and commutes with T. The normalized Frobenius difference ||U-A/sqrt(d)||_F^2/N tends to zero: the principal contribution is O(d)/N; on every other root, (1-|mu|/sqrt(d))^2<=(d-mu^2)^2/d^2, including zero. The sum of these bounds is tr(F)/d=O_j(N/d). Hence ||PUP||_F^2/N and ||PAP||_F^2/(Nd) have the same limit, using the triangle inequality and bounded normalized norms. The second tends to p^2, because actual adjacency mixing gives the normalized number of ordered H-H edges p^2 (bounded surplus and centered adjacency norm O_j(sqrt(d))).

Let R=UPU. Both P and R are orthogonal projections; tr(PR)=||PUP||_F^2. Put p_N=tr(P)/N, t_N=tr(T)/N. The centered self-adjoint matrices Z=P+R-2p_N I and W=T-t_N I satisfy

 tr(Z^2)/N -> 2p+2p^2-4p^2=2p(1-p),
 tr(W^2)/N <= gamma t_N-t_N^2,
 tr(WZ)/N = 2(tr(PT)/N-p_N t_N).

The last identity follows from UTU=T and trace cyclicity. Hilbert-Schmidt Cauchy-Schwarz yields the new necessary covariance inequality
  2(pt-b)^2 <= p(1-p)t(gamma-t).
If x>0 and t>=1/2-x, the high trace bound implies pt-b>=p(t-1/2+x)>=0; divide by p>0 and use p>=x, 0<=t<=gamma:
  2x(t-1/2+x)^2 <= (1-x)t(gamma-t).             (III)
No delocalization, spectral factor, or regularity hypothesis is used.

## Scalar optimization at gamma=1

Suppose E_1=tau-t<13/80. Then t>107/80-2x, so t<=1 forces x>0. If x<=3/7, write y=3/7-x>=0 and z=t-(107/80-2x)>=0. Direct expansion gives
  2x(t-1/2+x)^2-(1-x)t(1-t)
  =2y^3+10y^2/7+22599y/313600+153/219520
   +z(67/40-93x/40)+(1+x)z^2 > 0.
All coefficients of these nonnegative terms are positive for x in [0,3/7]. Contradicts (III).

If x>=3/7, the previously established cross leakage (II) from clipped_spectral_energy.md gives E_1>=1/2-2x+p(5x-1/2)-p^2. Subtract 13/80. The difference is exactly
  (p-x)(4x-1/2-p)+4(x-3/7)^2+(13/14)(x-3/7)+3/3920.
Every term is nonnegative, since p<=1 and x>=3/7. Contradiction. Thus liminf E_1>=13/80.

The new bound strictly improves 7/50; it does not show that these necessary scalar inequalities are sufficient for actual graph existence. Each exceptional eigenvalue contributes at most (sigma^2+o(1))d, by the previous centered adjacency bound. Hence the claimed multiplicity consequence. No explicit finite degree threshold claimed.

## General fourth-moment extension away from saturation

Let B be the earlier clipped adjacency, C=P_L B P_H, q=p(1-p), and D=gamma I-T. The actual graph fourth-moment calculation in high_mean_fourth.md did not require mean saturation: tr((CC^t)^2)/(Nd^2)->q(1-q) and ||C||_F^2/(Nd)->q for every limiting p. Its nonnegative leakage bound tr(T CC^t)<=4d tr(P_H T) gives liminf tr(D CC^t)/(Nd)>=gamma q-4b. The positive part of this bound may be squared in Hilbert-Schmidt Cauchy, since D and CC^t are PSD. For q>0,
  t <= gamma(1-p)+b - (gamma q-4b)_+^2/[gamma q(1-q)].
Combine with the original cap-operator estimate t<=gamma(1-p)+b-(gamma q-4b)_+, and the new covariance inequality. At b=0, p>=1/2 this recovers the earlier gamma/6 upper bound. For any p with q>0, the fourth-moment version is strictly stronger than the cap-operator version whenever gamma q-4b>gamma q(1-q), equivalently 4b<gamma q^2. This gives an open neighborhood of saturation, without requiring equality. For q=0 retain the original trivial degree-class bound. This last extension has not been globally optimized.

The finite scalar lemmas are in regular/InvolutionCovariance.lean. The full graph asymptotic argument is mathematical, not an end-to-end formalization. Preserve W103's rounded-cut attribution; no claim of external novelty certification or universal forbidden orders.
