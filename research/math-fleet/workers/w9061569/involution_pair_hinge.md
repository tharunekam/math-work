# Involution pair spectral hinge: universal clipped-energy 1/5

This strengthens involution_covariance.md using the exact two-projection canonical form. It also moves the positive universal threshold past 1.4. Retain the notation of that note, including U=sign(A), P=P_H, R=UPU, T=min(F,gamma I), p,b,t,x,tau and sigma. In particular tr(PR)/N -> p^2, tr(T(P+R))=2tr(PT), 0<=T<=gamma I and tau=3/2-2x. No spectral integrality or regularity hypothesis.

## Exact finite projection hinge

Let m=rank(P)=rank(R), K=P+R, and let s_i in [0,1] be square roots of the m eigenvalues of PRP restricted to ran(P). For a square root strictly between zero and one, take its unit eigenvector v in ran(P). Then Rv=s^2 v+s sqrt(1-s^2) w, with w a unit vector in ker(P). Distinct v yield orthogonal w, by the projection identity R^2=R. On the resulting two-dimensional invariant block K has eigenvalues 1+s and 1-s. For s=0, the v lies in ran(P) intersect ker(R), with an equal number of vectors in ran(R) intersect ker(P) by equality of ranks, giving paired eigenvalues 1,1. For s=1, v lies in the intersection and contributes eigenvalue 2. All remaining vectors lie in the common kernel, of dimension N-2m+number of s=1. This proves the following exact identity, even when m>N/2:
  tr((I-(3/2)K)_+) = N-2m+sum_i max(0,3*s_i/2-1/2).
Indeed on a two-dimensional block only 1-s can contribute; an intersection dimension contributes zero but is accounted for by the compensating common-kernel dimension in the formula.

Pointwise max(0,3s/2-1/2)<=9s^2/8: the difference from the affine term equals (3s-2)^2/8 and 9s^2/8>=0. Also sum s_i^2=tr(PR). In the eigenbasis of K the diagonal of T belongs to [0,gamma], whether or not T commutes with K. Therefore
  tr(T) <= (3/2)tr(TK)+gamma tr((I-(3/2)K)_+)
        <= 3tr(PT)+gamma(N-2m+(9/8)tr(PR)).
Taking limits gives
  t <= 1*gamma(1-2p)+3b+(9/8)gamma*p^2.
The earlier trivial bound t<=gamma(1-p)+b remains valid.

## Uniform scalar optimization for 1<=gamma<=2

For x<0, E_gamma=tau-t>=3/2-gamma. Otherwise 0<=x<=1/2, p>=x, b<=p(1/2-x). The two bounds give
  E_gamma >= C + a*p - c*p^2
  E_gamma >= C + h*p
where C=3/2-gamma-2x, a=2gamma-3/2+3x, c=9gamma/8, h=gamma-1/2+x.
Set k=a/(2c). We have k>=x: a-2cx=2gamma-3/2+(3-9gamma/4)x>=0 on 1<=gamma<=2, 0<=x<=1/2, by checking the two endpoints in x. If p<=k, the quadratic a*p-c*p^2 is increasing on [x,k]. If p>=k, the linear h*p is increasing and at k dominates the quadratic, since
  h*k-(a*k-c*k^2)=k*(1/4-x/2)>=0.
Thus in either case
  E_gamma >= 3/2-gamma+(2gamma-7/2)*x+(3-9gamma/8)*x^2
           >= L(gamma)=(2gamma^2-19gamma+23)/(6*(8-3gamma)).
The second inequality is completing the square (3-9gamma/8)>0; for x<0 the same final bound holds since L<=3/2-gamma. Of course also E_gamma>=0.

In particular L(1)=1/5 (previous 7/50, then 13/80 in involution_covariance.md); L(7/5)=4/285. L is strictly positive for 1<=gamma<(19-sqrt(177))/4 = approximately 1.42397. The count of nonprincipal roots satisfying f_mu>gamma must have liminf r_gamma/d>=max(0,L(gamma))/sigma^2. At j=0, gamma=1 this is 4/45; at gamma=7/5 it is 16/2565. Any fixed finite set of quadratic factors with squared traces <=gamma has the same exception lower bound. All statements are necessary for actual C4-free graphs and do not establish unrestricted nonexistence. No explicit finite degree threshold.

The hinge identity uses the original graph's mixing through the limit tr(PR)/N=p^2; abstract pair matrices alone cannot certify graph realizability. The 7 InvolutionPairHinge.lean declarations support the scalar steps, not the complete projection canonical form or graph asymptotics. This supersedes the weaker 13/80 coefficient, but retains the independent centered covariance inequality and general fourth moment estimate as reusable constraints.
