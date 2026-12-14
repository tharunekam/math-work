# Tilted projection hinge: universal energy 207/1000 and threshold 143/100

Disjoint continuation of the previous induced fourth moment note, based on current worker head c6cc3500907a0598063645c5a267310af3543343. Preserve W103's existing reduction and attribution. No root proof or external novelty claim.

## Statement

At every fixed j>=0, eta in {0,1}, along any growing sequence of actual simple C4-free graphs of minimum degree >=d at order N=(d+j)^2+floor((d+j)/2)+eta, keep F, T=min(F,gamma I), high-coordinate projection P, U=sign(A), R=UPU, p=lim rank(P)/N, b=lim tr(PT)/N, t=lim tr(T)/N, x=lim(alpha-j), tau=3/2-2x and E_gamma=tau-t from involution_fourth.md and its predecessors. The eigenvalues of F are (d-mu^2)^2/d off the principal mode and zero on it. Pass to subsequences as in the earlier proofs. Then
  liminf E_1 >= 207/1000,
  liminf E_(143/100) >= 1/400.
More generally for 1<=gamma<=143/100,
  liminf E_gamma >= [(207/1000)(143/100-gamma)+(1/400)(gamma-1)]/(43/100).
This improves the previous 51/250 coefficient and moves the strictly positive range past the old endpoint (19-sqrt(177))/4. The count of nonprincipal eigenvalues with f_mu>gamma, or the residual multiplicity of any fixed finite family of quadratic factors with squared traces <=gamma, has liminf r/d at least this lower bound divided by (2j+3/2)^2. At the nearest bands this is 23/250 for gamma=1 and 1/900 for gamma=143/100. These are restrictions on all actual graph spectra, not universal forbidden orders.

## New tilted majorant

For any c>=1 the equal-rank projection block decomposition gives, exactly,
  tr((I-c(P+R))_+) = N-2m+sum_i (c*s_i-c+1)_+,
where m=rank(P) and s_i are the singular values of PUP on ran(P). This accounts for intersection dimensions s_i=1 and perpendicular blocks s_i=0, even when 2m>N. Since T commutes with U, tr(T(P+R))=2tr(PT), and 0<=T<=gamma I gives
  tr(T) <= 2c tr(PT)+gamma tr((I-c(P+R))_+).

There is a one-parameter rational family of sharp-at-two-points quartic majorants. For a real parameter 0<v<=1, set
  A=(3v^2+2v+1)/(v(3v+2)), c=2(v+1)^2/(3v+2).
Here A>=1 and c>=1. For 0<=s<=1,
  A s^2+(1-A)s^4-(c*s-c+1)
   =(1-s)(s-v)^2(s+2v+1)/(v(3v+2))>=0.
The quartic itself is nonnegative, as A s^2+(1-A)s^4>=s^2. Thus the same majorizes the positive part. In particular v=2/3 gives c=25/18, A=11/8, A-1=3/8, and the exact gap is (1-s)(3s-2)^2(3s+7)/72. This tilt differs from the prior c=3/2, single interior contact majorant. Equality in the hinge pointwise occurs only at s=0,2/3,1.

The original graph fourth-moment calculation from involution_fourth.md gives sum_i s_i^2/N -> p^2 and sum_i s_i^4/N -> p^3(2-p). Substitution yields
  t <= gamma(1-2p)+(25/9)b+gamma[(11/8)p^2-(3/8)p^3(2-p)].
This uses actual C4-free induced adjacency fourth moments, not an assumed abstract spectrum.

## Uniform scalar certificate

For x<0, E_gamma>=3/2-gamma, enough for both endpoints and their affine interpolant. Otherwise 0<=x<=1/2, x<=p<=1, b<=p(1/2-x). The new hinge and the trivial low-class trace bound give
  E_gamma >= C+H(p),
  E_gamma >= C+h*p,
where
  C=3/2-gamma-2x, h=gamma-1/2+x,
  H(p)=(2gamma-25/18+25x/9)p-(11/8)gamma p^2+(3/8)gamma p^3(2-p).

If p>=x+1/4, h>=0 and the second inequality is at least C+h(x+1/4). At gamma=1 this is 5/8-5x/4+x^2>=1/4, by (1/2-x)(3/4-x)>=0. At gamma=143/100 it is (x-41/100)^2+84/625. Both exceed the desired endpoints.

If x<=p<=x+1/4, H is concave, because for q>=p,
  H'(p)-H'(q) = gamma(q-p)[11/4-(3/8)(6(p+q)-4(p^2+pq+q^2))]>=0;
the bracket is positive since 3-(6(p+q)-4(p^2+pq+q^2))=3(p+q-1)^2+(p-q)^2. At q=x+1/4,
  H'(q)=183gamma/128-25/18+(25/9-61gamma/32)x+gamma*x^2(9/8-3x/2)>=0
for 1<=gamma<=143/100, 0<=x<=1/2. Thus H(p)>=H(x). This is an ordinary finite polynomial monotonicity argument by the mean value theorem.

For gamma=1 let y=x-2/5. The exact difference C+H(x)-207/1000 is
  -3y^4/8+3y^3/20+3497y^2/1800-y/375+13/45000.
Since |y|<=2/5, this is >=9y^2/5-y/375+13/45000>0, by completing the square around y=1/1350.

For gamma=143/100 let y=x-1/4. The exact difference C+H(x)-1/400 is
  -429y^4/800+429y^3/800+81493y^2/57600+569y/12800+1219/1843200.
Since |y|<=1/4, this is >=6y^2/5+569y/12800+1219/1843200>0, completing the square around y=-569/30720.

For each fixed x,p the applicable bound C+H(x) or C+h(x+1/4) is affine in gamma, so endpoint interpolation is legitimate; this is not an assertion that the convex positive-part energy itself lies above its chord. This proves the stated asymptotic graph restrictions. The full graph spectral transfer uses the previous notes and is mathematical rather than end-to-end Lean formalized.

## Boundary

The scalar feasible profile x=p=2/5, b=1/25 previously allowed excess energy 41/200. It is rejected by the new tilted bound, which requires E_1>=C+H(x), with exact expression 1/2-(25/18)(2/5)+(101/72)(2/5)^2+(3/8)(2/5)^3(8/5), which is 9328/45000=0.207288888... . No assertion of graph realization is made. A scalar profile with t=49/100, E_1=21/100 still passes the new tilted and old hinge constraints at the same x,p,b, so a new incidence condition remains necessary.

The strict pinned checker is for seven finite scalar declarations only. No canonical prize submission is justified.
