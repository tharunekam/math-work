# Exact support-band spacing: stronger boundary loss

2026-12-13. Supporting work for w57, generation 5 observed. Written geometry and exact rational arithmetic only; not a new Lean acceptance. Refines SUPPORT-BAND-STRIP-DEFICIT.md (5c092ca908c6e2855a3fe5284c38235a70fa765d) and HULL-SITE-CAP-RESIDUAL.md (2092748f6736d4c345b46f481ab7dc22f6a22fac; refer to commit for exact path).

## 1. Unconditional boundary estimate

For any finite one-separated planar set A with noncollinear convex hull K, perimeter P, r=1/sqrt(3), and U=union of its radius-r disks, we prove
    area(U) <= area(K)+(r-787/10000) P+pi*r^2+19.

Partition the counterclockwise directed hull edges into N=64 consecutive tangent sectors of width 2pi/N, using half-open sectors, and choose midpoint direction as horizontal axis on each nonempty chain. Write alpha=pi/N, C0=cos(alpha), A0=sin(alpha). All chain edges are graphs with positive horizontal tangent component >=C0. Define g(x) as the maximum of the affine supporting lines of the chain, as in the prior support-band proof. It agrees with the chain on its projected interval [u,v], and is tan(alpha)-Lipschitz on the whole real axis. The following estimates also cover sites beyond the projected interval.

At outward strip height t in (0,r), put s=sqrt(r^2-t^2), delta=r-t. If p covers z+t nu for an edge interior point z and its outward normal nu, then (z-p) dot nu>=0. Expanding distance squared shows |p-z|<=s and (z-p) dot nu<=delta. Thus p_x in [u-s,v+s] and 0<=p_y-g(p_x)<=delta/C0. For two distinct covering sites with horizontal difference X>=0, the difference in heights is at most tan(alpha) X+delta/C0 (absolute value). By separation,
    1 <= X^2+(tan(alpha) X+delta/C0)^2
      = (X+A0 delta)^2/C0^2+delta^2.
Consequently, for delta<1,
    X >= C0 sqrt(1-delta^2)-A0 delta.
This exact quadratic spacing replaces the previous linear triangle-inequality estimate C0-delta.

Use rational A1=22/(7N), C1=1-A1^2/2, c1=2/C1. The elementary trig inequalities sin(alpha)<=alpha<A1 and cos(alpha)>=1-alpha^2/2>C1 imply horizontal spacing >=h(s)=C1 sqrt(1-delta^2)-A1 delta. On a chain of length L, at most (L+2s)/h(s)+1 sites can cover any straight strip segment at height t, when h(s)>0. Each covers total length at most c1*s: the original edge points lie within horizontal interval [p_x-s,p_x+s], chain projections of edges have disjoint interiors, and arclength <=dx/C1. Offset edges have the same length. Thus across all chains the uncovered straight-strip length is at least
    P*(1-c1*s/h(s))-N*c1*s*(1+2s/h(s)).
Corner sectors are ignored; outer edge strips are disjoint in area by uniqueness of convex metric projection. Integrate in t using |dt/ds|=s/t on s in [0,476/1000]. Negative lower bounds at any height are harmless.

For exact integration bounds, on [a,b]=[(j-1)/1000,j/1000] let down(y)=floor(10^6 sqrt(y))/10^6, t_upper=down(1/3-a^2)+10^-6, t_lower=down(1/3-b^2), d=b^2/(down(1/3)+t_lower), H=C1 down(1-d^2)-A1*d. These are rational; t_lower<=t<=t_upper, delta=s^2/(r+t)<=d, h(s)>=H. The checker verifies H>0, t_lower>0, f=1-c1*b/H>0 on every interval. The contribution to the P coefficient is at least (b^2-a^2) f/(2 t_upper), and the error at most (b^2-a^2) N c1 b(1+2b/H)/(2 t_lower). Summing 476 terms exactly gives coefficient >0.0787 and error <19 (integer-scaled bounds 78777/10^6 and 18948834/10^6). Hence at least 0.0787 P-19 area of K+rB is uncovered. Steiner's formula proves the claim. No regular boundary spacing or assumption of optimality.

## 2. Arithmetic matching implications, conditional on inherited geometric interfaces

Retain the definitions and proved-written local estimates of 2092748f6736d4c345b46f481ab7dc22f6a22fac: a0=sqrt(3)/2, c=23/80, h=c/2, gamma=599/10000, near degree deficit B, total squared gap S, hull sites b_H. Replace beta by 787/10000 and additive 2 by 19 in the global area inequality. For a triangle-free original global optimizer D>=9600, eps=8/D, b_H>=D from the original diameter-chord theorem, and n>=pi D^2/(2sqrt(3)). The inherited triangle-incidence and Tutte-Berge bound is 3m>=n-B/2-QS for the high denominator/irrational strictly nonunit near-edge graph. For Q eps>=1/2, simultaneous absorption gives
    3m/n >= 1-Q/(h D) * f(D)+Q Delta/(c n),
where Delta=pi D^2/4-area(K)+(r-beta)(pi D-P)>=0,
    f(D)=1-beta sqrt(3)-gamma sqrt(3)/pi+r/D+19/(pi r D).
Using sqrt(3)>1.732, sqrt(3)<2, pi<22/7, pi>3, r<1 gives f(D)<0.8322 for D>=9600. Exact rational checks give the following separate guarantees:
    Q=D/16: m>53n/250;
    Q=D/14: m>39n/200;
    Q=D/10: m>7n/50;
    Q=D/9: m>59n/500;
    Q=D/8: m>23n/250;
    Q=29D/200: m>n/19.
Every matched original edge is in (1,1+8/D] and squared distance irrational or rational with reduced denominator >Q. These improvements rely on prior written geometry and do not replace the native D>=160 result.

## 3. Conditional strict shortening

For any triangle-free configuration D>=9600 with b_H>=D and m<=n/12 at Q=D/10, the same inherited incidence bound and new budget imply
    n*(a0+2.15625/D) <= pi/4*[D^2+4(r-beta-gamma/pi)D+4r^2+76/pi].
Set a=4.3125/sqrt(3), x=0.28. The difference between (D-x)^2*(1+a/D) and the bracket is
    [a-4(r-beta-gamma/pi)-2x]*D+x^2-2ax-4r^2-76/pi+a*x^2/D.
The coefficient exceeds (5/16)/1.733+4beta+4gamma/(22/7)-2x>0. The constant exceeds -2x*(4.3125/1.732)-4/3-76/3. Rational checking gives a positive combined lower bound (>80) already at D=9600. Hence n<pi(D-0.28)^2/(2sqrt(3)); translation averaging a unit triangular lattice in the disk of diameter D-0.28, selecting n points and scaling down if necessary, yields a strict competitor. The boundary-count hypothesis is automatic for original triangle-free global optimizers under the inherited native chord result; the matching upper bound is not.

The unrestricted root is open. This is a boundary-budget improvement, not an exclusion of arbitrary small positive irrational strains. No independent review or Lean proof of this geometry is claimed.
