# Exact Fourier criterion and sharp rank-five local threshold for weighted cyclic star edits

W67 generation 7, independent lower-construction strand. This concerns the fixed heavy-root edited cyclic family, not a global upper bound, exact root, literature priority claim, or Lean verdict. It extends cyclic-coprime-mass-instability.md.

Let m=r-1>=4, q=k-1>m, and F be the homogeneous edited missing-word polynomial already defined in cyclic-coprime-mass-instability.md. At fixed total mass q, the limiting present density is 1-F(x)/q^r. Its first variation at uniform masses vanishes. The previous derivation gives F''(1;v)=r*m*(m^(m-2) W-D) for a real zero-sum direction v, with W=sum_j(sum_{h=0}^{m-1}v_{j+h})^2 and D=(m-1)(m-3)C_0+2(sum_{d=1}^{m-2}C_d-C_m), where C_d=sum_j v_j v_{j+d}.

## Fourier diagonalization

All quadratic forms here are circulant. For a nonconstant Fourier mode with theta=2*pi*l/q, 1<=l<q, the ratio C_d/C_0 for a real cosine (or sine, if nonzero) is cos(d theta), by the finite geometric sum. The formula also holds for the real alternating mode theta=pi. The window operator multiplies a complex mode by sum_{h=0}^{m-1}exp(i*h*theta), so W/C_0=|sum exp(i*h*theta)|^2=sin^2(m theta/2)/sin^2(theta/2). The real Fourier subspaces are orthogonal and span the zero-sum tangent space (again by the finite geometric sum). Thus the exact sign criterion is the symbol
    S_m(theta)=(m-1)(m-3)+2(sum_{d=1}^{m-2}cos(d theta)-cos(m theta))
        -m^(m-2)*sin^2(m theta/2)/sin^2(theta/2).
There is a negative Hessian direction iff some S_m(theta)>0; if every symbol is strictly negative then the uniform masses strictly locally minimize F, by Taylor's theorem on the zero-sum space. In the positive-symbol case a sufficiently small real step improves F. By continuity and density of rational points on the fixed-total hyperplane, a rational positive mass profile does so too, realized by scaling integer fibre sizes. Zero symbols alone would not decide higher-order stability.

## Sharp rank-five dichotomy

For m=4 put x=cos(theta), y=x+1. The Chebyshev identities give W/C_0=8*x^2*(x+1) and
    S_4=-16*x^4-128*x^3-108*x^2+2*x-1
       =1-102*y+180*y^2-64*y^3-16*y^4.
If q is even, the alternating mode gives S_4(pi)=1>0.
If q is odd and q>=23, choose l=(q-1)/2. Then y=1-cos(pi/q)<=pi^2/(2*q^2)<5/529. For 0<=y<=1, 180-64*y-16*y^2>0; hence S_4>=1-102*y>1-510/529>0.

Conversely for odd 5<=q<=21 every mode satisfies y>=1-cos(pi/21)>1/90. The last strict bound follows from pi>3.14 and monotonicity of 1-cos(t), then the alternating Taylor bound at t=157/1050: t^2/2-t^4/24>1/90 (exact rational replay). If 1/90<=y<=1/20, then S_4<=1-93*y<0, because 180*y^2<=9*y. For -19/20<=x<=0, the polynomial is -x^2*(16*x^2+128*x+108)+2*x-1<0, since the bracket is increasing and positive there. For 0<=x<=1 the two high powers are nonpositive and -108*x^2+2*x-1<0 by its negative discriminant. This exhausts all modes. Consequently in rank five the edited balanced construction has a strictly improving arbitrarily small unequal-mass perturbation exactly for even q or odd q>=23. For odd q<=21 it is a strict local optimum within the fixed edited family. This does not rule out distant mass profiles or different edits.

## Improved all-rank sufficient range

For m>=5 put B=(m-1)(m-3)-3>0 and L=m^2-m+2. Choose theta0=2*pi*floor(m/2)/m and a Fourier mode theta nearest to theta0, so |theta-theta0|<=pi/q. The first two terms of S_m, denoted Dsym, have value (m-1)(m-3)-4-2*cos(theta0)>=B at theta0, by the full m-root geometric sum and cos(theta0)<=-1/2. Their derivative has absolute value at most 2*(sum_{d=1}^{m-2}d+m)=L. For q>m, theta lies in [pi/2,3*pi/2], so sin^2(theta/2)>=1/2, and |sin(m*theta/2)|<=m*pi/(2*q). Therefore
    Dsym(theta)>=B-L*pi/q,
    m^(m-2)*Wsym(theta)<=m^m*pi^2/(2*q^2).
In particular the two explicit integer conditions q*B>=8*L and q^2*B>10*m^m imply S_m(theta)>0 (using pi<4 and pi^2<10). They improve the growth rate of the earlier signed-pair sufficient threshold from order m^(m-3) to order m^(m/2-1) as m grows. This is a sufficient, not necessary, parameter range; no coprimality assumption is required. For m=5 it covers q>=80, whereas the prior sufficient signed-pair threshold required roughly q>=126. Small parameter improvements can occur far below either bound.

## Exact rational examples and replay

The companion replay evaluates the canonical missing polynomial and edit correction at five explicit integer mass assignments N=s+v (all positive, sum=q*s). The vectors were chosen by approximate cosine search, but the witnesses and every reported density use exact BigInt arithmetic, not floating-point eigenvalues. The exact examples are:

- (k,r)=(24,5): d(k,r)>=93383821346539156825/93467654535726332392. Gain over balanced edited bound: 5971864578980/373870618142905329568. Scale 566; v=(104,-99,96,-92,85,-78,68,-58,46,-33,20,-7,-7,20,-33,46,-58,68,-78,85,-92,96,-99).
- (k,r)=(26,5): d(k,r)>=174556822990491413/174669033318750000. Gain over balanced edited bound: 3750868606350/26200354997812500000. Scale 306; v=(100,-99,97,-93,88,-81,73,-64,54,-43,31,-19,6,6,-19,31,-43,54,-64,73,-81,88,-93,97,-99).
- (k,r)=(18,6): d(k,r)>=75588133388334548235/75754031494661131249. Gain over balanced edited bound: 190661797869027/75754031494661131249. Scale 121; v=(98,-85,45,9,-60,93,-98,74,-27,-27,74,-98,93,-60,9,45,-85).
- (k,r)=(19,6): d(k,r)>=2960265963058116659/2965136915471973264. Gain over balanced edited bound: 504408762346734/106744928956991037504. Scale 121; v=(100,-77,17,50,-94,94,-50,-17,77,-100,77,-17,-50,94,-94,50,17,-77).
- (k,r)=(23,6): d(k,r)>=88905149365526383401/88958677015875703696. Gain over balanced edited bound: 827804410833226/355834708063502814784. Scale 121; v=(100,-84,42,14,-65,96,-96,65,-14,-42,84,-100,84,-42,-14,65,-96,96,-65,14,42,-84).

The first strictly improves the prior explicit q=23 bound. All five satisfy the exact D>m^(m-2)W criterion and improve the balanced edited construction. The exact finite replay checks the two polynomial identities, two rational threshold inequalities, five explicit profiles and 3066 canonical weighted window terms. The analytic Fourier argument is not yet formalized in Lean. Registered root IN_PROGRESS.
