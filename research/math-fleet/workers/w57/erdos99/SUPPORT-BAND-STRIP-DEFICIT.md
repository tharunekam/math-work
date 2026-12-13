# One-sided support bands strengthen the outer-strip deficit

2026-12-13. Supporting mathematics for w57-erdos99-20261205, generation 5 observed. Refines OUTER-STRIP-DEFICIT.md (6ae6f57d15022faa6f29dc8a2f6ce9224f5c5d23). No ownership change or Lean acceptance.

Let A, K, P, r, U be as in OUTER-STRIP-DEFICIT.md. For every finite one-separated A with noncollinear K, we now prove
    area(U) <= area(K)+(r-23/500)*P+pi*r^2+2.           (1)

Use the same 12 tangent-direction chains, oriented counterclockwise. On a nonempty chain choose horizontal axis e in the sector midpoint direction and vertical axis pointing to the left of e (interior side). The chain is a graph over an interval [u,v]; each edge tangent angle relative to e is in [-pi/12,pi/12]. For each edge j let ell_j(x) be the affine support line in these coordinates. All p in K satisfy p_y>=ell_j(p_x). Define g(x)=max_j ell_j(x) on the entire real line. The function g is Lipschitz with constant tan(pi/12); on [u,v] it equals the chain graph, since at a chain point its own support line attains the maximum. Thus extension beyond the endpoints introduces no endpoint exception.

At height t in an exterior edge strip put s=sqrt(r^2-t^2) and delta=r-t. A covering site p must satisfy |p-z|<=s for the associated edge point z, as before. More strongly, write d=(z-p) dot nu>=0 with nu the exterior unit normal of edge j. Since the normal distance from z+t nu to p is t+d, coverage implies d<=delta. If theta_j is the edge tangent angle, then p_y-ell_j(p_x)=d/cos(theta_j). Consequently
    0 <= p_y-g(p_x) <= delta/cos(pi/12)
for EVERY site covering some offset segment of this chain, even outside its projected interval. Their horizontal coordinates are all in [u-s,v+s].

For two such distinct sites with horizontal difference X>=0, subtract their graph-band representations. Their Euclidean distance is at most X sec(pi/12)+delta sec(pi/12), by the Lipschitz bound for g and the fact that the difference of two band heights is at most delta sec(pi/12). Thus separation forces X>=cos(pi/12)-delta. This is the new improvement over the witness-point spacing 1-2s. In particular their horizontal coordinates are distinct in the range used below. Since v-u<=L, the number of covering sites on a chain of length L is at most
    (L+2s)/(cos(pi/12)-delta)+1.
Each covers total length of its offset segments at most c*s, c=21/10, by the earlier monotone projection lemma on the original chain. The 12 chains therefore give uncovered straight-strip length at least
    P*(1-c*s/(C-delta))-12*c*s*(1+2s/(C-delta)), C=20/21.
Empty chains satisfy the same bound. This accounts only for strips with unique metric projection on edge interiors, and ignores uncovered corner sectors.

Integrate on 0<=s<=38/100. There t>2/5 and r+t>=1: the latter follows from s^2<=2r-1. Hence delta=s^2/(r+t)<=s^2, and 1732*s/1000 < |dt/ds| <= (5/2)*s for s>0. The factor f(s)=1-c*s/(C-s^2) is positive throughout this interval and decreasing. On each [a,b]=[(j-1)/100,j/100], j=1,...,38, a lower bound on the integrated P coefficient is
    (1732/1000)*(b^2-a^2)*f(b)/2,
and an upper bound on the integrated error is
    (5/4)*(b^2-a^2)*12*c*b*(1+2*b/(C-b^2)).
Their exact rational sums exceed 23/500 and are below 2 respectively. Thus at least (23/500)P-2 area of K+rB is uncovered. Steiner's formula gives (1).

## Original optimizer consequence

Retain all the hypotheses and notation of OUTER-STRIP-DEFICIT.md and its inherited seven-cap and incidence lemmas. Put beta=23/500. Joint absorption now gives
    3m >= n-Q/(2h)*(area(K)+(r-beta)*P+pi*r^2+2-a0*n).
In an original global optimizer of diameter D>=9600, n>=pi*D^2/(2sqrt(3)) and the hull is noncollinear. Since P<=pi D and area(K)<=pi D^2/4,
    m/n >= (1-(Q/(h D))*(1-beta*sqrt(3)+r/D+2/(pi*r*D)))/3.
The factor is <921/1000 for D>=9600, by sqrt(3)>1.732, r<1, sqrt(3)<2, pi>3. With eps=8/D, each separate matching row satisfies Q eps>=1/2:
    Q=D/16:        m>199n/1000;
    Q=D/14:        m>9n/50;
    Q=D/10:        m>n/9;
    Q=D/9:         m>n/11;
    Q=D/8:         m>n/16;
    Q=131D/1000:   m>n/19.
All edges are original, strictly nonunit, with lengths <=1+8/D and irrational squared lengths or reduced rational denominators exceeding that row's Q. This improves the previous written D/8 denominator threshold at the n/19 matching density; the native D>=160 narrow-window result remains distinct.

## Conditional strict shortening

Under the same matching hypothesis m<=n/12 at Q=D/10 for ANY triangle-free one-separated configuration with D>=9600, the new budget implies
    n*(a0+2.15625/D) <= pi/4*(D^2+4(r-beta)D+4r^2+8/pi).
Set a=4.3125/sqrt(3) and x=9/50. Subtract the right polynomial from (D-x)^2*(1+a/D). The linear coefficient is (a-4(r-beta)-2x) > 0.3125/1.733+4beta-2x > 0. The constant is > -2x*(4.3125/1.732)-4/3-8/3. Exact rational calculation gives a strictly positive lower bound at D=9600 and hence beyond. Translation averaging then produces exactly n one-separated sites with diameter <=D-0.18, rescaling down to min distance 1 if necessary. The collinear case satisfies n<=D+1 and is directly shortened by the same disk average. No assumption of optimality of the starting configuration is used in this conditional construction.

The missing step remains a bound on the arithmetic-exception matching for arbitrary original optimizers, or an unconditional way to eliminate arbitrarily small positive irrational strains. The geometric statements here are written mathematics only, using earlier written inputs; no independent review or new kernel acceptance.
