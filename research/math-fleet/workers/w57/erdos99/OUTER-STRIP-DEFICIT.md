# Outer-strip deficit for the union of truncated Voronoi cells

2026-12-13. Supporting research, w57-erdos99-20261205 generation 5 observed; no foreground takeover. Written mathematics; not Lean or independent review.

## 1. Uniform boundary loss

Let A be any finite one-separated planar set with noncollinear convex hull K, perimeter P, and r=1/sqrt(3). Let U be the union of the closed radius-r disks centered at A. Then
    area(U) <= area(K)+(r-21/1000) P+pi*r^2+1/4.       (1)
This is a strict linear improvement on the outer parallel-body estimate. No global optimality or exact contact geometry is assumed.

Partition the oriented boundary edges of the convex polygon K into 12 consecutive chains, by their tangent directions in successive half-open sectors of width pi/6. Empty chains are allowed. On each chain of length L, projection onto the sector midpoint direction is strictly increasing with derivative at least cos(pi/12)>20/21 (the exact square check uses cos^2(pi/12)=(2+sqrt(3))/4). Thus the length of portions of that chain inside ANY disk of radius s is at most (21/10)s, even if disconnected: their projected coordinates lie in an interval of length 2s.

Consider an edge strip outside K, consisting of points z+t nu where z belongs to the relative interior of that hull edge, nu is its exterior unit normal and 0<t<r. These strips have disjoint interiors since z is the unique metric projection to K. At fixed t, put s=sqrt(r^2-t^2). If a disk centered at p in A covers z+t nu, then (z-p) dot nu>=0 and
    r^2 >= |z+t nu-p|^2 >= |z-p|^2+t^2.
Hence |z-p|<=s. For each site covering any offset segment belonging to a particular chain, choose a witness z on that chain. Distinct sites have witness points separated by at least 1-2s by the triangle inequality. For s<1/2 their ordered arclength coordinates therefore differ by at least 1-2s. There are at most L/(1-2s)+1 such sites (also valid for empty chains). The total covered length of the offset segments on that chain is at most (21/10)s times this count. Indeed the covering points project to portions of the original chain lying within the corresponding radius-s disks. Summing over chains yields uncovered strip length at height t at least
    P*(1-c*s/(1-2*s))-12*c*s,     c=21/10.
Only the straight edge strips are counted; uncovered sectors at hull vertices may be ignored. Integrate over s from 0 to 24/100 using t=sqrt(r^2-s^2), |dt/ds|=s/t. Throughout this interval 1/2<t<=r; hence sqrt(3)*s<=|dt/ds|<=2*s. The factor f(s)=1-c*s/(1-2*s) is positive and decreasing on the interval. On the j-th subinterval [a,b]=[(j-1)/100,j/100], a lower bound for the integrated P coefficient is (1732/1000)*(b^2-a^2)*f(b)/2; an upper bound for the integrated error is 12*c*b*(b^2-a^2). Sum j=1,...,24. Exact rational summation gives respectively >21/1000 and <1/4. Thus at least (21/1000)P-1/4 area of K+rB is outside U. Steiner's formula area(K+rB)=area(K)+rP+pi*r^2 proves (1).

## 2. Consequences for original optimizer arithmetic matching

Use the written seven-cap local inequality in SEVEN-CAP-ALL-EDGE-BUDGET.md (ffe14a8a8c3d9da8088ae6cd91a890a108498b06) and the written triangle incidence inequality in ALL-EDGE-CAP-BUDGET.md (090c7239cb0f1b9ae84fa9dc3c36a1d81eceec64). Let n=|A|, D=diam(A), a0=sqrt(3)/2, h=23/160, eps=8/D with D>=9600. Let B=sum(6-near degree), S=sum of squared-length excess over unordered near edges. The truncated Voronoi cells partition U up to null boundaries. The new global budget is
    a0*n+2h*(eps*B+S) <= area(K)+(r-beta)*P+pi*r^2+1/4
    <= pi*D^2/4+pi*(r-beta)*D+pi*r^2+1/4, beta=21/1000.
The last step is isodiametry and Cauchy's perimeter bound P<=pi D; r-beta>0. In fact the first bound also retains the actual hull area and perimeter deficits.

Assume A contains no exact unit triangle. Write m for maximum matching in the near-edge graph of irrational squared lengths or rational reduced denominator >Q>=1. The previous incidence theorem gives 3m>=n-B/2-Q*S. When Q eps>=1/2, joint absorption gives
    3m>=n-Q/(2h)*(area(K)+(r-beta)*P+pi*r^2+1/4-a0*n).
For an ORIGINAL global optimizer, n>=pi D^2/(2sqrt(3)) by triangular-lattice translation averaging. Collinear sets cannot be such optimizers at D>=9600, since then n<=D+1. Hence
    m/n >= (1-(Q/(h D))*(1-beta*sqrt(3)+r/D+1/(4*pi*r*D)))/3.
The parenthesized factor is <964/1000 for D>=9600: use sqrt(3)>1732/1000, r<1, pi>3, sqrt(3)<2. Exact checks prove the following strict bounds, each for a separate matching:
    Q=D/16: m>19n/100;
    Q=D/14: m>n/6;
    Q=D/10: m>n/10;
    Q=D/9: m>n/12;
    Q=D/8: m>n/19.
All edges lie in (1,1+8/D]. In particular the last row improves the previous 121D/1000 denominator cutoff to D/8, at the same diameter cutoff. This does not supersede the existing narrow-window formal theorem at D>=160.

## 3. Strict shortening

For ANY triangle-free one-separated set with D>=9600, suppose m<=n/12 at Q=D/10. If collinear, n<=D+1 and a triangular-lattice disk of diameter D-13/100 already has average count >n. Otherwise the new global budget implies
    n*(a0+2.15625/D) <= pi/4*(D^2+4(r-beta)D+4r^2+1/pi).
Set a=4.3125/sqrt(3), delta=13/100. The difference
    (D-delta)^2*(1+a/D) - (D^2+4(r-beta)D+4r^2+1/pi)
    = (a-2delta-4(r-beta))*D+delta^2-2delta*a-4r^2-1/pi+a*delta^2/D
is positive: the linear coefficient is >(0.3125/1.733)+4beta-2delta>0, and the constant is >-2delta*(4.3125/1.732)-4/3-1/3. The lower bound is positive at D=9600 (exact rational checks). Thus n<pi*(D-delta)^2/(2sqrt(3)). Translation averaging supplies n sites of the triangular lattice in a disk of diameter D-delta. Select exactly n; if minimum separation exceeds one, rescale down. This yields an actual strict competitor of diameter <=D-0.13, compared with D-0.085 previously.

The hypothesis is not known for arbitrary original optimizers. The remaining gap is exclusion of arbitrarily small positive irrational strain or an unconditional strict shortening. Neither this new outer-strip argument nor the inherited geometric incidence/local cap lemmas have new Lean acceptance. Root remains open.
