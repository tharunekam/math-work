# Hull-site cap residual and original terminal budget

2026-12-13. Support result for w57-erdos99-20261205, generation 5 observed, no ownership change. Written mathematics; not Lean-verified or independently reviewed. Inputs: SEVEN-CAP-ALL-EDGE-BUDGET.md (ffe14a8a8c3d9da8088ae6cd91a890a108498b06), SUPPORT-BAND-STRIP-DEFICIT.md (5c092ca908c6e2855a3fe5284c38235a70fa765d), the earlier geometric Tutte--Berge and all-edge Euler incidence bounds. The original connected core diameter count was verified in native 47478956837; its theorem, combined with the planar diameter graph edge bound, is used only to deduce the original terminal count.

## 1. Separate hull charge, without weakening any bulk strain term

Let A be finite one-separated, with noncollinear convex hull K of perimeter P and diameter D. Write r=1/sqrt(3), a0=sqrt(3)/2, c=23/80, h=c/2, beta=23/500, gamma=599/10000. Let b_H be the number of original sites on the boundary of K, including sites in the relative interiors of sides. For 0<eps<=1/1200 let H be the near graph (distances at most 1+eps), B=sum_p(6-deg_H(p)), S=sum_{e in E(H)} (|e|^2-1). The previous truncated Voronoi and exterior strip arguments give

    a0 n + c eps B + c S + gamma b_H
       <= area(K)+(r-beta)P+pi r^2+2.                 (1)

Here the new term gamma b_H is genuinely additional, not a replacement for the old missing-degree or strain budget.

Proof of the new term: fix any original boundary site p and a supporting line through it. Every vector to another original site lies in the corresponding closed half-plane. A cap neighbor has radius a in [1,2/sqrt(3)]. If two cap neighbors have radii a,b in this interval and smaller angle theta at p, the cosine rule gives cos(theta)<=(a^2+b^2-1)/(2ab). This expression increases in either radius throughout the interval (for example its partial derivative in a is (a^2-b^2+1)/(2a^2 b)>0 since a^2>=1 and b^2<=4/3). Its maximum is 5/8, strictly less than cos(pi/4). Hence every angular gap between consecutive cap neighbors in the supporting semicircle is >pi/4. Five neighbors would require four such gaps, of total width >pi. Thus there are at most four cap neighbors.

Write C(x) for the radius-r disk cap area cut off by a neighbor of squared radius x. The earlier seven-cap proof pads any list of at most six cap neighbors to six with empty caps. It charges h(x-1) for each near cap, and c eps for each other cap including a padded cap. At a boundary site at least two padded caps exist. The exact deficit of each padded cap is C(1)=(pi/3-a0)/6. Instead of charging only c eps, keep the difference. The extra total at p is at least 2(C(1)-c eps) >= pi/9-sqrt(3)/6-2c/1200 > gamma, using 3.14159<pi and sqrt(3)<1.73206. The same local estimate without the extra term remains valid at every other site. Summing, each near edge contributes twice, giving a0 n+c eps B+c S+gamma b_H <= area(U), where U is the union of the radius-r disks (the truncated cells partition it up to area-zero boundaries). The earlier support-band theorem supplies the upper bound on area(U) in (1). No double count of missing caps and outer-strip loss: they are on opposite sides of this area(U) inequality.

Define the actual convex-hull deficit
    Delta = (pi D^2/4-area(K))+(r-beta)(pi D-P) >= 0,
by the isodiametric and perimeter bounds. Equation (1) is equivalently
    a0 n+c(eps B+S)+gamma b_H+Delta
        <= pi D^2/4+pi(r-beta)D+pi r^2+2.           (2)

## 2. Original arithmetic matching with the actual hull deficit

Assume A contains no unit equilateral triangle. For Q>0, let m be the maximum matching size of original near edges of strictly positive squared gap that are irrational or rational of reduced denominator >Q. The previous near-triangle Euler and geometric Tutte--Berge bounds give 3m>=n-B/2-QS. If Q eps>=1/2, then c(eps B+S)>=(c/Q)(n-3m). Hence, without any optimality assumption,
    a0 n+(c/Q)(n-3m)+gamma b_H+Delta
        <= pi D^2/4+pi(r-beta)D+pi r^2+2.           (3)

Now suppose A is an ORIGINAL global optimizer, D>=9600 and eps=8/D. Triangular-lattice translation averaging gives n>=pi D^2/(2sqrt(3)). The verified original connected-core diameter-count theorem yields at least ceil(D) distinct unordered diameter pairs in A. The classical planar diameter graph bound (number of edges <= number of nonisolated vertices) applied to the set of their endpoints gives at least ceil(D) distinct original terminals, all on the boundary of K. (A terminal p with partner q is strictly exposed by p-q, by expanding |x-q|^2<=D^2 for x != p.) Thus b_H>=D. Substituting these facts in (3), and retaining Delta, gives

    3m/n >= 1 - Q/(h D) * f(D) + Q Delta/(c n),
    f(D)=1-beta sqrt(3)-gamma sqrt(3)/pi
                  +r/D+2/(pi r D).

The exact rational upper bound on f(D) for D>=9600 is <0.888, using sqrt(3)>1.732, sqrt(3)<2, pi<22/7, pi>3, r<1. Consequently the following separate matching guarantees hold in the ORIGINAL configuration:
    Q=D/16: m> 51 n/250;
    Q=D/14: m> 93 n/500;
    Q=D/10: m> n/8;
    Q=D/9: m> n/10;
    Q=D/8: m> 3n/40;
    Q=17 D/125: m> n/19.
All choices satisfy Q eps>=1/2. Every edge lies in (1,1+8/D], is strictly nonunit, and excludes all rational squared-length denominators <= Q. The earlier native D>=160 theorem remains distinct; the stronger constants and geometry here are written only. The Delta term in the stronger formula is nonnegative and can further improve any row when actual hull area or perimeter losses are measured.

## 3. Constructive strict shortening under a boundary and matching hypothesis

For ANY triangle-free one-separated configuration of D>=9600 with b_H>=D (not assumed globally optimal), choose eps=8/D, Q=D/10. If m<=n/12, (3) implies
    n*(a0+2.15625/D) <= pi/4*[D^2+4(r-beta-gamma/pi)D+4r^2+8/pi].
Put a=4.3125/sqrt(3), x=21/100. The difference between (D-x)^2*(1+a/D) and the bracket is
    [a-4(r-beta-gamma/pi)-2x] D
      + x^2-2ax-4r^2-8/pi + a x^2/D.
The coefficient is > (5/16)/1.733+4beta+4gamma/(22/7)-2x >0. The constant is > -2x*(4.3125/1.732)-4/3-8/3. Their rational lower bounds already give a positive difference at D=9600, hence at every larger D. Therefore n < pi (D-x)^2/(2sqrt(3)). A translated unit triangular lattice in a disk of diameter D-x has at least n points for some translate by area averaging; select exactly n, and if necessary rescale down to minimum distance 1. This constructs a strict competitor with diameter <=D-0.21. The original optimizer case automatically satisfies b_H>=D by the verified diameter count and has noncollinear hull (collinear capacity <=D+1 contradicts the population bound).

The root remains open. The required bound on m is not established for arbitrary optimizers. In particular arbitrarily small positive irrational strains are not excluded, and the explicit shortening theorem is conditional. No new native proof or independent review claimed.