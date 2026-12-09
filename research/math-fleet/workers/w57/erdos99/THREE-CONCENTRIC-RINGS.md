# Three concentric unit rings (or two with a larger order gap) exclude global optimality

December 7 UTC, generation 2. Written mathematical deduction, not Lean-checked. This improves FIVE-CONCENTRIC-RINGS.md by exploiting the integral polygon orders twice: first the near-coincidence of angular grids, then the discrete possible radial spacings. No lattice restriction on the arbitrary inner core.

## Statement

Let A be a finite one-separated plane configuration. Suppose it contains k complete concentric regular unit-side polygons with strictly decreasing radii R=R1>...>Rk, consecutive gaps at most 1.5, and outer odd order m1 whose diameter equals D=diam A. Assume R>=1000. Either of these conditions suffices for a strict same-cardinality improvement:

* k=3 (no further condition on the orders).
* k=2 and m1-m2>=9.

There exists a one-separated competitor with exactly |A| sites, attained minimum distance one, and diameter <=2R-.01 < D-.009. This says nothing about arbitrary configurations without these complete shells.

## Discrete radial gap

For x>=40 put f(x)=1/(2 sin(pi/x)). A regular unit-side polygon of order m has radius f(m). Different radii give different integer orders. We have
  f'(x)=pi cos(pi/x)/(2 x^2 sin(pi/x)^2).
For x>=40, t=pi/x<.08. Using sin t<=t, cos t>=1-t^2/2, and sin t>=t(1-t^2/6), one obtains
  .158 < f'(x) < .16.
Indeed the lower bound (1-.08^2/2)/(2*pi)>.158 follows from pi<22/7, and the upper bound 1/[2*pi*(1-.08^2/6)^2]<.16 follows from pi>3.14. Since f(m)<=m/4 for m>=2, the radii >=R-3>=997 imply orders >=3988, well within this range.

For any consecutive pair u>v>=997, the gap is at least .99 by the arithmetic-grid argument from FIVE-CONCENTRIC-RINGS.md (reproduced here for independence). If u-v>=1 it is immediate. Otherwise the old weaker derivative lower bound >1/8 forces order difference <8, hence gcd(m,l)<=7. The angular differences of vertices form a translate of the grid of order lcm(m,l), so some pair has angular difference modulo 2pi at most 7pi/(ml). Its squared separation is at most (u-v)^2+uv*(7pi/(ml))^2 <=(u-v)^2+49pi^2/(256uv), as ml>=16uv. One-separation gives (u-v)^2>=1-49pi^2/(256uv)>.99^2.

Now the sharper derivative upper bound <.16 forces each order difference >=7: if the difference were <=6, the gap would be <.96, contradicting .99. The sharper lower bound implies the radial gap is >7*.158=1.106>1.1. If the order difference is >=9 the gap is >1.422>1.42. These estimates are independent of the relative polygon phases.

## Core confinement

The outer ring and its full diameter force all sites into radius R (opposite-ray argument in FIVE-CONCENTRIC-RINGS.md). For any specified ring of radius u>=997, a nonring site of radius r<=u+1.5 has a ring vertex at squared distance at most
  (r-u)^2+(r/u)/(4 cos(pi/(2m))^2).
The second summand is <.29 (indeed u>=10 suffices). Separation thus forces |r-u|>.84. No extra point can lie in any annulus of width <=1.5 between specified consecutive rings, nor on a specified circle. For r<=u the summand is <1/(4*.995), forcing |r-u|>.86. Therefore the entire core, with no assumptions on its arrangement, lies within radius R-a, where a=3.06 for three shells (2*1.1+.86), or a=2.28 for the two shells of order difference >=9 (1.42+.86).

## Exact cardinality comparison

Use the same classical Oler inequality and triangular-lattice averaging as FIVE-CONCENTRIC-RINGS.md, with kappa=pi/(2 sqrt(3)). The number of sites is at most
  U=2k*pi*R + 4*kappa*(R-a)^2 + pi*(R-a)+1.
The first term bounds the total ring populations because sin(pi/m)<=pi/m implies m<=2pi*f(m). The other terms bound the arbitrary core by area and perimeter.

A triangular-lattice translate has at least kappa*s^2 sites in a disk of diameter s=2R-.01 by averaging over a fundamental cell. The surplus over U is
  pi*[(4a-.02)/sqrt(3)-(2k+1)]*R
   + kappa*.0001-4*kappa*a^2+pi*a-1.
For (k,a)=(3,3.06), the linear coefficient is >.14 using sqrt(3)<1.733 and pi>3. For (2,2.28), it is >.7 by the same bounds. In both cases the constant is >-39 since kappa<1 and a<=3.06. Hence the surplus is strictly positive for R>=1000. Select exactly |A| sites from this lattice translate. Normalize by their attained minimum distance if it exceeds one, which only decreases diameter. The odd outer ring has 4R^2-D^2<=1, so 2R-D<=1/(2R)<=.0005. Consequently s<D-.009.

External input: Oler inequality, as attributed in FIVE-CONCENTRIC-RINGS.md to Folkman and Graham, Canadian Mathematical Bulletin 12 (1969), 745–752, DOI 10.4153/CMB-1969-096-7. Lattice averaging is the elementary fundamental-cell integral. These estimates and the shell comparison are not Lean-verified. The one-ring arbitrary-core case and nonregular boundaries remain unresolved. The proof establishes no shell hypotheses from actual global optimality; it is a restricted exclusion, not the root theorem.
