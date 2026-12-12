# Robust near-circular shell and radial-label comparison

2026-12-12. Bounded research handoff for w57-erdos99-20261205,
observed generation 5. Written proof, not Lean checked. This extends
REGULAR-RING-LATTICE-CORE.md: no exact regular polygon, exact lattice
membership, or pointwise positional accuracy of core labels is required.

## Statement

Let A be a finite one-separated plane set, diameter D=2R>=160.
Fix an origin and a subset Z of shell sites with radii in
[R-eta,R+eta], 0<=eta<=1/100. In cyclic angular order, let Delta_i
be the gaps in radians, including the wrap-around gap. Assume
max Delta_i<=1/sqrt(R). Call a gap bad when R Delta_i>1+eta and
let B=R sum_bad Delta_i (total bad arc length).
Let Lambda be any translated full-rank one-separated lattice.
Assume all but q of the core sites A minus Z have distinct labels
lambda(p) in Lambda satisfying only

    |lambda(p)| <= |p| + eps,     0<=eps<=1/100.

No bound on angular displacement or Euclidean label error is needed.
Then, with kappa=pi/(2 sqrt(3)),

    |A| <= kappa D^2 + (13 eta+4 eps) D + 10 B + q
                     + 4000 D^(2/3) + 12.                  (1)

The only external count input is Jeong, December 3 2026,
Proposition 2.12 (6), https://hexagonmath.org/pdf/2612.00324v1#page=9,
stated uniformly over full-rank one-separated lattices.
For the shortening conclusion below use his disk surplus (8)
on pages 10-13 (proof conclusion page 13). These are cited
preprint results, not independently kernel-replayed in this run.

## Proof of the new geometric comparison

The shell has distinct directions: same-direction points would
be at distance <=2 eta<1. The gap assumption also guarantees
there are at least two shell sites and every direction has a
nearest shell site at angular distance <=1/(2 sqrt(R)).

For x in A with radius r, choose a shell site z of radius s
within alpha<=1/(2 sqrt(R)) of the direction opposite x.
For r>0, projection onto x/r gives

    2R >= |x-z| >= r+s cos(alpha)
       >= r+R-eta-(R+eta)/(8R).

Thus r<=R+eta+1/4. The same inequality on r is immediate
when r=0.

Next let x belong to the core, with angle in a good gap.
Choose the nearer angular endpoint of that gap, a shell site
z of radius s at angular distance alpha<=(1+eta)/(2R).
The case x=0 already satisfies the desired radial bound.
Separation and the cosine law give

    1 <= (r-s)^2 + 2rs(1-cos alpha)
      <= (r-s)^2 + rs alpha^2.

Write a=(eta+1/4)/R. Then r/R,s/R<=1+a, a<1.
Using (1+a)^2<=1+3a, (1+eta)^2<=1+3eta,
and 3(1+3eta)<=4, we obtain

    rs alpha^2 <= (1+3a)(1+3eta)/4
               <= 1/4+eta+1/(4R),

since 4a<=eta+1/R for R>=4.
Put h=sqrt(3)/2. Since h>1/2 and eta+1/(4R)<h^2,

    |r-s| >= sqrt(h^2-eta-1/(4R))
           >= h-2eta-1/(2R).

The positive alternative r-s>=h-2eta-1/(2R) is impossible:
r-s<=2eta+1/4<=0.27, whereas the lower bound exceeds 0.8
for R>=80. Hence

    r <= R-h+3eta+1/(2R) <= r0 := R-h+3eta+1/R.         (2)

In particular every core site outside the radius-r0 disk
has angle in a bad gap.

## Sparse angular holes cost at most 10 B sites

Let b be the number of bad gaps. Each has R Delta_i>1, so b<=B.
Any core site outside the r0 disk has r>R-1 and
r<=R+eta+1/4. Its open half-unit disk lies in the radial
band [R-3/2,R+1]. Its directions differ from that of the
site by at most arcsin(1/(2r))<=pi/(4r)<1/R
(the inequality arcsin t<=pi t/2 on [0,1] follows by
convexity). Thus these disjoint disks are contained in
the radial band over the union of the bad gaps enlarged
by 1/R at each end. The angular measure of that union
is at most (B+2b)/R<=3B/R, including wrap-around.
The area of the resulting region is at most

    ((R+1)^2-(R-3/2)^2)/2 * 3B/R <= 7.5 B.

Dividing by pi/4 shows that there are at most 30B/pi<10B
such sites when B>0; if B=0 there are none.
This permits gaps of angular width up to R^(-1/2), much
larger than 1/R, provided their aggregate bad length is small.

## Count shell and core

For consecutive shell points, one-separation gives
1<=4eta^2+(R+eta)^2 Delta_i^2.
Sum the lower bounds on Delta_i to obtain

    |Z| <= 2pi(R+eta)/sqrt(1-4eta^2)
         <= 2pi R+8pi eta^2 R+7eta.

The last step uses 1/sqrt(1-x)<=1+x for x=4eta^2<=0.0004,
verified by squaring, and 2pi(1+4eta^2)<7.

After deleting the at most 10B outer core sites and the q
unlabeled core sites, all remaining labels lie in a disk of
radius r0+eps. They are distinct by hypothesis. Their diameter
is at most d=D-2h+2delta, where delta=3eta+eps+1/R.
Here 0<=delta<=0.0525<h, so 1<=d<=D. Jeong (6) yields

    core count <= kappa d^2 + 4000 D^(2/3) + 10 B + q.

Expand kappa d^2:
kappa D^2-4 kappa h D+4 kappa delta D+4 kappa(h-delta)^2.
Because 4 kappa h=pi, the negative linear term cancels
2pi R from the shell count. The residual coefficient is
12 kappa eta+4 kappa eps+4pi eta^2 <=13 eta+4 eps
using kappa<1 and eta<=1/100. The remaining constants
are at most 8 kappa+3 kappa+7eta<12. This proves (1).

## Actual strict shortening

The cited disk construction gives a one-separated set in
a disk of diameter s>=400000 with at least

    kappa s^2 + gamma s,    gamma=73/10000.

For an optimizer of diameter D>400000, every such set at
s<D must have cardinality <|A|, since one can select exactly
|A| sites and divide by their attained minimum separation
(which is >=1). Taking s up to D yields
|A|>=kappa D^2+gamma D+1. This and (1) force

    13 eta+4 eps+10 B/D+q/D
      >= gamma - 4000 D^(-1/3) - 11/D.                    (3)

In particular there is NO unbounded sequence of original
optimizers with eta,eps->0 and B,q=o(D) satisfying these
shell and label hypotheses. Neither triangle-freeness nor
regularity of the exact unit-contact graph is needed.

More explicitly, if 13 eta+4 eps+10 B/D+q/D<=gamma/2,
then for all sufficiently large D the disk construction
at s=D-1/1000 contains more than |A| sites. Its excess over
(1) is at least
(gamma/2-2 kappa/1000)D -4000D^(2/3)-12-gamma/1000,
which eventually is positive. Select exactly |A| sites and
rescale by their attained minimum separation. This is a
same-cardinality strict shortening, with diameter at most
D-1/1000, regardless of the original contact graph.

The radial label requirement follows in particular from
injective labels within eps of their original points,
but can also be met by labels with large angular error.
The existing <1-distance Hall correspondence does NOT
imply the needed small eps or q=o(D), and the known
macroscopic O(sqrt(D)) circularity is insufficient to
produce a shell in [R-eta,R+eta]. The theorem is a new
conditional global comparison, not a proof of the unrestricted
Erdos99 root or a claim of exact triangles in general.
