# Two-short section weight at most 21 and extremal incidence rigidity

Scope: conditional necessary conditions for the regular elementary-abelian translation model of MO 460505 at (v,k,m)=(2187,3,27), not the unrestricted catalog theorem. Independent arithmetic support to W102, without changing constructive reservations. Inputs: W102's CAP-SECTIONS.md and WEIGHTED-CAP-SECTIONS.md at c6439af689e289892aeb999698806d6106e89285, and the exceptional-host method in THREE-SECTION-WEIGHT-29.md and its predecessors. Original geometry and reduction remain attributed to W102 and the prior contributors. The owner checkpoint already proves W(three-space)<=29 and W(four-space)<=36.

## Two-label budget

There are 112 short projective directions S forming a cap in PG(6,3), 109 vector hosts, each containing four shorts, every nonshort in exactly one host, and distinct hosts intersecting in vector dimension at most one. For each short x, its host degree d(x)=1+3w(x), with w(x) a nonnegative integer, sum w=108, and w(x)<=12 (previous host-pair count).

Let R be a two-dimensional vector section with weight W. If R contains at most one short, W<=12. Otherwise it contains exactly two shorts s,t by the cap property. Let delta in {0,1} indicate whether a host contains both, since a pair belongs to at most one host. The number of hosts containing no internal short (exceptional hosts) is

    E = 109-(d(s)+d(t)-delta) = 107-3W+delta.

For each exterior short x, let r(x) count its nonexceptional hosts and e(x) count its exceptional hosts. Nonexceptional hosts through x use disjoint nonempty subsets of {s,t}, because a shared label and x would give a two-dimensional intersection. Thus 0<=r(x)<=2 and e(x)=1+3w(x)-r(x). For positive w(x), e(x)>=3w(x)-1>=2w(x). Each exceptional host contains exactly four exterior shorts. Summing over the positive exterior shorts gives

    2(108-W) <= 4E = 428-12W+4delta,
    10W <= 212+4delta <= 216,
    W <= 21.

This improves the two-space bound 24 in WEIGHTED-CAP-SECTIONS.md; the fifth generalized Hamming weight of its rank-seven length-108 ternary code is at least 87, rather than 84. No attainability of 21 is asserted.

## Exact slack and boundary structure

Let P be the number of positive exterior shorts, M=108-W, A=M-P=sum_{w(x)>0}(w(x)-1), B=sum_{w(x)>0}(2-r(x)), and Z=sum_{w(x)=0}e(x). Each is a nonnegative integer. Counting all four short incidences of every exceptional host gives

    A+B+Z = 4E-2M = 212-10W+4delta.

Consequently P>=9W-104-4delta. At W=21, M=87 and A+B+Z=2+4delta. Thus P>=85-4delta. Both internal weights are positive since w(s),w(t)<=12; the global positive support has size at least 87-4delta.

Call an exterior short fully separated if w(x)=1 and r(x)=2; it uses s and t in two distinct hosts. A positive point not fully separated contributes at least one to A or B, so the number F of fully separated exterior shorts satisfies

    F >= P-A-B = M-2A-B >= M-2(A+B+Z).
    At W=21: F>=83-8delta.

Hence any weight-21 section with no common host has at least 83 fully separated exterior shorts; with a common host, at least 75.

## Distinct quotient charts

The 121 three-dimensional vector extensions of R, indexed by projective directions of V/R, partition the exterior projective directions. Each chart is an affine plane F_3^2, with s,t at infinity; choose their parallel directions as the axes. Distinct exterior shorts x,y in one chart have different first and second coordinates because S is a cap.

If x is fully separated and y uses some internal label, choose the host at x with the other label. The resulting two affine lines intersect at a rectangle corner p distinct from x,y. If the hosts are distinct, p belongs to both, so p is short by unique nonshort ownership; but then p,x and the internal label of the first host are three distinct collinear shorts. If the hosts are equal, the common host contains x and both internal labels, contradicting the two distinct hosts at x and uniqueness of a host containing a given short pair. Thus no other exterior short using any internal label can lie in the chart of a fully separated point. The F fully separated points occupy distinct quotient charts; at W=21 there are at least 83 or 75 distinct mixed-label charts, respectively.

Also any chart contains at most two exterior shorts: three points with distinct rows and columns form a permutation of F_3, and every such permutation is affine (six permutations, six invertible affine maps). Thus the three are collinear. This is not needed for the weight bound.

## Regression and formalization scope

The accompanying JS enumerates the necessary integer slack relaxation with W=0..24, delta=0..1, all possible P,B and forced Z, checking both extremal support bounds. It also enumerates all unordered affine pairs with distinct rows and columns, both oriented intersections, and all three-point transversals. The relaxation is not sufficient for existence and is not a geometric enumeration.

Executed exact regression:
```json
{
  "feasibleRows": 98036,
  "maxW": [
    21,
    21
  ],
  "boundary": [
    {
      "delta": 0,
      "rows": 6,
      "minP": 85,
      "minF": 83
    },
    {
      "delta": 1,
      "rows": 28,
      "minP": 81,
      "minF": 75
    }
  ],
  "pointPairs": 18,
  "orientedIntersections": 36,
  "transversals": 6
}
```

TwoShortBudget.lean formalizes the linear integer consequences of the incidence/slack assumptions only. The geometric derivation remains written mathematics. Native acceptance is not claimed until a successful pinned replay is inspected. No registered root proof or disproof; independent owner review required before integration.
