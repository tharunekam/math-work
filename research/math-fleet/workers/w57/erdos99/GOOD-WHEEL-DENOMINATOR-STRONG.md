# Full-wheel cap closure: stronger arithmetic matching and strict shortening

2026-12-13, supporting w57-erdos99-20261205. Written mathematics; not Lean-verified or independently reviewed. This is a strengthening of VORONOI-DENOMINATOR-BUDGET.md, not a new optimizer assumption. The extra ingredient is that a six-neighbor near-unit wheel has NO seventh neighbor within the truncated-cap radius 2/sqrt(3). Consequently its whole angular slack, not only the convexity remainder, can be charged to squared-distance excess.

## 1. Six-neighbor cap closure

Use r=1/sqrt(3), a0=sqrt(3)/2, kappa=pi/(2 sqrt(3)), and 0<eps<=1/1200, L=1+12eps. Call p good when it has six other original sites within distance 1+eps; the wheel proof gives successive polar gaps between pi/3-2eps and pi/3+10eps. In particular these are six distinct neighbors, and the graph of edges <=L has degree at most six.

Suppose another site q satisfies |q-p|<=2r. Its polar direction is within half of a successive gap of the direction to at least one of the six neighbors a. This angle alpha is <=pi/6+5eps<8/15. The cosine formula, |q-a|>=1, and both radial lengths in [1,2r] imply

    cos(alpha) <= (|q-p|^2+|a-p|^2-1)/(2|q-p||a-p|) <= 5/6.

On the other hand cos(alpha)>=1-alpha^2/2>193/225>5/6. This contradiction excludes even a seventh neighbor at the closed cutoff. In particular EVERY cap removed from the radius-r truncated Voronoi disk of a good vertex is one of its six near-neighbor caps.

## 2. Charge the full cap-area loss at good vertices

As before c(theta)=(theta-sin(theta)cos(theta))/3, theta0=pi/6, theta(x)=acos(sqrt(3x)/2) for x=d^2. The exact area deficit at a good vertex is now

    area(V_p)-a0 = sum_{six neighbors} [c(theta0)-c(theta(d^2))].

The derivative of c(theta0)-c(theta(x)) is

    (2/3-x/2) sqrt(3)/(4 sqrt(x(1-3x/4))).

If 1<=d<=L<=1.001 this is at least

    (2/3-(1001/1000)^2/2)*(433/500) > 143/1000 = hG.

All deficits at other vertices are nonnegative by the general cap proof. Let S_GG be the sum of squared-distance excess d^2-1 over the distinct unordered H-edges with BOTH endpoints good. They each contribute twice, so for ANY one-separated finite set

    a0 n + 2 hG S_GG <= pi(D+2r)^2/4.                       (1)

For original optimizers, triangular lattice disk averaging gives

    2 hG S_GG <= pi*r*(D+r)-a0 <= pi*r*(D+r).                (2)

The limiting derivative as L decreases to 1 is hG0=sqrt(3)/12 (strictly larger than the general cap remainder derivative 3/(4pi)-sqrt(3)/12).

## 3. Retain enough all-good triangles

Write b for the number of nongood sites. The plane H has degree <=6, each triangle is empty, each edge meets at most two triangles, and each vertex meets at most six triangles. Each good center belongs to six H-triangles. Count the incidences of a good center with a triangle containing at least one nongood vertex: each such triangle has at most two good incidences for each nongood incidence, and there are at most 6b nongood incidences. Thus at least 6(n-b)-12b=6n-18b good-center incidences lie on triangles of three good vertices, and the number of these triangles is at least 2n-6b.

Suppose the original set is unit-triangle-free, Q>=1, and X is a set of s original sites such that every H-edge outside X has rational squared length of reduced denominator <=Q. At most 6s of the all-good triangles meet X. All others contain a nonunit edge, all their vertices are good and outside X, and that edge has squared excess >=1/Q. Each edge covers at most two triangles. Hence

    Q S_GG >= n-3b-3s.                                     (3)

This counts all eligible nonunit edges, not only a prescribed matching. Define G_bad on the original vertices by the edges of H whose squared lengths are irrational or have reduced denominator >Q. Unit edges are never in G_bad. The endpoints of a maximal matching of G_bad cover all its edges. If m is that matching's size, use s=2m in (3). Thus on an ORIGINAL triangle-free optimizer,

    3s >= n-3b - Q*pi*r*(D+r)/(2hG),
    6m >= n-3b - Q*pi*r*(D+r)/(2hG).                        (4)

In a sequence with D->infinity, eps->0 and D*eps->infinity, b/n->0 and hG->sqrt(3)/12 by continuity when the actual derivative minimum is used. With Q<=lambda D and lambda<sqrt(3)/12, this yields liminf s/n >= (1-12lambda/sqrt(3))/3, liminf m/n >= (1-12lambda/sqrt(3))/6. Every matched edge is strictly nonunit in the original optimizer and has squared length simultaneously excluding ALL rationals of reduced denominator <=Q; irrational lengths are included.

## 4. Explicit larger-window arithmetic consequences

Take D>=24,000,000, eps=2000/D, L=1+24000/D<=1.001. The existing original wheel bound b<=27(D+r)/eps and n>=kappa D^2 give b/n<2/125. In (4) use n>=kappa D^2 and pi*r=2kappa.

(a) Q=D/10: the normalized denominator charge is <=(100/143)(1+r/D)<7/10. Hence 3s/n >1-6/125-7/10=63/250, so s/n>21/250>1/12. Thus the ORIGINAL exact triangle is forced if at most floor(n/12) exceptional sites suffice to make all remaining H-edge squared lengths rational with denominator <=D/10.

(b) Q=D/14: the normalized denominator charge is <=(1000/2002)(1+r/D)<1/2. Hence 6m/n >1-6/125-1/2=113/250, so m/n>113/1500>1/14. This establishes MORE THAN n/14 vertex-disjoint original nonunit edges in (1,1+24000/D], each either irrational in squared length or rational of reduced denominator strictly above D/14. It improves both cardinality and denominator exclusion compared with the earlier n/19 theorem, BUT at a much larger diameter cutoff and a substantially wider distance window. It does not replace the narrow-window native formal result.

## 5. A true strict-shortening competitor under weaker arithmetic hypotheses

This part works for ANY one-separated n-point unit-triangle-free configuration, not necessarily optimal. Under D>=24,000,000, eps=2000/D, b<=n/60, Q<=D/10 and s<=n/14, (1)-(3) give

    n(a0+a/D) <= pi(D+2r)^2/4,
    a=2*(143/1000)*10*(1-3/60-3/14)=14729/7000.

Indeed a0=sqrt(3)/2 and A0=a/a0 satisfy 2.38<A0<2.5 by 1.732<sqrt(3)<1.74. As in the polynomial comparison in VORONOI-DENOMINATOR-BUDGET.md, 4r<2.32 and

    (D-1/100)^2(1+A0/D) - (D+2r)^2
       > D/25 - 1/20 - 4/3 > 0.

Thus n<kappa(D-1/100)^2. A translated triangular-lattice disk of diameter D-1/100 contains at least n points, and choosing n sites and normalizing down if necessary gives a same-cardinality competitor of diameter at most D-1/100. This is strictly smaller than the ORIGINAL diameter. For original optimizers b<=n/60 is automatic at this cutoff, but the arithmetic-exception hypothesis is not known.

## 6. Scope

The strengthening uses true global optimality for the O(D) cap-strain budget and good-wheel count, and actual fixed-cardinality strict shortening in Section 5. It does not infer exact original contacts from those of a replacement. It leaves open the possibility of many arbitrarily small positive irrational squared-distance excesses, or large denominators. No new native geometry proof or unrestricted root claim. The independent next step is to derive an upper bound on the bad-arithmetic vertex cover from the original diameter-spanning unit skeleton, or replace the arithmetic charge by a genuinely geometric shortening cost.
