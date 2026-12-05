# Secants and the 109 vector planes

Let S be the 112 short directions in PG(6,3) for a putative W102 translation design. The 109 projective vector planes each contain four shorts. They cover each of the other 981 directions exactly once. For every nonshort p, let ν(p) be the number of projective lines through p containing two members of S.

## An identity for a single candidate plane

Consider any projective plane H meeting S in four points. Projection from H has target PG(3,3). Let b₁,…,b₄₀ count the 108 outside shorts in its 40 fibres. An internal secant between two of the four shorts contributes exactly two nonshort points in H. Every other secant meeting H in a nonshort point joins two outside shorts, and this happens precisely when their projections coincide. Therefore

    Σ_{p∈H outside S} ν(p) = 12 + Σᵢ choose(bᵢ,2).

Set E(H)=Σ_{p∈H outside S}ν(p)−108. Since Σbᵢ=108 and there are 40 fibres, E(H)=Σᵢ(bᵢ−2)(bᵢ−3)/2. Every summand is nonnegative. Equality means all 40 fibres have size two or three.

Each pair of the 112 short points has exactly two nonshort points on its line. Consequently Σ_{p outside S}ν(p)=2·choose(112,2)=12,432. An exact nonshort cover by the 109 vector planes must satisfy Σ_HE(H)=12,432−109·108=660. It must include at least 15 planes with E(H)≤6, since 95 planes with excess at least seven already contribute 665. This criterion can be checked from any proposed set of short directions before trying plane assignments.

The same invariant can be calculated from hyperplanes through H. If a(D)=|S∩D|, then each of the 40 such hyperplanes corresponds to a projective plane of PG(3,3) and a(D)=4+Σ_{i∈D/H}bᵢ. Each quotient point belongs to 13 quotient planes and two distinct quotient points to four. Expanding the square with those two incidence counts gives

    Σ_{D containing H} (a(D)−39)² = 76 + 18 E(H).

In particular the requisite cover would satisfy Σ_D A(D)(a(D)−39)²=20,164, where A(D) counts its vector planes in D.

## A 112-cap outside the cone family

Use the six-coordinate Hill 56-cap given by Bierbrauer's construction. Double 40 of its generator fibres. Put one point in each of the remaining 16 fibres, and one in each of 16 new exterior fibres. The singleton heights are zero and the doubled heights are one and two. The companion JSON records the generator sets and the resulting 112 seven-coordinate projective points, encoded as base-three integers with the smaller of x and −x as representative. The coordinate construction of the underlying 56-cap is described in Farr and Lisoněk, [Large caps with free pairs, Section 4.2](https://msp.org/iig/2006/4-1/iig-v4-n1-p06-p.pdf).

All 6,216 pairs pass the cap test. Every hyperplane contains at least 20 of the 112 points. The largest secant multiplicity of any exterior point is 40, so this cap has no vertex of projection with 56 doubled fibres. These two checks distinguish the short-direction candidate from all caps in a hyperplane complement and all double lifts of a quotient 56-cap.

Exactly 26,380 projective planes contain four of these points. Every one has E(H)≥8, with 2,040 planes attaining eight. Any 109 would therefore contribute at least 872, contradicting the necessary sum 660. Every projective image fails for the same reason. An independent integer certificate assigns weights −1 to nonshorts of secant degree 5 or 6, +1 at degree 16 or 20, +2 at degree 36 and +3 at degree 40. Other points have weight zero. The total nonshort weight is −15; each of the 26,380 candidate planes has nonnegative nonshort weight.

Run `python verify-switched-112-cap.py --out switched-112-obstruction.json` in this directory. The script requires only Python's standard library, checks all projective pairs and all 1,093 hyperplanes, and enumerates every plane spanned by three of the 112 points. Each four-point plane occurs once after ordering its points. These exclusions concern the specified projective cap family; the general 112-cap and original existence problems remain open.
