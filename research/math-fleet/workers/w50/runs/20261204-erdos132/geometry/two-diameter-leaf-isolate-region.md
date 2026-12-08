# The isolate region for two diameter leaves

Suppose the diameter graph has just the edges CU,CV and otherwise isolated sites. Scale the second distance to 1 and write D=|CU|=|CV|, s=|UV|∈(0,1], φ=(1+√5)/2. For φ≤D≤√3, put γ=arccos(D/2), θ=arcsin(s/(2D)). The diameter of the intersection K of the three closed unit disks about C,U,V is exactly

    2 sin(γ−θ).

Consequently the second distance is rare whenever s<1 and θ>γ−π/6. Equivalently it suffices that s>√3 D √(1−D²/4)−D²/2. This right side decreases from 2φ sin(6°)<0.34 at φ to zero at √3 (its derivative is negative since D>√2). The condition is strict; the unit-diameter boundary of K requires a separate count. If s=1 and D>φ, there are two rare distances without any further hypothesis. Thus between φ and √3 any unresolved two-leaf star has s<0.34 times the second distance.

## Exact size of the intersection

Use C=(L,0), U=(0,s/2), V=(0,−s/2), with L=√(D²−s²/4). Put h=√(1−D²/4). The three boundary vertices are W=(w,0), w=√(1−s²/4), and T±=(g,±t), where

    g = L/2−sh/(2D),     t=Lh/D−s/4=sin(γ−θ).

For clarity, the nonnegative-y part of K is cut out by the C-disk and the V-disk, since V is the more distant of U,V there. On the x-axis their common interval is [L−1,w], with L−1<w since D≤√3 and w≥√3/2. The two upper boundary functions are √(1−(L−x)²) and √(1−x²)−s/2. The first increases strictly up to w<L, the second decreases strictly, and they meet exactly at T+. Reflection gives T−. The point on the axis at x=L−1 is a smooth point on the single C arc.

The diameter is attained between two of W,T+,T−. For each of the three unit boundary arcs its center H has an opposite hub H' with |HH'|=D>1. Every point of K lies in the H' disk, hence all its directions from H lie in a single angular interval of width less than π; for instance project onto HH', using |HH'|>1. None of the three hubs lies in K. For any fixed q∈K the farthest point on one of the arcs is therefore one of its ends, because squared distance increases with angular deviation from the direction of q. Maximize over the two endpoints of the diameter in turn.

We verify that |W−T+|<2t uniformly in the stated range. We have L>1.53, h<0.59, L/D>0.95, and h≥1/2. Hence t>0.225 and g>0.765−0.183s. Also w≤1−s²/8, so 0≤w−g<0.235+0.183s−s²/8<0.31 (complete the square). The lower bound w≥g follows from g≤D/2≤√3/2≤w. Thus (w−g)²<3t². The two tips attain distance 2t, which proves the formula.

## Multiplicity

Every isolated site lies in K. If 2t<1, there are no isolate-isolate unit edges. Each pair of hubs has at most one common unit neighbor in K: these are precisely its three boundary vertices. Allowing one contact per isolate plus at most one extra per pair of hubs gives at most i+3 unit edges when s<1. This equals the total number of sites, and the maximum length D occurs twice. The trigonometric form of the stated threshold follows from monotonicity of sine in the relevant range.

For s=1 and D=φ, the pentagon angles are γ=36°, θ=18° and 2t=2sin(18°)=φ−1. For fixed s=1 the intersections decrease as D grows: U,V are fixed and every candidate lies at x≤w<L, so moving C to the right increases its distance. For D>φ the isolate diameter is thus at most φ−1<D−1. Every hub-isolate pair is at least D−1 by using a diameter mate of that hub. The i=n−3≥2 isolates have a positive maximum internal distance δ. It occurs only internally and has multiplicity ≤i by the planar diameter theorem; the three hub distances are 1,D,D. This supplies the second rare length in the s=1 case.
