# Proper leaves of a sharp two-star frame are too close for the internal rare length

In either of the [two sharp two-star cases](two-boundary-pins-sharp-stars.md), the diameter e of the ordinary six-disk region satisfies e>2−D when 1<D<√2. Every pair of proper leaves of the same star is at distance <2−D. This improves the multiplicity cutoffs to 29 for disconnected stars and 27 for joined stars.

## A crossing with the opposite high leaf

Put the first hub a at the origin, the second hub c=(s,0), with s=1 for disconnected stars and s=D for joined stars. Let v=D(cos λ,sin λ) be the high a-leaf and u the opposite high c-leaf. Their heights agree, u is strictly to the left of v, and |cv|=1, |cu|=D. Take any other proper a-leaf b=D(cos θ,sin θ), where 0<θ<λ<π/3. Both b and u belong to the diameter-at-most-one set obtained by deleting the hubs, so |ub|≤1.

The points b and u lie strictly on opposite sides of the line cv. At u the oriented determinant with directed line c→v is (v_y−c_y)(v_x−u_x)>0. At b it is

    det(v−c,b−c) = 2D sin((λ−θ)/2)
        [s cos((λ+θ)/2) − D cos((λ−θ)/2)] < 0,

because s≤D and 0<θ≤λ<π/3. All four sites c,v,b,u are strictly convex vertices, as diameter endpoints. Thus cv and ub are the two crossing diagonals of their quadrilateral. If O is their interior intersection, the strict triangle inequalities |bv|<|bO|+|Ov| and |uc|<|uO|+|Oc| give

    |bv| + D < |bu| + |cv| ≤ 2.

Since within-family distances increase with the angular separation and every family contains its high leaf, this proves that any two proper leaves of the same family are less than 2−D apart.

## Lower bound for e

For disconnected stars the axial comparison already established is 1−e≤(D²−1)/(2√3)<D−1, since D+1<2√3.

For joined stars retain t=(D−D⁻¹)/2, H=√(1−1/(4D²)) and X=√(1−D²/4). Here H+X≥√2 and D+D⁻¹≤3/√2: the last expression is increasing in D≥1 and takes the displayed upper bound at D=√2. Hence H−X=t(D+D⁻¹)/(2(H+X))≤3t/4. Also t<1/(2√2)<3/8 and √(1−t²)>1/2, so

    1−√(1−t²) = t²/(1+√(1−t²)) < 2t²/3 < t/4.

The same axial witness gives 1−e≤H−X+1−√(1−t²)<t<D−1, as t=(D−1)(D+1)/(2D). This proves the stated strict separation in both cases.

## Counting

Of the d proper leaves in the disconnected case, or d−1 in the joined case, pairs at distance e can only join opposite families. Opposite-family distance is strictly monotone in either leaf angle with the other fixed, so these pairs form a matching. There is at most one further e-pair from each hub to its opposite proper-leaf family by the cosine rule. Every edge from a hub to its own leaf has length D, and the hub distance equals 1 or D. The multiplicity inside all diameter endpoints is therefore at most 2+⌊d/2⌋ or 2+⌊(d−1)/2⌋. Adding the already proved 2h mixed pairs and six ordinary pairs gives

| Case | Bound for the multiplicity of e | At d=7 |
|---|---:|---:|
| Disconnected | 2(d+2)+8+⌊d/2⌋ | 29 |
| Joined | 2(d+1)+8+⌊(d−1)/2⌋ | 27 |

The hypotheses and the independent D≥√2 and symmetric completions are as in the preceding proof.
