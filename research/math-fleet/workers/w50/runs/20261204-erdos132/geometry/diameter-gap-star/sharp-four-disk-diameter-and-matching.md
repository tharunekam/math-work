# Sharp diameter of the four common unit disks

Let two disjoint planar diameter edges have length D>1. Assume all four cross lengths are at most 1 and write K for the intersection of the four closed unit disks about their endpoints. Then

    diam(K) ≤ √3 − √(D²−1).

This holds regardless of other diameter edges. It is sharp for every 1<D≤√2. It also improves the two-edge matching sufficient condition for Erdős 132: if these are the only two diameter pairs, all orders n≥5 satisfy the finite conjecture whenever D>√(5−2√3), approximately 1.23931. The threshold here is exact for the auxiliary conclusion diam(K)<1. No necessity is asserted for the multiplicity result.

## Centering the three segments

Take any X,Y∈K and put z=(X−Y)/2. Let v,w be half-vectors of the two given diameters, each of length D/2. For any pair of segments with half-vectors b,c and midpoint offset m, averaging |m+b±c|² with |m−b∓c|² gives |m|²+|b±c|². Thus the four cross bounds imply both |v±w|≤1 and, for every choice of signs, |z±v|≤1, |z±w|≤1. This simultaneously centers the three segments for the required inequalities.

The vectors v+w and v−w are perpendicular since |v|=|w|. Neither vanishes since D>1 and |v±w|≤1. Use their directions as orthonormal axes, writing v=(s,t) and w=(s,−t) with s,t>0. We have 2s,2t≤1 and 4s²+4t²=D². Consequently both 2s and 2t are at least a=√(D²−1). If z=(u,v₂) and ρ=|z|, its largest squared distance to the four centered endpoints is

    (|u|+s)²+(|v₂|+t)² ≥ ρ²+D²/4+a(|u|+|v₂|) ≥ ρ²+D²/4+aρ.

The left side is at most 1. Multiplying by 4 and completing the square gives (2ρ+a)²≤3, which proves the claimed upper bound for |X−Y|=2ρ. For equality take the original four endpoints ±(1/2,a/2), ±(1/2,−a/2), and X,Y=(0,±(√3−a)/2). Their four common-disk inequalities hold, and their separation attains the bound. If D is too small these last two sites can exceed D in separation; sharpness is for K, not for the further requirement that they belong to a configuration of diameter D. In the range D≥√(5−2√3) the sharp pair has separation at most 1.

## Two-edge matching

Now assume these are the only diameter pairs. The cases D≥√2 were treated at the square threshold. Suppose √(5−2√3)<D<√2. The new sharp estimate gives diam(K)<1. The general proof in four-thirds-two-edge-matching.md now goes through its convex rank test for all even n and for odd n with h≥n−5. In the last possible case n is odd, h=n−6, all four junctions are occupied, and there are three unit sides in the endpoint quadrilateral. The same reflection argument gives the isosceles trapezoid there, with x=D²−1>4−2√3>1/2. The previously displayed four junction formulas, their order and the proof that their horizontal pair is the unique diameter extend to this larger range as follows.

Write H=√(1−(1−x)²/4) and use the same junction labels S,N,L,R. For an upper/lower-base circle pair the second intersection is outside the opposite two disks. For a leg-pair the other intersection has absolute horizontal coordinate (1+x)/4+√3 H/2>1, so is outside an opposing disk. For a diagonal-pair its two circle intersections are at distance b=√(1−D²/4)≥1/√2 from that diagonal's midpoint along its normal direction. The opposite diagonal half-vector has absolute projection DH/2 in this direction, from the determinant of the two diagonal half-vectors. The two diagonal midpoints are horizontally separated by (1−x)/2≤1/4. Therefore some endpoint of the other diagonal has projected distance at least b+DH/2−1/4>1 from either proposed junction. Indeed D>6/5, H≥√15/4>24/25 and 1/√2>7/10. This excludes both. The four listed junction candidates are distinct and exhaust all occupied junctions.

The horizontal distance W=|L−R| exceeds the vertical distance V=|N−S|. Their difference is

    F(x)=(1+√3)H−(1+x+√3)/2−√(1−x²/4).

This function is strictly concave on [1/2,1], because
F″(x)=−(1+√3)/(4H³)+1/(4(1−x²/4)^(3/2))<0: H≤1 and the positive numerator after multiplication by 4 is at most 8/(3√3)<1+√3. At x=1 it vanishes, and F(1/2)=(3√5−3−2√3)/4>0, since squaring the positive quantities reduces to √3<2. Concavity gives F(x)>0 for x<1.

Let T=W/2. The derivative W′=√3(1−x)/(4H)−1/2 is negative throughout [1/2,1], so √3 T≥(3−√3)/2>5/8. Both vertical differences |N₂−L₂| and |L₂−S₂| are smaller than 5/8. From the formulas, S₂<L₂<N₂, N₂−L₂≤1−H/2<13/25, and L₂−S₂≤7/8−12/25+7/32<5/8. Thus every adjacent-junction distance is less than W. As diam(K)<1, its diameter must join two junctions by the circle-arc interior argument in the companion proof. Hence L,R are again its unique diameter pair. Deleting L from the odd h marks gives the third omitted rank with no loss in floor(h/2). The same circle-incidence contradiction finishes the proof.

The all-order matching conclusion uses the previously specified ordinary finite and convex classification inputs. The common-disk diameter bound itself is elementary planar metric geometry and has no catalogue dependence.
