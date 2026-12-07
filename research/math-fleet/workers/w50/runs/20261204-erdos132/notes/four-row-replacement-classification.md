# Every four-site Euclidean row-replacement example

Let C consist of four distinct planar points. Let v lie outside C. Suppose one and the same positive squared length E replaces the single zero in the four-entry squared-distance row from every a∈C to C, giving the row from v to C as a multiset. This classifies the sharp four-basepoint exceptions to the intrinsic moment obstruction. It concerns equality of whole rows, independent of whether an associated set has only one canonically rare distance.

All four base rows agree. Their first moments about the centroid show that every a∈C has the same distance from that centroid. Four distinct vectors on one circle that sum to zero are paired by negation. To see this, take two with nonzero sum. The other two and the negatives of the first two are chords of the same circle with the same nonzero midpoint. A nonzero midpoint determines its unique chord line, perpendicular to the radius through that midpoint. The quadrilateral is therefore a rectangle.

Take its coordinates as (±a,±b) with a,b>0. Write A=4a² and B=4b², so the three positive entries in each base row are A,B,A+B, with multiplicities. For v=(x,y) the squared distance to a corner (σa,τb) is S−2σax−2τby with S=x²+y²+a²+b². Thus the four numbers can be paired into two pairs with equal sum, both 2S. In the multiset {A,B,A+B,E}, one of the three partitions requires E=0; the other two force E=2A or E=2B. Switch the coordinate axes so that E=2A. Then S=A+B/2 and the unsigned values of the two deviations are B/2 and |A−B/2|. Solving for the two coordinate deviations gives

    {2a|x|,2b|y|} = {A/2,|A−B|/2}.

If 2a|x|=A/2, the coordinates have |x|=a, |y|=|a²−b²|/b. The equation S=A+B/2 yields a²=4b². These observers have |x|=a, |y|=3b, as in the integer example in one-circle-moments/.

Under the other assignment the coordinates are |x|=|a²−b²|/a, |y|=a²/b. Putting t=b²/a²>0 into S=A+B/2 gives

    t³−3t²−2t+1=0.

This cubic has precisely two positive roots and one negative root, one in each of (0,1), (3,4), (−1,0). A degree-three polynomial has at most three distinct roots, and the sign changes establish all three. Both positive roots really give observers: normalize a=1 and set v=(1−t,1/√t). The cubic is equivalent to (1−t)²+1/t=3+t. Direct substitution gives the squared row {4,4t,4+4t,8}, precisely the desired replacement E=8. All independent signs of x and y, swaps of axes, and similarities preserve the condition. No root equals 1 or 2, so the new value 2A differs from every old positive base value in both cubic cases. Thus E occurs exactly once from v and zero times in the other rows for **every** four-site example. This last exact multiplicity concerns these exceptional four-basepoint rectangles; for a general frequency argument only the common-row count forces a positive spoke.

The sibling symbolic certificate verifies the four squared distances in the cubic quotient, without floating-point coordinates or approximations. It also checks the A=4B rational extremizer and the three sign changes. The previous W50 result for m≥5 is in one-circle-moments/ at 225fef5766c1486ecf1bfbe9e57288bbf12944d9.
