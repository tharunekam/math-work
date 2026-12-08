# Unordered distances to four reflected pins

Take four distinct unit pins (g+d,±u),(g−d,±v) with four distinct internal chord values. Then u,v,d are nonzero. Also g≠0: otherwise the two pairs are negatives of one another and have at most three chord values.

For a site (x,y) let its profile be the unordered multiset of its four squared distances to the pins. Its profile mean is 1+x²+y²−2gx. The four deviations from that mean are −2dx±2uy and 2dx±2vy. Write U=u²+v². The centered sum of squares is 16d²x²+8Uy².

Suppose (x,y) and (s,t) have equal profiles. Their means give

    y²−t²=(x−s)(2g−x−s).

Their second central moments give

    2d²(x²−s²)+U(y²−t²)=0.

Consequently either x=s, when y=±t, or (U−2d²)(x+s)=2gU. In that second branch the coefficient is nonzero because 2gU≠0. The abscissa and the squared height are therefore both determined, leaving at most two additional positions, reflected in the horizontal axis. Any profile has at most four sites in the entire plane.

In the three-angle eight-chord host, an observer having the four distinct core-to-fifth labels as its four distances to the core shares the profile of the fifth unit pin r. Of the at most four positions, r and its reflection are on the old circle. Thus at most two off-circle positions can have this property, even with no ambient rank or number-field assumption. In a seventeen-site candidate the existing circle and line bounds require at least eight sites off both the circle and its symmetry axis. At least six of them use some fixed-core hue or have two equal spokes to different core pins. No true counterexample can have an observer with all four fixed-core hues as individual choices by the separate four-fixed-spokes proof.

The one-parameter spatial configurations in which an individual range matches a core old value are covered separately; the preceding count does not assume any two sites have the same ranges in the same order. Exact algebra from a permutation of a four-element list is in ReflectedSpokeMoments.lean; native status is recorded by the stock verifier when available.