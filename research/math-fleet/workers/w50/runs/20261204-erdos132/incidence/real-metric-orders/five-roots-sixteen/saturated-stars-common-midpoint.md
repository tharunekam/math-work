# A saturated set of diametrical spokes has a common midpoint

Let P,Q be a diametral pair in a finite Euclidean planar set. Let u_i,v_i (1≤i≤k) be another matching of k diameter segments, disjoint from P,Q. Suppose all 4k distances from their endpoints to the two pins belong to a common set of at most k values. Then every one of the k segments has midpoint (P+Q)/2. The normalized 2k endpoint set is also symmetric across the two perpendicular axes through this midpoint parallel and perpendicular to PQ.

Normalize P=(0,0), Q=(1,0). Every further endpoint has abscissa strictly between 0 and 1, since it is in both closed unit disks and differs from their extreme points. Every further diameter pairs one upper site (positive ordinate) to one lower (negative ordinate). The latter is also the exact original geometric statement TwoRadiusDiameterObservers.opposite_ordinates on W50.

For two upper sites p=(x,y), q=(x',y') suppose x<x'. If |p−P|≥|q−P| then y>y'>0. Let w=(s,t) be the lower diameter mate of q. Here s>0 and t<0. The identity
```
|p−w|²−|q−w|²=(|p−P|²−|q−P|²)+2(x'−x)s−2(y−y')t
```
would give |p−w|>|q−w|=1. At coincident abscissae the larger ordinate gives the same contradiction using the lower mate of the smaller ordinate. Upper abscissae are therefore distinct; their distances to P strictly increase in horizontal order. Reflection across the perpendicular bisector gives strictly decreasing distances to Q. Reflection across the horizontal axis proves the same pin-distance order on lower sites.

Both the upper set and the set of central reflections of the lower sites now have exactly k distinct distances at each of P and Q. All four lists are the one prescribed palette. On each upper set its ith site in increasing abscissa has the ith smallest left range and the ith largest right range. Thus each upper site has a centrally reflected lower site with the identical pair of ranges. Such upper sites coincide: subtracting the squared ranges determines the abscissa and then their positive ordinate is determined. Interchanging upper and lower gives the converse as well. Comparing the upper set to the horizontal reflections of the lower set similarly gives the two axis symmetries.

The 2k sites together with P,Q are centrally symmetric about the midpoint. Since their diameter is 1, each site is in the closed disk of radius 1/2 about the midpoint. Every given matched pair at distance 1 then consists of antipodes. For a purely polynomial verification with that midpoint as origin use |u_i+v_i|²+|u_i−v_i|²=2|u_i|²+2|v_i|²≤1. The original matching rather than an unlabelled re-pairing therefore has the asserted midpoint.

This is a physical statement independent of residue characteristic, genericity, or a cyclotomic argument. In the F16 four-hue setting, degree-four vertices give this conclusion even when not all four hues occur across any individual pair of doubled sites. It complements the separate four-distinct-hue Gram identity. The kernel development uses the publicly exported charts and orientation theorem on W50 de6cb3949397fe2cd3cd294bfc07dca4a24d6177.