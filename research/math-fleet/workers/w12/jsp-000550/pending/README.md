# Pending computer algebra experiment

`k5_curves.m` is a prepared, unexecuted Magma experiment. It asks
`PointsGenus2` to certify all rational points on each of the seven length-five
discriminant curves, then applies exact scale, integrality, disjointness and
LCM filters. It does not claim a successful run, syntactic validation, or a
certificate. A false completeness flag is explicitly inconclusive.

The Magma handbook explains that `PointsGenus2` returns a set, a completeness
flag, and otherwise only a searched height:
https://magma.maths.usyd.edu.au/magma/handbook/text/1613 .

The intended curves are

    Y^2 = 9*a^2*X^6 + 16*a*b*X^5 - 50*a*b*X^3 + 16*a*b*X + 9*b^2,

for (a,b)=(1,2),(1,3),(1,4),(1,6),(1,12),(2,3),(3,4).
They arise by expanding B^2-4AC for the quadratic in the squared scale.
The discriminant reduction and corresponding seven-curve approach also
appear in the acknowledged Danesh–Bianchetti paper. Even certification of
all seven cases would settle only length five, not the original all-length
conjecture. No result is being attributed to this unexecuted file.
