# Redundant leaf disks exclude sharp joined and shared-leaf stars

In the two triangle-free cases below, the sharp two-cover equality is impossible when the second distance is frequent. This strengthens both cutoffs in [the first sharp two-cover estimate](sharp-two-cover-finite-cutoffs.md) to all orders.

Normalize the second distance to one, write D>1 for the diameter, d for its multiplicity and m for the unit multiplicity. A diameter cover consists of hubs a,c. A proper leaf here means a diameter neighbor outside these hubs, and an ordinary site is incident with no diameter pair. The sharp two-cover counting already yields an ordinary common unit neighbor x whose only unit mates are a,c. Every ordinary site has a unit mate, and there is no ordinary–ordinary unit pair. In the joined case the latter assertion follows from the three-disk contraction for a,c,x given in the earlier proof. For the shared-leaf case a,c,x form an equilateral Reuleaux triangle, whose unit contacts all involve a corner; the only ordinary corner x has no ordinary unit mate.

For a family of h possible defining unit-disk centers, the ordinary unit incidences number at most O+h, where O is the number of ordinary sites. This is the [equal-disk boundary excess](disk-boundary-diameter-cover.md), including singleton contacts and multiple circles through one ordinary point. A diameter circle of radius D has a useful redundancy: if p is strictly between its short-arc endpoints u,v, then |py|<1 for every y with |uy|,|vy|≤1. This follows from the radial arc identity at D>1: the basic quantity D²+|y−center|²−1 is positive. Thus a strictly intermediate leaf can never be an ordinary unit neighbor.

## The hubs joined by a diameter

There are d+1 diameter endpoints. In the sharp case d+m=n+8, with no common diameter leaf. At the first hub, the second hub itself lies on the D-circle at angle zero, followed by the proper leaves up to the high one v. This is the joined-star angular parametrization in the preceding proof; the short arc has width strictly below π/3. Every ordinary point is in the unit disks about c and v. Hence every proper a-leaf other than v is strictly closer than one. The other family gives the same conclusion with high leaf u. All ordinary unit incidences therefore use only four centers a,c,u,v. There are at most three unit pairs among endpoints, as previously shown: au, cv, and a possible pair of low proper leaves. Thus

    m ≤ (n−d−1)+4+3 = n+6−d,

contradicting the assumed d+m=n+8. In particular for d=7, m>n would force the sharp equality by the public two-cover bound, so the unit class itself is rare.

## One common diameter leaf and nondiametral hubs

Let z be the common diameter neighbor. There are d+1 diameter endpoints, and the sharp equality is d+m=n+10. From the short-arc saturation, put a=(0,0), c=(1,0) and x=(1/2,√3/2). The common leaf is z=(1/2,√(D²−1/4)). The lower choice has distance greater than one from the ordinary x. Each exclusive a-leaf lies on the D-circle at angle in [π/3−λ,λ], λ=arccos(D/2), by its unit-disk conditions at c and x. Exclusive c-leaves have the reflected angles. The common leaf's angle β=arccos(1/(2D)) is strictly greater than λ. In either family, every exclusive leaf above the lowest one is therefore strictly intermediate between the low leaf and z. The full arc is shorter than π: all its angles lie in the upper half-plane and below π/2. The only possible ordinary unit centers are a,c,z and the two lowest proper leaves b,d₀.

The sharp argument also forces the high exclusive leaves v,u at angle λ; they give the unit edges cv,au. The ordinary edge contribution is at most O+5 where O=n−d−1. Hence equality would require at least six unit pairs among the endpoints. The following list exhausts them:

- ac, au, cv. A hub–leaf unit contact is uniquely at the high angle in the opposite exclusive family.
- bd₀. Exclusive leaves from one family are strictly closer than one, by the same short-arc estimate as for the disconnected frame. Opposite exclusive distances decrease strictly in either angle, so a unit contact can occur only at both low leaves.
- zb and zd₀. On either D-circle, chord distance from z decreases strictly as the exclusive leaf angle increases. Every exclusive leaf is in the unit disk about z, since the diameter cover excludes diameter pairs between leaves.

All six must occur. In particular zb=zd₀=1 forces equal low angles, since both are D-circle chords subtending β minus the respective low angle. The two lows are then reflections in X=1/2 and bd₀=1. The a-leaf has X≥D cos λ=D²/2>1/2, so b=(1,w) and d₀=(0,w), where w=√(D²−1)>0. But

    |z−b|²=1/4+(√(3/4+w²)−w)² < 1,

because the positive height difference is less than √3/2 when w>0. This contradicts the required zb=1. In particular if d=9 then m>n would force the sharp equality, so the second distance is rare.

The disconnected sharp case uses the separate ten-site distance proof. A common diameter leaf together with an inter-hub diameter instead gives an equilateral diameter triangle and belongs to the established triangle result.
