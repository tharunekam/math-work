# An exact third point on the surviving elliptic curve

For the canonical model E43 over L, the third point has the following coordinates in PARI's fixed integral basis.
 
    X = [-56150496, -6520176, -48930480, -1119744, 25520832, 25345872]
    Y = [-550912998240, -323286189120, 840595110048, -277794839520, -172714073472, 452515634208]

The canonical curve equation holds exactly. In the six 449-adic embeddings, its normalized logarithms modulo 449 are 65, 130, 63, 141, 276, 215 in order. The first three embeddings of this point together with the two previously known points give a determinant of 332 modulo 449. Thus it is independent of the earlier two directions.

## Small integral model

Start from PARI's global minimal equation and its reference coordinate change. In the integral basis use the scaling element v with coefficients [-736,43,-439,-236,504,114], of norm 5. Scale by [1/v,0,0,0] and normalize the first three coefficients by elementary integral translations, all recorded in small_model.gp. I found the element by lattice reduction of the integer ring in the three complex embeddings, weighting them by the maximum of the fourth root of the modulus of the minimal c4 and the sixth root of the modulus of the minimal c6. The resulting model is integral and minimal away from 5. The coefficients in the field integral basis are

    a1 = [0,1,1,0,1,0]
    a2 = [2,2,0,0,0,1]
    a3 = [0,1,1,0,1,0]
    a4 = [-276,-1,42,-41,-41,-65]
    a6 = [-1972,-92,871,-131,16,-896].

The largest absolute coefficient fell from 29107384736331211395475510 to 1972. If [u0,r0,s0,t0] is PARI's canonical-to-minimal change and r is the final translation in the script, the rational-direction expression in the small coordinate x is T=η+D/(r0+u0²(x+r)/v²). The supplied maps check exact point transport in both directions for P18, H, P6 and the third point. On this small model the third point has x=[6,−3,0,1,−6,−8], y=[−78,10,3,−8,27,31].

## Bounded discovery

The direct search enumerated integer-basis values of x in a finite coefficient box, divided by a selected integer denominator. For each degree-one finite place of odd residue characteristic where the denominator is a unit, the discriminant of the model's quadratic in y must reduce to a square (including zero). A bitset intersection applies these necessary conditions; candidates then go to exact number-field root extraction. For bound 13 and denominators 1,2,3,4,5,6,7,8,9,12,16, the four surviving x values all lifted exactly. The first supplied the third independent point. The larger box of bound 23 at these denominators and 25 produced the same four x values. A separate discovery pass on 392 ideal lattices of norm at most 120, radius 12 in their reduced bases, also recovered these four values. None of these finite searches supplies an upper bound for the rank. The fourth independent point came from the other lane's Selmer covering calculation.

The compact exact verification only needs the original field, elliptic, and signed-generator sources plus small_model.gp and third_point.gp; the complete Chabauty verifier accepts the canonical coordinates directly. The sieve source, place list, four candidate coordinates and exact recovery transcript preserve the bounded discovery separately.
