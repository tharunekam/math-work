# Two fixed translations force one numerical cube class for every rational pivot

Use E:y²=x³+16d², d=7387916188140397, with the saturated basis and complete design coset from weighted-fourth.md. The known pivot is P₀ and the two fixed shifts are Q₁=P₁−P₀ and Q₂=P₂−P₀. Write K for the kernel of isogeny descent. Let P be any rational point of P₀+K such that P,P+Q₁,P+Q₂ are finite and

    fᵢ(P) = Y(P+Qᵢ)−Y(P)

are nonzero and have a common rational cube class c. There is exactly one possible class,

    c = (7·31·37·883·1063)²  modulo Q*³.

The original pivot realizes it. There is no restriction on P's height, index, signs or the size of either resulting rational cube root. This class rigidity leaves open whether additional numerical pivots realize that same class.

## Common zero places

The divisor computation in variable-pivots.md applies on E itself and at primes of good reduction of characteristic greater than three where Q₁,Q₂ stay finite and nonzero. Each f_Q has triple poles at O and −Q. Its six simple zeros satisfy (ρ−1)P=Q or (ρ−1)P=−ρQ, where ρ(x,y)=(ωx,y). At a pole the valuation of f_Q(P) is divisible by three. At a finite regular reduction it is a unit unless the reduction is one of the six zeros. Consequently a common class having nonzero p-adic valuation modulo three requires a common zero of the two functions modulo p. Such a shared zero forces Q₁=Q₂ or Q₁=−ρQ₂ or Q₂=−ρQ₁ in the reduction. In particular Y(Q₁)=±Y(Q₂) in the residue field.

The numerical shift points are

    Q₁=(1081226513865/4, 1148868987373426171/8),
    Q₂=(108247856225448, 1126234835786128749556).

This gives a finite set from the primes dividing 6d, the coordinate denominators and the numerators of Y(Q₁)±Y(Q₂). For a direct finite-field check put r³=y_Q+4d and s³=y_Q−4d. Both cube roots are rational and rs=x_Q for these two kernel points. The slope m of the chord through −P and −Q satisfies

    f_Q(P)=m³−3x_Q m−2y_Q.

Indeed the third point of the chord is P+Q. The sum of the three intersection abscissas is m², so the sum of the ordinates at −P and P+Q is m³−3x_Q m−2y_Q. The three slopes in the zero fiber are ωʲr+ω⁻ʲs. The quadratic discriminant for the other two intersections of the line through −Q of slope m is m⁴−6m²x_Q−8m y_Q−3x_Q². These formulas enumerate all finite rational common-zero centers in each listed residue field; finite poles cannot be zeros. Cubic descent of the pivot provides an additional necessary residue character whenever its value is a unit. The only good primes with a remaining common zero are 19, 67 and 607, with one residual center each, respectively (4,7), (25,22), (79,400).

## The primes dividing d

All eight prime divisors p of d are greater than three and occur simply. On the model y²=x³+16d² the nonsingular component E₀ reduces to the smooth part of y²=x³, with additive parameter t=−x/y and t(O)=0. A point with singular reduction has v(x)>0 and v(y)=1. Its y is congruent to either 4d or −4d modulo p². From (y+4d)(y−4d)=x³, the order of its isogeny-descent class is then 1 or 2 modulo three. Thus every member of K belongs to E₀. For points in K the t reduction is additive. For P in P₀+K its component is determined explicitly by subtracting jT, with T=(0,4d) and j∈{0,1,2}, until the point is in E₀.

Write t for the additive residue of P−jT and sᵢ for that of Qᵢ. If j≠0 then

    fᵢ(P)/(64d²) ≡ (t+sᵢ)³−t³  mod p.

In fact Y(T+R)=4d−64d²/(Y(R)+4d), and Y(−T+R)=−4d−64d²/(Y(R)−4d). On E₀ the reciprocal of Y(R) reduces to −t³, also at the identity by regular extension. If j=0, at t and t+sᵢ nonzero the cube class of fᵢ reduces to that of the same difference of cubes, since the denominator t³(t+sᵢ)³ is a cube. At t=0 or −sᵢ the pole has order divisible by three and leading coefficient a cube up to sign, and the displayed residue expression is then itself a nonzero cube. Here both sᵢ are nonzero at every p in question.

At none of the eight primes do the two residue expressions vanish simultaneously. A common class must therefore have exponent two at 7,31,37,883,1063, where j≠0; it has exponent zero at 13,73,1033, where j=0. So with U=7·31·37·883·1063 there remain initially 243 possibilities c=U²·2ᵃ3ᵇ19ᵉ67ᶠ607ᵍ with exponents 0,1,2. A sign is a rational cube. The possible Fermat twists [dc] are equivalently 980317·2ᵃ3ᵇ19ᵉ67ᶠ607ᵍ.

## Prime powers and remaining classes

At p=7 the two differences of reduced cubes above admit two simultaneous unit characters out of three, leaving 162 classes. At p=61 reduction in P₀+K gives two simultaneous unit characters and leaves 108. In the latter reduction a pole contributes class one and a zero residue is allowed as a wildcard. At the unique common zero for each of 19,67,607, the script checks all p lifts modulo p² with the smooth Weierstrass equation. No lift makes both ordinates vanish to order at least two, so nonzero exponents there must be one. There remain 32 classes.

At 2,3 use the integral model y²z+yz²=x³+((d²−1)/4)z³, with original affine coordinates (4x/z,(8y+4z)/z). For Q=(A/h²,B/h³) put

    u=Bz−h³(8y+4z),    t=4h²x−Az,
    N_Q=u³−3A u t²−2B t³.

Then f_Q=N_Q/(h³t³) wherever the displayed chord is finite with t≠0. Polynomial continuation gives the necessary condition c times a cube for the homogeneous value N_Q, allowing N_Q=0 at basepoints. This condition is unaffected by a common unit rescaling of the projective representative. Enumerate all primitive projective reductions modulo 8192 and 2187 in the three charts distinguished by the first unit, lifting the curve equation at every level. These complete reductions have 12,288 and 2,187 points. A zero residue of N_Q is left unrestricted. Any nonzero residue requires the valuation of c mod 3, and at 3 its residual unit also has to agree up to a sign modulo 9 whenever there are at least two remaining digits of precision. The prime-2 check leaves 24 classes. The prime-3 check leaves the following three Fermat twists:

    980317,   1190104838,   22611991922.

## Actual points on the associated Fermat twists

For either shift Q put r,s as in the first section, A=r+s and N=r²+rs+s². For a candidate pivot with f_Q(P)=c z³ put t=m−A. Since f_Q≠0, t≠0. The slope cubic gives c(z/t)³=1+3A/t+3N/t². Because N(r−s)=8d,

    X_R = 3Nc z / (U²t),
    Y_R = (3/2)Nc (6N/t+3A) / U³

satisfy Y_R²=X_R³−432β² for β=dc/U³. This is the actual rational point furnished by each shifted column, fixing the unique rational cube root z. For P=P₀ and c=U² it gives exactly (161148,−61397388) and (904908,−860567508) on the original β=980317 curve.

PARI gives rank one for each of the other two twists and rational torsion zero. Explicit generators are

| Twist β | X coordinate | Y coordinate | Eclib saturation bound |
|---:|---:|---:|---:|
| 1190104838 | 474247201/49 | 5888808182447/343 | 2 |
| 22611991922 | 2864489744276662593/29653528804 | 4212413283025881814151658465/5106396967106408 | 4 |

Each saturation run returns success one, unchanged index one and no incomplete prime. The second point came from 16507/4176 on a minimized binary quartic of its 2-cover. Thus at a good prime all possible rational ordinates of R are in the reductions of the cyclic group generated by the listed point.

For β=1190104838, at p=103 its reduced subgroup has order 13. There are 37 possible pivot reductions. Only two attain a permitted first ordinate and neither attains a permitted second one. For β=22611991922, at p=29 the whole cyclic group reduces to the identity. None of the 30 possible pivot reductions attains even the first ordinate. The calculation evaluates the rational degree-two chord-slope morphism on the elliptic curve, using the tangent at P=Q and the vertical slope at P=O or −Q. It treats m=A as the infinite ordinate and substitutes the finite limit for m=∞. The coefficients of this fractional-linear ordinate map are units as required at the respective primes. This eliminates both extra classes, proving the claim.

From this directory run shift_classes.py, shift_class_local_sieve.py, shift_prime_powers.py and rank_one_shift_sieve.py in order. The GP rank transcript, both eclib saturation inputs and outputs, and the recovery of the second rank-one generator accompany this proof. This is a numerical cube-class classification for two specific translated columns, not a determination of all rational points in the original surviving class.
