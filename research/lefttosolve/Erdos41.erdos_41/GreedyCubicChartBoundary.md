# Exactly four greedy sites can occur at an arbitrary step of an affine cubic log line

Start the ordinary greedy B₃ set with its least possible element 0. Its first five elements are 0,1,4,13,32. The four-site prefix occurs as an injective affine image in a genuine nine-site cubic Bose chart, using a nonunit cyclic multiplier. Five sites are impossible over every field, even without a primitivity requirement on the step. The earlier [primitive-chart classification](AffineCubicUniform014.md) excludes the four-site prefix at a primitive step. Thus allowing a nonunit step genuinely changes the last attainable rank. This is specific to the greedy prefix and to log-line constructions.

## Two coefficient identities

Take a field extension L/k and z of degree three. If 1,z,z⁴ lie on an affine k-line, this line is 1+(z−1)k, and R₄(z)∈k for R_n(X)=1+⋯+X^(n−1). Consequently the minimal polynomial is m=X³+X²+X+c for some c∈k. Its irreducibility gives c≠0,1: at c=0 it has a zero root, and at c=1 it has root −1 in every characteristic.

Write R_n modulo m over Z[c] in the basis 1,X,X². The coefficient of X for R₁₃ is 3c(1−c). Thus four collinear powers 1,z,z⁴,z¹³ force characteristic three. In characteristic three the coefficient of X² for R₃₂ is c⁵(c−1)³. It cannot vanish. The calculation uses the recurrence for multiplication by X,

    (a,b,d) ↦ (−cd, a−d, b−d).

Summing the vectors for the first n powers gives the displayed coefficients. This excludes the fifth point everywhere. In a cubic Bose chart, the field element represented by the difference between the first two logs is a ratio of two different points of θ+k, so it has degree three: the ratio (θ+r)/(θ+s) recovers θ via a fractional linear transformation. Division by the first chart point reduces any translated, injective input multiplier to the affine-line argument, regardless of its order.

## An explicit four-site chart

Let g be the class of X in F₃[X]/(X⁶+X+2); it has multiplicative order 728. Let k=F₉ and z=g³⁸, of order 364. For the three exponents 1,4,13, the discrete logs of z^n−1 are respectively 254,709,527. Their pairwise differences are multiples of 91, the exponent step of k*. Thus 1,z,z⁴,z¹³ are distinct and collinear over k. After dividing the line by z−1 and multiplying by g⁹¹∈k*, its logs to base g are

    67, 294, 331, 462, 518, 565, 603, 629, 717.

This affine line has direction k and contains the primitive element g⁶⁷, so it is the classical cubic Bose line g⁶⁷+k. The input map n↦38n−163 (mod 728) gives the claimed four-site realization in base g; changing to the primitive log base g⁶⁷ is a unit change.

In fact the characteristic-three mechanism produces every exponent (3^j−1)/2 on the same line whenever the first three hit. Adjoin s with s²=z. The relation z⁴=A z+1−A gives s⁹=A s³+(1−A)s. The pair s,s³ then spans every s^(3^j) with coefficients summing to 1: cubing preserves the coefficient sum and s⁹ reduces with that same sum. Dividing by s writes z^((3^j−1)/2) as an affine combination of 1,z. In a finite field these later residues can repeat. Exponent 32 is the first ordinary greedy choice after 13, and it falls outside the line.

The exact replay verifies the polynomial coefficients over the integers and modulo three, all 35 unordered triple sums, the greedy construction, and the explicit finite field example. The unrelated rank-15 minimizing prefix and the earlier universal five-site decoder are treated in [BoseFourPointObstruction.md](BoseFourPointObstruction.md) and [UniversalFiveLogLine.md](UniversalFiveLogLine.md).
