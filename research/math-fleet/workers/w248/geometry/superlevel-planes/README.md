# The two planes inside translated balls and upper word-distance layers

Let the original signed graph on G=SL₂(ℤ/n) have right marks S,S⁻¹,T,T⁻¹. Write A_d for its upper set of all signed vertices with distance at least d, and O_d for the members of A_d outside the union of the two planes a=d and a=−d. Here a and d in the plane equations are diagonal matrix entries. The comparisons below apply at every distance, independently of the size or structure of its sphere. They do not require an inward matching hypothesis.

### A four-word cover and a sharp short weighted cover

At every odd modulus, one of the four right words 1, S, T², ST⁻¹ carries each signed matrix off both planes. For a word matrix w=(e,f;g,h), planarity of xw gives a row (e,g,εf,εh) annihilating the four entries of x for some ε∈{1,−1}. For these four words the determinant of the four rows is +2 or −2 for all 16 sign choices. Because 2 is invertible, their simultaneous equations would force x=0. As each right word defines a bijection, |A_(d+2)|≤4|O_d|.

The companion integer certificates strengthen this comparison. With nonnegative integer weights c_w supported on right words of length ≤r, verify that for each matrix at least the fraction θ of the weight moves it off both planes. An element of A_(d+r) multiplied by any of these words remains in A_d. Summing over it and using the injectivity of each separate right multiplication proves θ|A_(d+r)|≤|O_d|. The same argument applies inside an r-neighborhood of any specified set. By keeping the individual lengths one obtains the more precise convolution inequality

    θ |A_j| ≤ (∑c_w |O_(j−|w|)|) / (∑c_w).

Interpret negative subscripts as zero distance. For each radius one exact guaranteed fraction is listed below.

| moduli | r=2 | r=3 | r=4 | r=5 |
|---|---:|---:|---:|---:|
| All odd n≥3 | 1/3 | 1/3 | 1/3 | 1/3 |
| All n≥5 | 3/8 | 103/212 | 5136/10003 | 5271/10000 |
| Odd n≥7 | 3/8 | 1/2 | 6007/10001 | 6483/9998 |

The constant 1/3 for the full odd family is sharp at every radius ≥2. In the original 24-element signed group at n=3 exactly 16 matrices satisfy at least one equation a=±d. Averaging any probability distribution on marks over that group gives off-plane mass 1/3. The other rows are certified lower bounds. All estimates count original signed matrices, including vertices on the two lifts of a pure translation.

### Verification for all moduli

The verifier constructs each projective integral ball from the actual three right marks s,t,t⁻¹, using literal 2 by 2 matrix products and identifying only simultaneous sign. Any fixed lift of each word works. For each word w form the two rows above. At every odd characteristic these rows for the complete radius-two ball span four-space by the four-word minor ±2. Suppose the rows vanishing at a nonzero candidate vector have rank ≤3. Extend them to three independent rows by adding rows from the full list if necessary. A normal to their span gives a superset of the original planar word mask, so nonnegative weights can be tested on these larger masks.

For an independent triple modulo a prime p the four 3×3 signed cofactors cannot all vanish modulo p. Dividing by their common integral gcd gives a primitive normal to the triple whose reduction spans its kernel. For each such primitive normal the rational mask is enlarged modulo p exactly at the prime factors of its nonzero row evaluations. The C++ certificate tests these finitely many possibilities for p>19. For p=5,7,11,13,17,19 it runs through all determinant-one matrices modulo p. A nonplanar image over any divisor of n is nonplanar modulo n.

Every odd n has a prime divisor. For n≥5 having no prime divisor ≥5, one of 6, 8, 9 divides n. For odd n≥7 whose prime divisors belong to {3,5}, one of 9, 15, 25 divides n. These composite divisors were also checked directly. This covers the three stated ranges. The verifier is deliberately conservative on singular projective normals. It uses a finite superset of possible masks and does not assert that they all occur at determinant one.

Compile and check with C++17 and standard Python 3.

    c++ -std=c++17 -O3 window.cpp -o window
    python3 check.py ./window

The output reproduces window-receipt.json. Fixed integer weights, not a numerical optimization routine, are the inputs to this verification.

### Uniform power saving in every translated integral ball

Let Γ=PSL₂(ℤ) with the integral projective marking s,t,t⁻¹ and B_j its closed word ball. Its size is comparable to φ^j, where φ=(1+√5)/2, by the integral Fibonacci sphere formula. Let σ_n denote the least positive word length of a nonidentity element in the kernel of Γ→SL₂(ℤ/n)/{±I}. There is an absolute C such that for every n, every signed modular g and every integer r≥1 with 4r<σ_n, at most

    C √(r+1) φ^(2r/3)

members w of B_r make gw planar. In particular this applies to centers far outside the integral injectivity ball. Choices of signed word representatives do not matter for these two plane equations.

Write u=⌊r/3⌋, v=r−u. Every integral w in B_r has a factorization a b, with a∈B_u and b∈B_v. For each of the two plane conditions consider the bipartite incidence tr(Uab)=0 in ℤ/n, with U=g or diag(1,−1)g. All factors have determinant ±1. A traceless such matrix squares to a scalar ±I by Cayley–Hamilton, so its projective class is an involution in the group of determinant-±1 modular matrices modulo ±I.

Fix distinct prefixes a₁,a₂ having a common successful suffix b₀. For every other common suffix b=b₀h the two involutions y_i=Ua_i b₀ both invert h because y_i h are also projective involutions. Hence y₁⁻¹ y₂=b₀⁻¹a₁⁻¹a₂b₀ centralizes h. Conjugating by b₀ shows that b b₀⁻¹ commutes with a₁⁻¹a₂ modulo ±I. The commutator of the two integral words has length ≤4u+4v=4r. By the systole assumption it already vanishes in Γ. The element a₁⁻¹a₂ is nonidentity in Γ.

The centralizer of any nonidentity element of C₂*C₃=Γ is cyclic. For an elliptic element the vertex stabilizer has size ≤3. For a hyperbolic element its centralizer acts on its translation axis by translations with trivial pointwise kernel, since edge stabilizers are trivial. Its distinct powers therefore have uniformly separated translation distances. In the word metric of the free product factors, a word of modular length 2v has factor syllable length ≤4v (t is a product of two finite-factor letters). The cyclically reduced syllable length of a hyperbolic power is at least its absolute exponent. Thus at most 8v+1 possibilities occur for b b₀⁻¹, including the smaller elliptic case. This bound requires no global choice of a short conjugating word.

Let E count incidences for one plane. Summing the number of ordered pairs of distinct successful prefixes over suffixes and applying Cauchy–Schwarz gives

    E² / |B_v| − E ≤ |B_u|(|B_u|−1)(8v+3).

Consequently E ≤ |B_v| + |B_u|√((8v+3)|B_v|), with an absolute multiple of √(r+1)φ^(2r/3) after substituting the ball sizes. Sum over the two plane conditions to obtain the assertion.

Draw the fixed signed lifts of B_r uniformly. Each such right multiplication is bijective on the original signed group. The same double count as before now gives, for every d and 4r<σ_n,

    |O_d| ≥ (1 − C√(r+1)φ^(−r/3)) |A_(d+r)|.

At a diameter vertex, its translated projective ball at depth r is injective because 2r<σ_n. Outside the planes the signed distances at both lifts agree, since any shortest projective spelling contains a rotation and either signed lift can be chosen by flipping a rotation sign. The upper off-plane support there therefore contains at least (|B_r|−C√(r+1)φ^(2r/3))/4 distinct orbits of inversion and conjugation by diag(1,−1). These estimates bound residual upper populations; they do not settle the original adjacent-sphere inequality for general ranks.

### Smaller window with an integral divisor bound

Let H bound the absolute entries of integral matrices in B_r. If n>24H⁴, the integral members satisfying one given modular plane tr(Uw)=0 all lie in a rational linear hyperplane: any four independent coefficient rows would have nonzero determinant of absolute value ≤24H⁴ divisible by n. Divisibility follows by multiplying the modular equations by the adjugate and using that the entries of U generate the unit ideal. Choose a nonzero integral normal of size O(H³) to their rational span, adjoining coordinate rows to reach rank three if needed. By switching row or column positions, with the corresponding harmless change of determinant sign, assume the coefficient δ of the bottom-right entry is nonzero.

For w=(a,b;c,d), the equations αa+βb+γc+δd=0 and ad−bc=1 imply

    (δb+γa)(δc+βa)=(βγ−δα)a²−δ².

For determinant −1 the final sign is reversed. The nonzero right-hand sides have magnitude bounded by a fixed power of H; the divisor bound then gives O_ε(H^ε) possibilities for (b,c) at each a. At at most two values of a the product vanishes, with O(H) choices on either factor line. For each a,b,c the fixed nonzero δ determines d. Thus the two planes together meet any translated ball in O_ε(H^(1+ε)) points. With the sharp integral marked norm bound H≪α₀^r, α₀=((3+√13)/2)^(1/4), this gives the stated power saving at n≫α₀^(4r).
