# An effective bound in terms of the radical of a cyclotomic index

Consider a whole cyclotomic value with Φ_d(3) = k⁴ + 1. After the signed-repunit and pure-power-of-two exclusions in the adjacent directory, write r = rad(d), v=d/r. The previously proved valuation and sign test requires r to be twice a product of a positive even number of distinct odd primes, and 4 to divide v. This note proves the further necessary condition

    3^v ≤ 2 + 2^(3D + v₂(D!) + 2),    D = φ(r)/4.

In particular v < φ(r). This gives an effective finite test for all exponents supported on any fixed radical, without an a priori cutoff on d. The elementary modular replay tests every remaining exponent for each admissible r up to the reported radical limit. The root problem also permits proper divisors of exponential sequences. Its original existence assertion stays open.

## A fourth root at infinity

Let m=φ(r)=4D. Each of the at least two odd prime factors contributes a factor 2, and m≥8. The cyclotomic identity gives Φ_d(3)=Φ_r(B), B=3^v. Reciprocal symmetry gives
    (Φ_r(B)−1)^(1/4) = B^D F(1/B)^(1/4),   F(z)=Φ_r(z)−z^m.
Use the branch taking value 1 at zero. The product Φ_r(z)=∏_{e|r}(1−z^e)^μ(r/e) implies that on |z|≤1/2 the absolute value of its logarithm is at most
    ∑_{e≥1} −log(1−2^(−e)) ≤ 2∑_{e≥1}2^(−e)=2.
Here the branch of each logarithm takes value zero at zero. Consequently e^(−2)≤|Φ_r(z)|≤e² and |z|^m≤1/256. The closed disk contains no zero of F, and |F(z)|<9. Its analytic fourth root has modulus less than 2 there.

Write F(z)^(1/4)=∑ a_j z^j. Cauchy's estimate gives |a_j|≤2·2^j. For B>2, the polynomial T(B)=∑_{j=0}^D a_j B^(D−j) consequently satisfies
    |(Φ_r(B)−1)^(1/4) − T(B)| ≤ 2^(D+2)/(B−2).
At real 1/B the branch has positive value by continuity, so this estimates the actual positive fourth root.

## Exact dyadic denominator

The coefficient of z in F(z) is −μ(r)=1. For j≥1, the binomial b_j=(1/4 choose j) has exact reduced denominator 2^(2j+v₂(j!)). Indeed
    b_j = ∏_{i=0}^{j−1}(1−4i)/(4^j j!).
For each odd prime power p^a, every block of p^a consecutive indices contains exactly one multiple of p^a among the displayed factors. Its exponent in the numerator is therefore at least that in j!. The numerator is odd. These exact dyadic denominator exponents increase strictly in j.

For j≤D the binomial expansion of F(z)^(1/4) gives a_j as b_j times the jth power of its linear coefficient, plus an integer combination of b_i with i<j. The linear coefficient is 1, so a_j has exactly the same reduced denominator as b_j. For any integer B, the last term a_D in T(B) is the unique term with its maximal dyadic denominator. Thus T(B) is an odd multiple of 1/S where S=2^(2D+v₂(D!)). It has distance at least 1/S from every integer.

If the true fourth root is an integer, the tail bound forces B−2≤2^(D+2)S, proving the claim. Since v₂(D!)≤D−1, the right side for B is at most 2+2^(4D+1), strictly below 3^(4D) for D≥1. Hence v<φ(r). This reasoning also supplies a bound at every integral base B>2, regardless of whether it is a power of three.

## Exhaustive replay

For each eligible squarefree even r, enumerate v=4u with 4u<φ(r) and every prime of u dividing r. Unique factorization makes this enumeration complete and duplicate-free. The Möbius product evaluates Φ_r(3^v) in prime fields. A field is used only when 3 has multiplicative order not dividing rv, so all denominators are units. Reject precisely when Φ_r(3^v)−1 is a non-fourth-power in that field. The replay cross-checks the small cases by genuine integer division and compares their exact integer fourth roots. All products of exponent indices in this replay are safe integers at its documented limit.

Run `node radical-search.cjs 1000000`. The machine-readable receipt gives counts and all surviving indices.
