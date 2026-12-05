# A finite decision for each fixed positive rational exponent

Let `a>b≥1` be coprime positive odd integers with `3∤ab`, and let `n` range over even dimensions with both integers invertible modulo `2^n−1`. The monomial exponent satisfies `bd≡a` modulo this order. Interchanging the indices passes to the inverse permutation, so the order of the two indices is immaterial. The equal normalized pair only gives Frobenius. The integer case already has the sharper companion criterion.

Put
```
g=(b−1)(b−2)/2,       M=b(a−1),
G=1+M²(2M+3g−3),      J=9b+12b²+3(2g−2+2M),
C₀=b lcm(ord_a(2),ord_b(2)),
```
with `ord_1(2)=1`. Choose an even integer `m` satisfying `2^(m/2)≥2G+J` and `gcd(m,C₀)=gcd(2,C₀)`. Test all unordered pairs `{x,x+1}` away from the endpoints in the field of degree `m`. Set `u=x^(1/b)`, `v=(x+1)^(1/b)`, and retain a pair only if `u^(a−b)≠v^(a−b)`. These unique roots exist: since every prime order for a divisor of `ab` divides `C₀` and exceeds two, the test degree is eligible. Count the retained input pairs at each output `u^a+v^a`.

If an output has three retained pairs, every sufficiently large eligible even dimension has differential uniformity at least six. If no output has three, infinitely many eligible even dimensions give four-uniform permutations. An even test degree `m=O(log(ab))` exists. The test therefore runs in time polynomial in the *numerical* product of the two indices, including a naive exhaustive field sweep.

## Splitting and simple pairs

On the smooth projective Fermat curve `U^b+V^b=Z^b` let `φ=(U/Z)^b` and `R=(U/Z)^a+(V/Z)^a`. The denominators are invertible in the finite-field dimensions under consideration, so the finite ordinary derivative corresponds to `R`, with swapping coordinates giving the companion input. The Fermat genus is `g` and `deg φ=b²`.

The b points at infinity correspond to the b-th roots of unity `V/U`. At all but `[1:1:0]`, `R` has a pole of order a, since `gcd(a,b)=1`. At the remaining point use `w=Z/U` and `v=V/U`. The relation `v^b=1+w^b` shows that `v−1` has order b because b is odd; hence `1+v^a` also has order b. There the pole order is `a−b`. Thus `deg R=M=b(a−1)`. For `b>1` the poles of odd order a imply separability. For `b=1` the map is the separable positive monomial derivative. On the affine locus off the endpoints differentiation along the Fermat equation gives `dR/du = u^(b−1)(u^(a−b)+v^(a−b))`. This proves the simplicity test used in the algorithm.

At output zero the ratio `ζ=v/u` runs through the nonidentity a-th roots of unity. For each `ζ`, the equation `u^b=1/(1+ζ^b)` has b distinct solutions. This accounts for all M sheets, with no repetition. In the field of degree `l=lcm(ord_a(2),ord_b(2))`, all a-th and b-th roots of unity are present. Every nonzero element of that field is a b-th power in its degree-b extension, since `(2^(lb)−1)/(2^l−1)≡b≡0 mod b`. Thus all M simple points above zero are in degree `C₀`. Locally each lifts over the formal series field at output zero. The constants of the full splitting field of the cover, hence each geometric triple-component orbit length, divide `C₀`.

## From finite witnesses to all large even dimensions

The proper triple fibre product, its genus bound `G`, and the cost `(9b+12b²)M²` for discarding endpoints, infinity and overlapping pairs are exactly as in the companion Fermat cubic-bound proof. For the test-to-geometry converse, exclude ramified coordinates as well. Riemann–Hurwitz for the separable map `R` bounds the number of geometric ramification points by `2g−2+2M`, the degree of its different. The combined loss is at most `J M²`. A triple of ordinary simple distinct pairs is a smooth point of the triple curve, since the map to the output line is étale in all three coordinates. It lies on a unique geometric component, which must then be defined over degree dividing both the witness degree and `C₀`.

Conversely an admissible component over degree dividing `m` (one generically giving three distinct input pairs under `φ`) has by Hasse–Weil an admissible simple point over the test field, since `q=2^(m/2)≥2G+J` gives `q²+1−2Gq−J M²>0`. Thus a positive test detects precisely whether an admissible component is defined over the four-element field. In that case all eligible even degrees with `2^(n/2)≥2G+9b+12b²` have at least six actual inputs, without requiring their simplicity. The convenient bound `2^(n/2)≥7M³` suffices for proper fractions, since `b²≤M`. Indeed the exact right hand side is `2+M²(4M+3b²−9b)+9b+12b²`.

If the test is negative, choose an even L divisible by `C₀`, by the periods of all geometric points over critical or endpoint output values, and by the periods of the finitely many geometric components. Over degrees `n=2+kL` the ordinary points above those values have the same rationality as over the four-element field; hence they cannot supply six distinct inputs, even after accounting for the two endpoints at output one. Any other six-input witness would be a smooth triple on a unique component whose field degree divides `gcd(C₀,n)=gcd(C₀,2)`, contradicting the negative test. All such degrees are permutation dimensions, and the four-element subfield gives four inputs above one.

For the logarithmic test degree choose a prime `p not dividing C₀` above `log₂(2G+J)` and use `m=2p`. Both `C₀` and the cutoff are polynomially bounded in `ab`. As in the integer one-field test, the prime number theorem gives such a prime of size `O(log(ab))`. For applications seeking only positive certificates, the witness field may be *smaller* than the Hasse–Weil cutoff, and can be odd. A single simple triple in any degree `m` with `gcd(m,C₀)|2` already supplies the required F₄-defined component.

## Checked proper ratios

Across all 3,202 odd coprime pairs `1<b<a≤255` with `3∤ab`, every one has an explicit simple triple in a field of degree between 3 and 19 whose degree satisfies `gcd(m,C₀)|2`. The CSV lists its binary field polynomial, output and three input representatives. A separately written verifier proves field irreducibility by binary Frobenius gcds, reconstructs all b-th roots by binary polynomial exponentiation, checks the six actual inputs and their common output, checks simplicity, and confirms the range is complete. Thus all these ratios admit the uniform `7M³` eventual obstruction independently of their individual valuation patterns. For example `7/5` already has pairs represented by 28, 44, 48 at output 25 over the degree-7 polynomial represented by 131.

The Fermat degree calculation and the cubic positive bound also occur in the W104 toolchain worker's transfer of the earlier splitting-curve argument. This proof uses the simple zero fibre to bound all constant degrees explicitly and to give the necessary-and-sufficient one-field decision.
