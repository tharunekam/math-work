# The exact nonnegative saturation polynomial for a normalized finite B_h set

Let F={0=a₀<a₁<⋯<a_{m−1}}⊂ℕ, with m,h≥1. Assume that equal sums of h entries of F, repetitions allowed, have the same multiplicities. Write B(F) for the union of F and all x∈ℕ for which F∪{x} fails this property. Counting the old sites gives a bound on the least admissible fresh natural number.

Let c(h,j) be the number of j-element subsets of {1,…,h} whose entries have greatest common divisor one. Adopt the zero convention for binomial coefficients outside their range. The unrestricted saturation polynomial from [the all-orders count](SharpSaturationPolynomialAllOrders.md) is

    S_h(m)=Σ_{j=1}^h c(h,j) C(m,j) C(m+j−1,j−1).

**Theorem.** The maximum of |B(F)| over normalized m-site B_h sets is exactly

    S⁺_h(m)=S_h(m)−(1/2)Σ_{j=1}^{h−1} c(h,j+1) C(m−1,j) C(m+j−1,j).

For h≥2 the two highest coefficients are 1/(h!(h−1)!) at m^(2h−1) and −1/(2((h−1)!)²) at m^(2h−2). In particular

    S⁺_3(m)=(2m⁵−3m⁴+32m³−33m²+26m)/24.

The first six values at h=3 are 1, 8, 37, 121, 320, 731.

## Reflection at the distinguished zero

The primitive obstruction forms are λ=c/k, where c∈ℤ^m, p=Σcᵢ⁺≤h, q=Σcᵢ⁻<p, k=p−q, and gcd(c)=1. The forms include all m projections. Every unavailable natural number is an integral nonnegative value λ·a. Conversely every such value is unavailable. Indeed a new site x in a collision appears with different multiplicities on the two sides after cancellation, since the old sites already form a B_h set. Removing all common summands yields kx plus q old terms against p old terms. Division by the common coefficient gcd gives the primitive representation. In the converse direction, the identity kx plus q old terms equals p old terms can be padded to length h. A fresh x supplies distinct multisets.

The reflection λ↦2e₀−λ sends λ·a to its negative. Whenever λ₀≥1 this reflection is an obstruction form. For a direct check put P=Σ_{i>0} cᵢ⁺ and Q=Σ_{i>0} cᵢ⁻. Then c₀=k+Q−P≥k and old positive mass is c₀+P. The reflected coefficient at zero is 2k−c₀ and the outside vector changes sign. If c₀≤2k, the new positive mass is Q+2k−c₀=k+P≤c₀+P. If c₀>2k, it is Q=c₀+P−k. The sum of reflected coefficients is k, and their gcd is one because gcd(k,c)=1. Reflection is an involution on the pairs it constructs.

Every form with λ₀>1 has its own distinct mate with λ₀<1. Every nonprojection form with λ₀=1 has its own distinct mate with λ₀=1. At most one distinct positive integer can arise per such pair, and the projection e₀ already supplies zero. Thus at least

    D_h(m)=#{λ:λ₀>1}+(#{λ:λ₀=1}−1)/2

are lost from the unrestricted count. Forms whose values happen to be nonintegral or equal can only decrease the count.

## Counting the loss

Fix k and let u=(c₁,…,c_{m−1}). When λ₀≥1, its positive and negative masses P,Q obey P≤Q≤h−k, and c₀=k+Q−P. The primitive condition is gcd(k,u)=1. The only primitive solution with u=0 is k=1, which gives the distinguished projection. Pairing u with −u gives

    2D_h(m)=Σ_{k=1}^h #{u≠0: max(P(u),Q(u))≤h−k and gcd(k,u)=1}.

Let L_t(d) count the zero-sum integer vectors on d+1 slots with positive mass at most t. Appending the balancing slot to a signed vector on d slots shows that L_t(d) counts max(P,Q)≤t on those d slots as well. The binomial expansion proved in the all-orders count is L_t(d)=Σ_{j≥0} C(d,j)C(d+j,j)C(t,j). Möbius inversion of gcd(k,u)=1 yields

    2D_h(m)=Σ_{b=1}^h μ(b) Σ_{t=0}^{⌊h/b⌋−1}(L_t(m−1)−1).

Indeed for k=bℓ the rescaled budget is ⌊h/b⌋−ℓ, and omitting zero accounts for the subtraction of one. Sum over t using Σ_{t<T}C(t,j)=C(T,j+1). The remaining factor Σ_b μ(b)C(⌊h/b⌋,j+1) counts the coprime subsets c(h,j+1). This proves the displayed loss. For the two highest powers use the oddness of S_h established in the all-orders count and the top term j=h−1 of D_h, where c(h,h)=1.

## Simultaneous attainment

For m=1 take F={0}. Otherwise put D=lcm(1,…,h), choose an integer radix B>4Dh+2, and take

    T=D(4hD+1)B^(m+1),       a₀=0,       aᵢ=T+D B^(i−1)    (1≤i<m).

Equality of h-fold sums forces equality of the numbers of positive entries, since the bounded power terms cannot compensate even one T. The base-B digits then force equality of all positive entry multiplicities and finally of the zero multiplicities. Thus the row is B_h.

Each form has integral output since all positive sites are multiples of D. It has leading term (1−λ₀)T and power digits Dcᵢ/k. The digits have magnitude at most Dh. A nonzero difference of leading coefficients is at least 1/D. The choice of T makes this leading difference dominate the sum of all digit differences. With equal leading coefficients, distinct outside digit vectors give different values by reduction at the lowest differing base-B power. Outside coefficients determine the missing coefficient since Σλᵢ=1. All forms therefore give distinct integers. Signs are positive for λ₀<1 and negative for λ₀>1. Among λ₀=1 the unique zero is e₀ and exactly half the others give positive values by reflection. This attains the asserted bound simultaneously.

## Consequences for greedy extension and Pareto-minimal rows

For every normalized finite B_h set F, its least admissible fresh natural number is at most S⁺_h(|F|), since there are S⁺_h(|F|)+1 nonnegative integers through this bound. The ordinary greedy sequence beginning with zero therefore has its n-th term at most S⁺_h(n−1) for all n≥2. Any smaller skipped numbers remain excluded under extensions, so the globally least admissible fresh site agrees with the usual increasing greedy rule.

The same endpoint bound holds for every coordinatewise Pareto-minimal normalized increasing n-site B_h row. Remove its largest site. Reinserting any smaller fresh admissible site would strictly decrease at least one sorted coordinate and increase none, contradicting Pareto minimality. The row's actual last site must thus equal the least admissible fresh site of its (n−1)-prefix. This argument bounds the last coordinate. It does not require earlier prefixes to be Pareto-minimal. The polynomial bounds the cardinality of the forbidden set sharply; its extremal rows do not guarantee sharpness for the position of the first hole.

These are finite statements. They do not decide the Erdős 41 infinite cubic-growth question.
