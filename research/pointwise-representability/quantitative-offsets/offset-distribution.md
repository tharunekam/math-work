# How small can a successful restricted offset be?

Session `sess-20261208-2234-4020`. Written proof using published analytic theorems. The finite Lean files in this directory's accompanying verification packet cover only the arithmetic and counting statements specified in their receipts.

Write E for the nonnegative integers x²+y². For a represented n write L(n) for the least T=4ᵃ9ᵇ+4ᶜ25ᵈ with n−T in E. Count offsets by their integer value, disregarding multiplicity from exponents or square coordinates. Fix a residue r in {1,2,3,5,6,7} modulo eight. Let Nᵣ(X,Y) count integers X<n≤2X in that residue with L(n)≤Y. Throughout log is natural and the denominator of a proportion is the length X of the whole interval. All constants are absolute or depend on the fixed residue.

## Statements

Put A=log 4, B=log 9 and D=log 25. Let K be the Landau–Ramanujan constant.

| r | j | Cᵣ |
|---|---:|---:|
| 1,2,5 | 4 | 1/(4A²BD) |
| 3 | 3 | 1/(ABD) |
| 6 | 3 | 2/(ABD) |
| 7 | 2 | 3/(BD) |

1. If Y tends to infinity with log Y=o((log X)^(1/(2j))), then Nᵣ(X,Y) is asymptotic to (KCᵣ/4) X(log Y)^j/√log X. The same leading term counts inputs with exactly one successful offset at most Y.
2. At Y=exp(c(log X)^(1/(2j))) with fixed c>0 the fraction Nᵣ(X,Y)/X differs from (KCᵣ/4)c^j by at most O(c^(2j))+o_c(1). The O constant is independent of c for 0<c≤1. This is a small-c estimate for the distribution, not a limiting law for fixed c.
3. Some absolute 0<c₁<c₂ and η>0 give at least ηX inputs in each residue class in (X,2X], for all sufficiently large X, with least offset between exp(c₁(log X)^(1/(2j))) and exp(c₂(log X)^(1/(2j))). The count may be restricted to inputs with just one successful offset below the larger cutoff by reducing c₂.
4. At least η'X inputs in the residue class have at least η'(log X)^(j−1/2) **distinct successful offsets** below X/2. One may simultaneously require L(n)>exp(c₀(log X)^(1/(2j))) for a sufficiently small c₀>0. Thus there are many actual representations on a positive proportion of integers in each class. These statements leave open the universal fixed-input assertion H2.

## Counting eligible offsets

A square modulo eight lies in {0,1,4}, and a sum of two squares lies in {0,1,2,4,5}. Label a dyadic exponent by 0, 1 or high (at least 2). The corresponding restricted square has residue 1, 4 or 0. An offset S is eligible in class r if r−S modulo 8 is in {0,1,2,4,5}. This condition depends only on its value. For r=1,2,5 the two dyadic exponents can both be high. For r=3 only (0,high) and its transpose have maximal dimension. For r=6 the maximal pairs are (0,high), (1,high) and their transposes. For r=7 the complete list is (0,0),(0,1),(1,0). Every maximal pair leaves residual class 1,2 or 5 modulo 8.

The number of pairs (a,b), a≥2, b≥0, with 4ᵃ9ᵇ≤Y is (log Y)²/(2AB)+O(1+log Y), by summing integer parts in a right triangle. Fixing a at 0 or 1 instead gives log Y/B+O(1). Use D in place of B for the other root. The product count with each summand at most Y/2 is a lower bound for the tuple count with sum at most Y. The product with each at most Y is an upper bound. Their leading coefficients agree, with errors O((1+log Y)^(j−1)). Multiplying and adding the maximal types gives the constants in the table.

To count distinct values, suppose U+V=W+Z with U,W of the first type and V,Z of the second. Divide by Z and apply the characteristic-zero S-unit theorem to U/Z+V/Z−W/Z=1 in the rank-finite group of rational {2,3,5}-units. It gives finitely many triples with no vanishing subsum. Each fixes U/V, and hence b,d and a−c by valuations at 3,5 and 2. The original four terms are fixed up to a common power of 4. There are O(1+log Y) realizations for each triple up to Y. For r=7 the dyadic exponents are bounded, giving O(1) instead. In a degenerate solution either the summands agree termwise (then the exponents agree), or the pair is swapped. A swapped pair forces the 3- and 5-exponents all to be zero. There are O((1+log Y)²) such tuples in total and O(1) for r=7. Thus the number of distinct eligible offsets is Cᵣ(log Y)^j+O((1+log Y)^(j−1)). The same leading coefficient holds when retaining only the maximal types. This use of S-units gives no numerical threshold for the asymptotic.

## A uniform bound for shared representations

For positive h write c(h)=∏(1+1/p), over primes p dividing h with p≡3 mod 4. Rieger's unconditional upper bound, in Kurlberg–Ueberschär Theorem 3.2, gives
`Σ_{u≤2X} 1_E(u)1_E(u+h) ≪ X c(h)/log X` for 0<h≤X. For every eligible offset T≤Y,
`Σ_{eligible S<T} c(T−S) ≪ (1+log Y)^j`.
Here and below S ranges over numerical offsets. To prove this bound it suffices to sum over exponent tuples for S. Fix a parity type and a,c,d. Discard the optional factor at 3 at a cost ≤4/3 and expand the product over remaining squarefree inert divisors e of T−S. For each e the congruence 4ᵃ9ᵇ≡T−4ᶜ25ᵈ (mod e) has at most one class of b modulo ord_e(9), as e is coprime to 6; the case e=1 has order 1. Restrict b to a range of O(1+log Y). Summing the weights over e≤Y gives at most
`Σ_{e≤Y}1/e + O(1+log Y) Σ_{(e,9)=1} μ²(e)/(e ord_e(9)) ≪ 1+log Y.`
There are O((1+log Y)^(j−1)) possible outer tuples. Removing S=T before the expansion ensures a nonzero divisor argument, even if different tuples give the same offset.

For completeness the order series converges by Romanoff's argument. All squarefree e with ord_e(9)≤z divide N=∏_{1≤k≤z}(9^k−1). The sum of 1/e for these e is at most ∏_{p|N}(1+1/p) ≪ log(2z). Indeed log N=O(z²); the product below max(3,log N) is O(log log(3N)) by Mertens' product estimate. Higher prime factors contribute O(1) to the sum of reciprocals since there are at most log N/log 2 such factors. Summing the reciprocal-order weight over dyadic z proves convergence. This supplies a bound uniform in the chosen offset, including T sharing many small prime factors with other offsets.

## First and second moments

Put k(n)=#{eligible S≤Y : n−S∈E} for n in the dyadic interval and residue class. Take 2≤Y≤X/2. The number for a single offset of maximal type is (K/4+o(1))X/√log X uniformly in S. For residual class 1 or 5 this follows from Prachar's theorem modulo 8. For residual class 2, divide by 2 to count odd norms up to half the cutoff. Odd norms have density asymptotic B(t)−B(t/2) where B(t)~Kt/√log t, since 2u is a norm precisely when u is a norm. Every odd norm is 1 modulo 4. Residual classes 0 and 4 have at most O(X/√log X) by Landau. The endpoint error is uniform because both translated endpoints lie in [X/2,2X], and the interval has length X. Zero remainders are absent in these ranges.

Write L=log Y. Uniformly as X,Y→∞ with Y≤X/2 the incidence sum is
`I=Σ_n k(n)=(KCᵣ/4+o(1)) X L^j/√log X.`
Every unordered overlapping pair at S<T contributes at most O(X c(T−S)/log X) even after dropping the residue constraint, by applying Rieger at u=n−T. The bound above gives
`H=Σ_n k(n)(k(n)−1) ≪ X(1+L)^(2j)/log X.`
The count with at least one hit lies between I−H and I. The count with exactly one hit satisfies the same bounds. This proves statements 1 and 2. Subtract the upper bound at c₁ from the singleton lower bound at c₂ for statement 3, taking c₁=c₂/2 and c₂ sufficiently small. Replacing log X by log n in a dyadic interval changes it by a bounded additive amount, which can be absorbed by slightly widening the two constants.

For statement 4 take Y=X/2, so M=L^j/√log X tends to infinity. Then I≫XM and Σk²=I+H≪XM². The entries k below a sufficiently small constant times M contribute at most I/2; Cauchy–Schwarz on the remainder gives ≫X entries above that threshold. Excluding entries with least offset below the small cutoff loses at most O(c₀^j)X+o(X), by the incidence upper bound. The resulting multiplicities count distinct ordered choices of the restricted terms at least once each, without counting signs, permutations of the free roots, or multiple parametrizations of one offset. The exponents j−1/2 are 7/2, 5/2 and 3/2 in the indicated classes.

## References

* [Ofir Gorodetsky, *Sums of two squares are strongly biased towards quadratic residues*, §1A](https://msp.org/ant/2023/17-3/ant-v17-n3-p06-p.pdf). Landau's theorem and the fixed-modulus Prachar asymptotic, including the leading coefficient.
* [Pär Kurlberg and Henrik Ueberschär, *Quantum ergodicity for point scatterers on arithmetic tori*, Theorem 3.2 and Remark 4](https://people.kth.se/~kurlberg/eprints/QE_rational.pdf). Uniform pair upper bound with its explicit shift factor.
* [J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie in a multiplicative group*](https://annals.math.princeton.edu/2002/155-3/p04). Finiteness of nondegenerate normalized triples.
