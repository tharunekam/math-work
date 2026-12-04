# Independent check of the coupled rank-26 coefficient sieve

The four producer scripts and four receipts pass review. For the three ordered pair-sum classes 1144421889, 349043376293530, and 137006962414679910, the strongest stated simultaneous density among ordinary basis coefficient vectors is

[
 rac{319863371339}{16137753327360000000}.
]

Relative to the nine allowable native cosets it is (319863371339/222356610000000). These are exact periodic counts for the selected necessary tests. The positive rational row requires a single triple of points meeting the product identity over the rationals, and a full grid requires further rows.

## Reduction and counting

On the ordinary curve (y^2=x^3-432d^2), the pair ratio is ([36d+y:36d-y]). The formula extends to the origin with value −1 since y has a pole there. At the good odd primes in the tables the finite pair coordinates cannot vanish simultaneously. For nonzero finite ratios, checking the product identity means multiplying three elements of the residue field. A zero and a pole in two different axes also satisfy the reduced homogeneous identity. Within one quotient label the ratio can take several values. The two boundary values have to occur on different axes; a single label permitting both values on the same axis is insufficient by itself.

For each modulus m and prime p, the m-quotient on each axis is the reduction image Q modulo mQ. The specified ordinary bases generate Q, so all quotient labels occur with uniform weight. For a set S of constraints at the same m, write R for the stacked linear map on coefficient vectors. A tuple of forbidden labels lies in its image exactly when it is annihilated by the left nullspace. All reachable tuples have probability (m^{-operatorname{rank}R}). The convolution in `combine.py` counts their zero left-nullspace sum. Inclusion–exclusion over forbidden tests gives the allowed count even when two same-modulus maps are dependent. Each excluded label list has distinct entries. All four moduli 2, 3, 5, 7 are prime, as required by the field elimination.

The native local algorithms record their relation vectors as rows in the LLL basis. The columns of their transposed kernel matrix parameterize the native kernel. The LLL matrix U acts on the left to return to ordinary coefficients, as is also visible in the producer's (U^{T}MU) Gram form. Thus each ordinary vector is (a+Tz), with (T=U K^T) separately on each axis. The three determinants have absolute values 864, 18 and 42. The nine rank-seven translates are pairwise distinct modulo the kernel. In every fixed joint coset, z is a free integral vector whose residues modulo pairwise coprime moduli vary independently by CRT. This justifies multiplication of the conditional densities within that coset, even when the original coordinates themselves obey congruences at primes dividing the index. Every one of the nine cosets has ambient density (1/653184); their conditional answers are summed with that weight.

At p=11 the three elliptic images are cyclic of order 12. The homogeneous test permits 166 of their 1,728 label triples. In a fixed native coset a label in one axis requires (v z=t-bmod 12). For the order-four component with an odd coefficient, the parity equation costs the rank computed jointly with the old parity tests. The lifts from a matching parity vector to order four have a second factor of one half, since the parity of the lifting vector in an odd-coefficient linear form is uniform. The three axes have disjoint coefficient supports, so these lift factors multiply. If every coefficient is even, an odd right side is impossible; division by two yields one parity equation if a coefficient is two modulo four, and otherwise the right side must vanish modulo four. The order-three component is an ordinary linear equation modulo three. CRT applies to (zmod 4,3,5,7). For each complete order-12 label triple, its mod-4 and mod-3 terms can be multiplied. The sums over compatible full label triples are performed after those products. Multiplying the p=11 marginal density by the ten-test density without label conditioning would generally give a different result.

## Independent recomputation

`reductions.py` starts from the rational ordinary generators. It reconstructs the finite images and quotient cosets using the elliptic law, then checks the nonzero projective products by direct field multiplication. It reproduced the regular, boundary and forbidden counts for all 176 tests, all ten nonempty forbidden tables, their generator labels and addition tables, and the 166 order-12 triples.

`recount.py` uses explicit finite image enumeration independently of the four producer scripts. For each axis it generates the subgroup in the product of the relevant m-quotients, adjoining the actual cyclic order-four or order-three label from p=11. Each native translate is computed directly. For each inclusion–exclusion term it enumerates the Cartesian product of its forbidden triples. Axis projection tables give the multiplicity of each tuple and each additional label residue. Membership masks accelerate this sum without replacing the cyclic order-four group by an elementary group. The computation checks every listed unconditioned and native subset image rank and intersection count. It also checks the p=11-only counts in all nine native cosets, whose weighted conditional fraction is 83/864.

| Conditions | Ambient fraction |
|---|---:|
| Ten quotient tests | 987426653359/46903347421875 |
| Native restrictions and ten quotient tests | 8070423223/42025399290000000 |
| Native restrictions, ten quotient tests and full p=11 test | 319863371339/16137753327360000000 |

The corresponding strongest conditional fractions within individual cosets are 9878119/9264858750 for indices 0, 2, 7 and 3822832053/2352980000000 for the remaining six. No coefficient-height cutoff is involved.

From this directory run `python reductions.py` and `python recount.py`. Their outputs are recorded in the two log files. The eight reviewed input hashes are in `REVIEWED_SHA256SUMS`.
