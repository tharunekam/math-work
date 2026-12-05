# All positive inputs at Sadowski's parameter 20997716

For (a,b,c) = (1,251972599,5290849325556484), the only positive integers x for which (1+ax)(1+bx)(1+cx) is square are

    20997716, 39541976, 83990865, 401410073, 9404654113452954317062694175881284173836.

The five inputs come from Christopher Sadowski's construction. This result proves that they exhaust this particular curve. FiveSource20997716.lean checks all five exact ordinates. The complete-input argument uses separately reproducible integer and interval certificates.

The pairwise coefficient differences give 65536 elementary choices for the squarefree parts. Residue tests leave sixteen. The signed norm-stream and anchored-exponent computations in [IntegralNormStreams.md](IntegralNormStreams.md) handle eight of them, including the class requiring a continued-fraction period of 146270100. Class 14 is excluded on all three of its reduced representatives. Class 6 has two positive inputs. Two distinct quadratic fields give three representative pairs in total, all bounded by an independently replayed logarithm certificate and checked with two full finite norm enumerators. The six remaining squareclasses are ruled out by the following argument.

## Explicit ideal powers

In each remaining class put k=251972598 and U=503945198x+251972600. An input yields an integer V such that U²−DV²=k². Each of the three squarefree D is 3 modulo 4, so the maximal order is ℤ[√D]. There is no unit of norm −1 since u²−Dv² modulo 4 equals u²+v² modulo 4. A solution gives a totally positive generator γ=U+|V|√D of an integral ideal of norm k².

The factorization k=2·3·59·113·6299 and the splitting of those primes give exactly 27 ideals of norm k² in each field. An inert prime has one forced exponent, as does a ramified prime. Each split prime dividing k to exponent e gives 2e+1 choices. For every ideal I, a checked expression α generates Iʳ for the following positive powers.

| D | Ideals with r=1 | Ideals with r=2 | Ideals with r=3 |
| ---: | ---: | ---: | ---: |
| 49375890159795068169755 | 27 | 0 | 0 |
| 6038113195693425533969607 | 9 | 0 | 18 |
| 73586161799135354712315 | 13 | 14 | 0 |

PARI supplies candidate products of small quadratic numbers raised to signed integer exponents. An exact checker computes every valuation of every factor. At an inert prime, take the common rational valuation of the two coefficients. At a ramified prime, use the valuation of the norm. At a split prime, evaluate the two linear factors at independently lifted square roots of D. Denominators are included. The checked total valuations are all nonnegative, are divisible by r, and give the displayed norm. Dividing by r gives 27 distinct ideals, so this list exhausts the possibilities. The same calculation, with all valuations zero, verifies the candidate unit η. All signs at the positive real embedding are determined by integer square comparisons.

## Recovering the whole unit group at the primes used

The totally positive units form an infinite cyclic group. Write η=εˢ for its generator ε, choosing the sign of η at the positive embedding. For each odd unramified test prime p the norm-one group has order G=p−(D/p). For each prime ℓ dividing any required G, an auxiliary prime v supplies a certificate that η is not an ℓ-th power: its power (v−(D/v))/ℓ is different from the identity in the norm-one group. Thus ℓ does not divide s. It follows that raising to s is a bijection on each needed cyclic subgroup, simultaneously. Powers of η therefore cover every residue of every totally positive unit at the test primes. This argument verifies all needed saturation using finite arithmetic and does not require a global class-number or regulator assumption.

If I is principal with totally positive generator γ, then γʳ/α is a totally positive unit after choosing the positive sign of α. A negative norm for α gives an immediate contradiction. For r>1 a prime p not dividing k tests the relation after dividing by kʳ. When g=gcd(r,G), the certificates give η^(G/g)=1 and (α/kʳ)^(G/g)≠1. The same relation would require (γ/k)ʳ to be an r-th power in the norm-one group, which is impossible with those residues. For r=1, all possibilities for γ run over the residue orbit of α under η. The original three squarefree factors then rule out the whole orbit at the indicated primes. This accounts for all 27 ideals in each of the six squareclasses.

Run check_compact.py with the parameter, field and class indices given below. It rebuilds the ideal list and verifies the unit-power and obstruction tests using a second evaluator with Newton lifting and modular matrices. All candidate algebraic numbers are provided as compressed exact factorizations. assemble_20997716.py combines the sixteen disjoint cases. The two field certificates for classes 6 and 12 are based on different representations, with exact signed exponent bounds in both cases.

    python check_compact.py 20997716 49375890159795068169755 2 10
    python check_compact.py 20997716 6038113195693425533969607 5 13
    python check_compact.py 20997716 73586161799135354712315 7 15
    python assemble_20997716.py

[Original problem and attribution](https://mathoverflow.net/questions/511399) · [Hajdu–Herendi height bound](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf) · [PARI candidate-generation functions](https://pari.math.u-bordeaux.fr/dochtml/html/General_number_fields.html)
