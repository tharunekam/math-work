# All five inputs at Sadowski’s parameter 44389163164

For the primitive triple (1, 532669957975, 23644773677645967990876), the complete list of positive integers x for which the cubic product is square is

    44389163164
    83591720288
    177556652657
    848580706169
    397070171217282688841185518301682336209454005895544406484

Christopher Sadowski’s infinite family gives these five points. The calculation here proves completeness at every height for this specialization. The exact positive ordinates and each class certificate are listed in [complete-source-44389163164.json](complete-source-44389163164.json). The general question asks whether some triple has six positive inputs.

## The eight possibilities

A prime occurring in the squarefree part of a factor must occur in exactly one other squarefree part and divide the corresponding coefficient difference. The resulting 524288 assignments reduce to eleven possibilities by local square tests. At three of those choices, every integral residue fails an odd prime condition. The local residue trees test each exceptional root residue separately and exclude a generic residue only when its required valuation parity or quadratic characters disagree. This leaves eight possibilities.

| Class | Method | Number of ideal labels or norm streams | Positive inputs |
| ---: | --- | ---: | ---: |
| 0 | Continued fractions and an anchored unit exponent | 1701 starting streams | 0 |
| 1 | Split prime ideals and an anchored unit exponent | 189 | 1 |
| 2 | Split prime ideals and an anchored unit exponent | 1701 | 1 |
| 3 | Split prime ideals and finite cyclic groups | 189 | 0 |
| 4 | Split prime ideals and an anchored unit exponent | 189 | 1 |
| 5 | Split prime ideals and finite cyclic groups | 1701 | 0 |
| 6 | Split prime ideals and finite cyclic groups | 189 | 0 |
| 7 | Two distinct quadratic fields and a logarithmic gap bound | 1 × 3 representatives | 2 |

Class 0 has continued-fraction period 54774. Among the 567 aligned norm streams, the finite checks leave only the two conjugate labels of the zero-input anchor. Its exponent sieve and the height bound isolate zero. In class 7 the two fundamental units have periods six and four. Three logarithmic gap certificates bound the input by 10²⁹⁷. The independent interval implementation reproduces all three denominators. Two complete norm enumerators then find exactly the two listed marks in that class. The methods and underlying height theorem are described in [IntegralNormStreams.md](IntegralNormStreams.md) and [CompleteSource100831.md](CompleteSource100831.md).

## A basis for the possible ideals

Write a=1, b=532669957975, k=b−a, h=2ab and g=a+b. An input of a given class yields U=hx+g and an integer V satisfying U²−DV²=k². Here D is the squarefree part of ab times the squarefree part of the third factor. The six fields used in classes 1 through 6 have squarefree D ≡ 3 modulo 4 and maximal order ℤ[√D]. The quotient ξ=(U+V√D)/k is totally positive of norm one.

At a split prime p dividing k with exponent e, the fractional ideal of ξ has opposite exponents (m,−m) with −e≤m≤e. Inert and ramified prime ideals have zero exponent. At all other primes both ξ and its conjugate are integral. For each split p the file provides a factored generator β of the integral ideal P^(2r), with positive norm p^(2r). The candidate is verified by its valuations and signs, independently of the class group calculation used to find it. Thus θ=β/pʳ has valuations (r,−r) there and zero elsewhere, using the ordering indicated by the computed valuations. Let R be the least common multiple of the r. For each vector m the element

    ξᴿ / ∏ θ_p^(m_p R/r_p)

is a totally positive unit. A separate factored candidate η is verified to have norm one, all valuations zero and positive real sign. The full totally positive unit group of the real quadratic order is cyclic, so η=εˢ for some integer s. For each prime divisor ℓ of any finite group order used, an auxiliary prime v certifies η^((v−(D/v))/ℓ) ≠ 1. Hence ℓ does not divide s. Raising to s therefore covers the reductions of every totally positive unit simultaneously at all test primes. The reasoning requires only the displayed ideal relations and residues, even if the candidates do not generate the entire ideal or unit group globally.

## Finite checks and the three anchored classes

At an odd test prime p outside 2hkD, the norm-one group has order p−(D/p). For each m an input would give a common integer n such that the known product of the θ powers times ηⁿ is an R-th power of an admissible value of ξ. The first implementation works in cyclic coordinates. The second independently enumerates all norm-one points and their admissible R-th powers, then uses modular multiplication to test a complete period for n. It uses a Newton lift to evaluate the compact factors. Intersecting the constraints for each recorded set of test primes gives precisely the exclusions in the table.

In classes 1, 2 and 4 the only remaining ideals are the two conjugate ideals of the listed point. Conjugating if necessary, any candidate ξ equals the anchor times εᵏ for some signed k. The Hajdu–Herendi starting bound for log x, with an additional 1000, bounds |k|. Indeed log ε>1 for a nontrivial positive generator in these rings. The two absolute logarithms needed to compare the candidate and the anchor are bounded by log(2U/k₀) and log(2U_anchor/k₀) with k₀=b−a. The fixed additive terms are less than 1000.

The three exponent certificates give modulus B with 290 digits. The height bound has 279 digits. With the candidate unit η, exponent zero is the sole surviving residue modulo B in each class. All prime divisors of B and of the finite group orders are covered by the supplied saturation checks. Given a true exponent k, take an integer n with sn≡k modulo B and all the orders simultaneously. The sieve forces n≡0 modulo B, hence B divides k. The height bound forces k=0. The five displayed equalities are checked without axioms in Lean 4.33.1. Lean also checks the signed exponent implication for each numerical bound. The ideal and logarithmic parts are checked by the arithmetic programs.

## Replay

In the directory containing the certificates, use Python with SymPy and python-flint. The split-prime replay reconstructs the ideal basis, reads every obstruction, and checks the three anchored exponents. The complete-source assembler checks the disjoint classes against their signed outputs.

    for j in 1 2 3 4 5 6; do python check_split.py 44389163164 "$j"; done
    python replay_source_gaps.py 44389163164 7
    python assemble_44389163164.py
    lean FiveSource44389163164.lean

[Original problem and family attribution](https://mathoverflow.net/questions/511399) · [Hajdu–Herendi’s height bound](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf)
