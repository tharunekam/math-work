# All five positive inputs at Sadowski's parameter 100831

For (a,b,c)=(1,1209979,122004602529), the following table gives every positive integer x for which (1+ax)(1+bx)(1+cx) is a square. Christopher Sadowski's construction gives all five witnesses. The computation here proves their completeness on this one curve. The general six-input problem remains open.

| x | Positive square root |
| ---: | ---: |
| 100831 | 12301846077601600 |
| 189881 | 31790725024558500 |
| 403325 | 98414768622022776 |
| 1927583 | 1028245381504804224 |
| 24014109457033119593210430431 | 1429804805592190647430703805773801696698326599592000 |

Every prime occurring with odd valuation in a linear factor occurs in precisely two of the three factors. It divides their coefficient difference. Assigning each prime to a compatible pair or to none gives 16384 squareclasses. Testing squared residues modulo 256 and odd primes up to 97 leaves fourteen. This elementary enumeration reproduces the full two-descent candidate list.

On each class the rational coordinate U=2abx+a+b satisfies U²−DV²=(b−a)² with D depending on the omitted squarefree part. Multiplication by a norm-one unit reduces it to a finite set of representatives. For nine classes, all 667 two-sided representatives are ruled out modulo primes. Two other classes each have a conjugate pair of surviving representatives. Lifting modular restrictions on the exponent through 91 stages leaves only exponent zero within the explicit height bound on each class. The complete deductions are in [TwoSievedMarks.md](TwoSievedMarks.md) and [IndexedNorms.md](IndexedNorms.md).

For the remaining three classes, use two different coefficient pairs. On the associated norm orbits write α=γεᵐ and β=δηⁿ, choosing positive square-root signs. Above x=8 each of α/(2hx) and β/(2h′x) has logarithm bounded in absolute value by 4/x. This follows from U+√(U²−k²), with U=hx+g, 0<k≤g≤h. Hence the difference of those logarithms has absolute value at most 8/x. Divide by log η>1. Each representative pair has a continued-fraction certificate giving a strict lower bound 1/(1000q) for the absolute value of m(log ε/log η)−n+log(h′γ/(hδ))/log η. The denominator certificates give 8000q<10²⁸⁵. The exponent constraint |m|<10²⁰¹ used in this lower bound follows from the starting height estimate. Independent interval implementations reproduced all 32079 choices of convergent and nearest integer. The two finite norm enumerators then checked all possible inputs through 10²⁸⁵.

For the starting bound write X=abcx and Y=abcy. With e=(ab,ac,bc), the curve is Y²=∏(X+eᵢ). If B=Σeᵢ and C=Σᵢ<ⱼ eᵢeⱼ, the integral change Z=9X+3B and W=27Y gives a short cubic with linear coefficient 81C−27B² and polynomial discriminant 9⁶∏ᵢ<ⱼ(eᵢ−eⱼ)². Substitution in Hajdu–Herendi's Theorem 1 yields log x < 10¹⁸⁶. The scripts give the exact larger integer bounds used for each logarithm and square root.

Run python verify_source_100831.py with SymPy and python-flint. The five exact equalities are in FiveSourceMarks.lean and use no axioms. Lean 4.33.1 also checks the arbitrary-length modular lifting theorem and the exact signed-exponent conclusion for the second marked class in ExponentLifts.lean. The all-input classification combines these results with the separate arithmetic and interval certificates above.

[Original MathOverflow question and family attribution](https://mathoverflow.net/questions/511399) · [Hajdu–Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf)
