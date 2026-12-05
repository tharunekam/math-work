# One positive input in a Sadowski squareclass

For the coefficients (1, 1209979, 122004602529), exactly one positive integer x has the three squarefree parts (44814, 3388991529, 302494) in this order. It is x = 403325. This is one of the fourteen locally admissible classes at Sadowski's parameter 100831.

Set a = 1, b = 1209979, k = b−a, h = 2ab, g = a+b and D = 366011387626. Each input gives U = hx+g and an integer V with U²−DV² = k². Take the positive norm-one unit ε = E+F√D furnished by the ordinary continued fraction of √D. Its period is 528558 and E occupies 904939 bits. Multiplying by a power of ε puts any positive element of norm k² in [k/√ε,k√ε]. The rational coordinate of a reduced representative is therefore at most k√((E+1)/2). Complete norm enumeration gives 81 representatives including both signs. The modular certificate excludes every exponent on 79 of them. The other two are conjugates, with U = 976030770330 and V = ±1613304.

For γ = U+V√D at the positive choice of sign, reduce the rational coordinate of γεᵐ modulo suitable prime powers. If p divides h, compute it modulo p times the p-part of h before solving for x modulo p. For each candidate x, require every linear factor to belong to its assigned squareclass modulo p. The solutions modulo the period give necessary conditions for every integer m, including negative exponents. Conjugation sends the negative choice of V to the positive one with m replaced by −m and preserves the rational coordinate.

Starting with modulus 720720 leaves just exponent 0 modulo that modulus. For each subsequent lift from B to Bq, the checker enumerates all q lifts of each surviving class and verifies the period using an exact modular matrix power. The full 91 lifts use 697 prime checks in total. The final modulus has 202 digits and the sole remaining residue is 0.

For an integral input, the explicit Weierstrass reduction and Hajdu–Herendi Theorem 1 give log x < 10¹⁸⁶. The integers bounding the theorem's constants are recalculated in close_exponent_class.py. For any reduced seed γ and either sign of m, the larger of γεᵐ and its conjugate is at most 2(hx+g). Since γ/k lies between ε⁻¹ᐟ² and ε¹ᐟ², this gives |m| ≤ 1/2 + log(2(hx+g)/k)/log ε < 10²⁰¹. Only m = 0 is possible. Substitution verifies the positive integer input and its ordinate exactly.

Run python close_exponent_class.py with SymPy and python-flint. It re-enumerates all representatives by indexed principal-cycle continued fractions and verifies all 79 obstruction records. It then rechecks each surviving exponent class by 2 by 2 matrix arithmetic, independently of the quadratic-ring exponent-search implementation. Run python indexed_norm.py to compare the indexed enumerator with ordinary convergents in 1800 complete norm searches.

[Hajdu–Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf) · [Norm enumeration](PairedPell.md) · [Original problem](https://mathoverflow.net/questions/511399)
