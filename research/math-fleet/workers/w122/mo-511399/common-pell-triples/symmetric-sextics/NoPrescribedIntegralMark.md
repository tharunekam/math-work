# No prescribed mark in any positive integral affine chart of the progression family

For every rational progression a²,b²,c² of three distinct positive squares, none of the seven prescribed target abscissas in the symmetric construction yields a square-producing positive integer input on any integral chart with three distinct positive integer coefficients and the displayed ordered branch coordinate. The affine origin and scale can vary arbitrarily over the rationals. This covers all parameter heights. Independently, under an arbitrary common elliptic-group translation, the real components preclude six of the seven points from lying at positive inputs. Other points obtained by the elliptic group law remain possible sources of examples. [Component theorem](RealComponentObstruction.md) · [Family and marks](ProgressionFive.md)

Normalize b=1, so a²+c²=2. Write t=(a+c)/(2+c−a)=m/n in lowest terms, with 0<m<n. Then a=(t²+2t−1)/(1+t²), c=(1+2t−t²)/(1+t²). Use the integral homogeneous roots 0,E,F from the generic group calculation (multiply the polynomial model at t by n¹⁶ in its abscissa). Write p=min(E,F), q=max(E,F), and let Z be a prescribed marked abscissa in that same coordinate. On a positive integral chart the input-zero origin ρ and first two factors k,j obey

    ρ>q,    k=Z/ρ≥2,    j=k(Z−p)/(Z−kp)>k,    kq<Z.

The real bounds already exclude the five marks above ±1, ±c and τ through Z≤2q. For the remaining two, above +a and −a, Z is Uᵢ(m,n)² where Uᵢ is integral homogeneous of degree eight. Its coefficient arrays in increasing powers of m are

    U₁: 5, −12, −80, 28, 146, 28, −24, −12, 1
    U₂: 1, 12, −24, −28, 146, −28, −80, 12, 5.

The program derives these squares directly from the quotient map. Both coefficient sums in absolute values are 336. Since q≥A≥(m²+n²)⁸, this gives k<336². [Root formulas](FullGenericGroup.md)

For both Uᵢ and both choices of r=E,F the absolute binary resultant of Uᵢ² and r is 2²⁹⁶5⁴. Hence only 2 and 5 can divide gcd(Z,p) for coprime m,n. At 2 there is no primitive simultaneous zero modulo 2⁹; at 5 there is none modulo 5³. The verifier checks both projective charts of the residue rings, so **gcd(Z,p)≤2⁸5²=6400**. This local bound applies regardless of the ordering of E and F.

The positive integer M=Z−kp divides kp(k−1) because (j−k)M=kp(k−1). Further gcd(M,p)=gcd(Z,p), whence M≤k(k−1)gcd(Z,p). Since M>k(q−p), every admissible parameter must obey

    q−p < 6400(k−1) < 6400·336².

The nine-factor formula for q−p is the absolute value of 64 times m n (m−n)(m+n) times the six homogenized quadratic factors displayed in the generic proof. None vanishes for these positive rational parameters. The factors |m²−3n²|, |m²−2mn−n²|, and m²+4mn+n² are at least 2n², n² and n², respectively. The linear factors n and m+n each contribute at least n, and every other factor has absolute value at least one. This proves q−p≥128n⁸. Because 128·7⁸>6400·336², necessarily n≤6.

All eleven reduced pairs 0<m<n≤6 are checked, including those outside the positive ordering. Across the two abscissas there are fourteen admissible first-factor candidates 2≤k<Z/q. Every candidate fails integrality of at least one of k(Z−p)/(Z−kp) and k(Z−q)/(Z−kq). Thus neither abscissa yields a positive integral chart on any parameter.

An independent check treats all 21 pairs of prescribed marks. Each abscissa is the square of an integral binary octic. For each pair the binary resultant of the two octics is supported on 2,5,7. Exact local checks bound their gcd by 112, hence the gcd of the two marked coordinates is at most 12544. A common origin ρ>q ≥(m²+n²)⁸≥5⁸ is impossible, since both ratios Z/ρ would have to be integers and ρ could not exceed the gcd of the two coordinates. This gives a separate uniform two-point obstruction.

Run `python3 verify-prescribed-integral-charts.py` and `python3 verify-prescribed-pairs.py` with SymPy. Both calculations use exact integers and rational functions.
