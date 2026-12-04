# Arithmetic-progressions of coefficients for MO511399

The primitive triple **(5,23,41)** has two positive integer inputs. At x=7 its factors are 36, 162 and 288 and their product is 1296². At x=72240 the factors are 601², 1289² and 1721². An independent finite generalized-Pell projection finds exactly these two inputs through 10⁴⁰. This example is new to the previously retained project seed lists. It is not a six-input solution or a claim of publication priority.

## Consecutive coefficients

Let the coefficients be k−1,k,k+1 with k≥2. Set z=kx+1. The product is z(z²−x²) with coprime factors, so z=w² and z²−x²=u². The resulting right triangle with legs x,u has coprime legs and odd hypotenuse w². Darmon and Granville classify the possible square classes in a three-term coprime arithmetic progression with square product. The congruence z≡1 mod x is the extra constraint here. See §2.1 of their primary paper https://www.math.mcgill.ca/darmon/pub/Articles/Research/12.Granville/pub12.pdf.

For odd x, the positive odd factors w²−u and w²+u are coprime and multiply to x². Write them as r²,s² with r≤s. Then x=rs and r²+s²−2krs=2. If r≥3 the other root s′=2kr−s=(r²−2)/s is a positive integer smaller than r, so descent reaches r=1. At r=1, s(s−2k)=1 forces s=1 and k=0. This excludes every odd input.

For even x, the positive integers (w²−u)/2 and (w²+u)/2 are coprime and multiply to (x/2)². Writing them m²,n² gives x=2mn, w²=m²+n² and m²+n²−2kmn=1. Conversely such a positive pair gives an input for k−1,k,k+1. Vieta descent in the last equation sends the larger m to (n²−1)/m, reaching the pair (0,1). Consequently it suffices and is necessary that consecutive positive terms of U₀=0, U₁=1, Uⱼ₊₁=2kUⱼ−Uⱼ₋₁ have square sum of their squares. A bounded control used the primitive Pythagorean parametrization of the first pair and tested all both-leg constructions from 1≤j<i≤400. It found no k≥2. The even case is unresolved here. The hypotheses and sign in Şiar and Keskin’s result on related Lucas sequences do not cover this recurrence. See https://doi.org/10.3906/mat-1702-102.

## Construction from an all-square input

Choose a positive integer t and coprime m>n>0 of opposite parity. The squares of |m²−2mn−n²|, m²+n², |m²+2mn−n²| form an arithmetic progression. Multiply them by t² and write their ordered values A,B,C. For A>1 put h=gcd(A−1,B−A). The primitive coefficients (A−1,B−1,C−1)/h then have input h with all three factors squares. Each positive divisor of h gives another candidate integral input by the same rescaling. A first pass used m≤60 and t≤10 and recovered both (1,6,11) with inputs 4,48 and (5,23,41) with inputs 7,72240. Testing every positive input below the same 7038 nontrivial anchors made 4761875 direct square tests and returned those same two models.

The new model belongs to the infinite primitive coefficient family ((4u²−1)/7,(18u²−1)/7,(32u²−1)/7), u≡±3 modulo 7, u>0. At input 7 its product is (48u³)². At u=3 the second input is the abscissa of 3P₀+2P₇, for P₀=(0,1) and P₇=(7,48u³). The symbolic expression and its exact specialization are in verification.json. For all u≥7 the denominator of this section exceeds its numerator, as certified by the positive coefficients after shifting u to u+7. At u=4 the value is nonintegral. This family guarantees one marker universally and the second at the indicated specialization.

## Positive Pell families from an integral multiple

For primitive coefficients b−d,b,b+d with b>d>0 and gcd(b,d)=1, the elliptic group law on the cubic gives

    x(3P₀) = 8b(4d²−b²)/(4d²−3b²)².

Put K=4d²−3b². No odd prime can divide both K and b. If an odd prime divides K and x(3P₀) is integral, it must also divide 2b²+K, a contradiction. Hence K is a signed power of two. For odd b, K≡1 modulo 4 forces K=1. For even b=2k and odd d, K=4L with L=d²−3k². If k is even, L is odd and congruent to 1 modulo 4, hence L=1. If k is odd, L≡6 modulo 8, hence L=−2. Conversely K=1,4,−8 all give integral x(3P₀) by substitution. The point has positive input other than the boundary b=2,d=1, where it has input zero. Each of these equations gives infinitely many positive primitive solutions by multiplication by the Pell unit 2+√3. The K=4 subsequence includes the classical regular Diophantine triples in arithmetic progression. Dujella and Saradha give (1,8,15) as an example in https://web.math.pmf.unizg.hr/~duje/pdf/diopharith2.pdf.

The three smallest positive-input examples per Pell class and the new (5,23,41) example were checked by the earlier independently audited generalized-Pell residue and convergent projection through 10⁴⁰. Among the ten coefficient triples, eight had one input through that bound and two had two inputs. All ten full squareclass receipts are in pell-chart-results.json. The results establish neither a universal no-solution assertion for consecutive coefficients nor an infinite family with two inputs at every parameter.
