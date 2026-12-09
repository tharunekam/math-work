# Compatible factors of the quadratic cofactor

Assume the registered adaptive hypothesis and p≡1 mod 278460. Write k=(p−1)/60, n=(p²+5)/6, x=10k+1 and y=−10k. Then x+y=1, n=x²+5y² and x−py=n. Each positive divisor r of n is 1 modulo 20 by the quadratic divisor theorem.

For every such r there are integers a,b,c,e with

* a²+5b²=r, c²+5e²=n/r;
* ac−5be=x and ae+bc=y;
* a≡pb mod r;
* each coordinate pair is primitive.

Thus every positive divisor is realized by an actual factor of this particular element x+y√−5 in the integral ring ℤ[√−5]. The complementary factor is also given explicitly. For p=8821 and r=41 one choice is (a,b)=(6,1), (c,e)=(36,−251), giving x=1471, y=−1470.

## Elementary construction

The general lemma assumes only r>0, r≡1 mod4, and r|p²+5. In the lattice of integer pairs a≡pb mod r start with basis (r,0),(p,1). Use the norm Q(a,b)=a²+5b² and associated scalar product. Among bases obtained by integral transformations of determinant ±1 choose one u,v minimizing Q(u)+Q(v), and interchange them if needed so Q(u)≤Q(v). Comparing v with v+u and v−u gives 2|u·v|≤Q(u). The identity Q(u)Q(v)−(u·v)²=5 det(u,v)²=5r² gives 3Q(u)²≤20r². Thus 0<Q(u)<3r. The lattice congruence and r|p²+5 force r|Q(u). The only alternative to Q(u)=r is Q(u)=2r, impossible because 2r≡2 mod8 and a²+5b² cannot be 2 mod8. This stays valid for composite r and prime powers.

Now a−pb and x−py are multiples of r. The identities p²≡−5 mod r and a²+5b²=r make c=(xa+5yb)/r and e=(ya−xb)/r integers. Expanding proves the four equalities above. Primitivity follows from 1=x+y=a(c+e)+b(c−5e)=c(a+b)+e(a−5b).

The accompanying executable uses exact Gauss reduction of the lattice basis and checks the original integer products, congruences, both quadratic norms, and both gcds. Across all 143 adaptive inputs p=60k+1 through 600001 it verified 409 divisors up to 59880259801. Both imaginary coordinates were nonzero in 124 factorizations. The largest search took six basis reductions.
