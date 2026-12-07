# Exhausting the integer Vandermonde levels

Let a six-root strip have positive lower column u<v<w and put D=v^3-u^3, E=w^3-u^3 and F=E-D. A candidate positive third column has reduced integer numerators x<y<z over q>0, with y^3-x^3=Dq^3 and z^3-x^3=Eq^3. Set h=y-x, k=z-x, and T=x+y+z. Define M=h k (k-h)/q^3.

Suppose each prime p|q has at least one equal pair among x,y,z modulo p. Primitivity makes all three units. For p other than 3, if a pair coincides mod p, its quadratic cofactor in the difference of cubes is 3 times a unit square mod p. Its difference therefore contains at least p^(3 v_p(q)). For p=3, all three units have equal residue because their cubes agree, and each pair difference has valuation at least 3 v_3(q)-1 by the factorization or LTE. The three differences together give valuation at least 9 v_3(q)-3, hence at least 3 v_3(q). Therefore M is an integer. This includes q=1. It allows any number of split primes, including all three choices of an exclusively colliding pair.

Since h(k-h)<=k^2/4 and k^3<E q^3 for x>0, 0<M<E/4. Direct expansion gives h k (k-h) T=q^3(E h-D k). Write g=gcd(h,k), a=h/g and b=k/g. Then T/g=(E a-D b)/M, so x/g=((E-M)a-(D+M)b)/(3M). Substituting into the first cube equation using q^3/g^3=a b(b-a)/M gives

    (D^2-D M+M^2)b^2 - (2ED+2FM+M^2)ab + (E^2+EM+M^2)a^2=0.

The discriminant is 3M(4DEF-M^3). A rational slope b/a requires this integer to be a square, including zero. If a prime p does not divide 12DEF and divides M, its valuation in the discriminant equals its valuation in M. Thus the squarefree part of M only uses primes dividing 12DEF. Every squarefree candidate is enumerated. Each potential slope uses both signs in the quadratic formula. The positive triple ratio X:Y:Z is obtained from X=(E-M)a-(D+M)b, Y=X+3Ma, Z=X+3Mb. The rational scale exists exactly when the reduced numerator and denominator of D/(Y^3-X^3) are cubes. Both original equations and the value of M are checked directly for every reconstructed column.

The attached result on all twenty primitive equal-gap strips admitting six positive distinct integer roots of height at most 500 finds only the old columns for every positive integral M. On the smallest strip with pairs (2,15),(9,16),(33,34), these have M=5208 and M=342. Consequently every new rational completion of any of these strips needs at least one denominator prime where the three numerators are pairwise distinct. This is an all-denominator restriction on a finite set of strips. It leaves the full nine-cube problem open.

Reproduce with Node.js:

    node enumerate.js 500 > result.json

Number arithmetic is used only for strip generation, small modular tests, factorization of individual D,E,F, and enumeration indices. With H<=1000, each such D,E,F is below 10^9, sieve moduli are at most 151, and all products retained in the divisor loops or tested before discarding them are below 2^53 or are monotone positive products already beyond the cutoff. Exact discriminants, rational slopes, cubes, gcds, and both verification equations use BigInt. The modular sieve only rejects quadratic nonresidues.
