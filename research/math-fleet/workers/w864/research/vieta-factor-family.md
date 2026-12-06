# Two standard candidate constructions and a Vieta factor family

The following results concern k^4+1 as a base-3 Fermat pseudoprime. They give arithmetic restrictions and an explicit family with one passing component.

## Fixed prime pairs

For simultaneous primes q and 2q-1 with q>3, the product q(2q-1) is a base-3 pseudoprime. Indeed q=1 mod 3 (the other residue makes 2q-1 a multiple of 3), so 2q-1=1 mod 12 and 3 is a quadratic residue modulo 2q-1. Fermat at q and Euler's criterion at 2q-1 give the required common exponent q-1. Nevertheless (d+1)(2d+1)=k^4+1 has no positive integer solutions at all. Completing the square gives

    (4d+3)^2 = 8 k^4 + 9.

Modulo 3 this implies 3|k and 3|(4d+3), so k=3z, X=(4d+3)/3 and X^2-72z^4=1. For a positive nonsquare D, let T_n+U_n sqrt(D)=(T_1+U_1 sqrt(D))^n, where (T_1,U_1) is the least positive solution of T^2-DU^2=1. Togbé, Voutier and Walsh, Theorem 1.1, prove that there are at most two solutions X^2-Dz^4=1. With two, z_1^2=U_1. With only one, z^2=U_l where l is the squarefree part of U_1 and either 1,2, or a prime 3 mod 4. For D=72 the fundamental solution is (17,2) (U=1 fails and U=2 works). U_1=2 and U_2=68 are nonsquares, excluding all possibilities.

More generally let 0<a<b be coprime, c=a+b, and assume that c has no prime divisor congruent to 1 mod 4. Completing the square for (ad+1)(bd+1)=k^4+1 gives w^2=(2abd+c)^2=4ab k^4+c^2. For odd p|c, if v_p(2k^2)<v_p(c), then ab is a quadratic residue modulo p after cancellation. Yet ab=-a^2 mod p and p=3 mod 4. For p=2, if v_2(2k^2)<v_2(c), then 4|c, ab=3 mod 4, and cancellation makes a square 3 mod 4. Thus c|2k^2 and c|w. Write h=gcd(c,2), c/h=R S^2 for R squarefree, and k=R S z. We obtain (w/c)^2-D z^4=1 for D=ab(2R/h)^2. Square D is impossible by the difference of squares. Otherwise the cited theorem gives an effective list of at most two candidates by evaluating Pell coefficients (including its U_4 exceptional provision at D=1785 or 16*1785). Source: https://www.impan.pl/shop/en/publication/transaction/download/product/82163 , Theorem 1.1.

## Positive and alternating repunits

No positive repunit N=1+x+...+x^(r-1) of length r>=3 in an integer base x>=2 equals k^4+1. Indeed k^4=x(1+x+...+x^(r-2)), a product of coprime factors. Both must be fourth powers. For r=3 this asks for consecutive positive fourth powers. For r>=4, the square repunit classification of Nagell and Ljunggren leaves only 11^2 and 20^2, neither a fourth power. See Theorem NL, case (i), in https://irma.math.unistra.fr/~bugeaud/travaux/PredaYann1.pdf .

No alternating repunit N=(x^(2v+1)+1)/(x+1), x>=2, v>=1, equals k^4+1 either. Write k^4=x(x^(2v)-1)/(x+1); the factors x and (x^(2v)-1)/(x+1) are coprime and positive. Hence x=t^4 and x^(2v)-(t^4+1)y^4=1 for a positive y. For D=m^2+1 the fundamental positive solution of X^2-DU^2=1 has U_1=2m, T_1=2m^2+1. To see minimality, for 1<=U<2m write X=mU+A, A>=1; then U^2+1=A(2mU+A)>=2mU+1>U^2+1, a contradiction (equivalently 2mU>U^2). Equality with the Pell equation holds at U=2m. Taking m=t^2 yields U_1=2t^2 nonsquare, so the cited quartic-Pell theorem forces y^2=U_2=4t^2(2t^4+1). But 2t^4+1 is never a square for t>0: apply the theorem at D=2, U_1=2, U_2=12, both nonsquare.

## An unbounded factor family with a passing component

Take g>=2, a_0=0, a_1=g, a_(n+1)=g^2 a_n-a_(n-1). The invariant a_n^2+a_(n-1)^2=g^2(1+a_n a_(n-1)) holds at n=1, and substitution propagates it. Direct multiplication then gives

    a_n^4+1 = (1+a_n a_(n-1)) (1+a_n a_(n+1)).

For n>=2 both factors exceed 1. At n=3 the base is k=g(g^4-1) with lower factor P=g^8-g^4+1. Its shift P-1=g^4(g^4-1) divides k^4, so any prime P automatically passes the local base-3 test. Without assuming primality, when g=3^t and 24t|k^4, the entire lower factor passes as P|(3^(24t)-1). This gives infinitely many such parameters, for example t=3^j, j>=0: 3^t divides k, and for odd g, 16 divides g^4-1. The upper factor is g^12-3g^8+2g^4+1, and its congruence remains necessary for a global witness, as does exact verification against the full product when factors share a divisor.

Exact modular exponentiation checked every 2<=g<=5000, n>=3 with 200000000000<a_n<2^320. There were 65469 parameter pairs, 667 lower-factor passes, 0 upper-factor passes and 0 full witnesses. The finite result leaves other parameters unresolved.
