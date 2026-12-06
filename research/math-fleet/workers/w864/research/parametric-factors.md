# Parametric factors of a fourth power plus one

These results concern the MSE 3336724 candidate N=k^4+1. None establishes a base-3 pseudoprime.

## 1. A finite-order condition for two prime factors

Suppose N=pq with p<q prime. Neither prime is 3. If 3^(N-1)=1 modulo N, then ord_p(3) divides both p-1 and q-1 because N-1=pq-1 is congruent to q-1 modulo p-1. The symmetric assertion holds at q. By the Chinese remainder theorem, the full congruence is equivalent to N dividing 3^G-1, where G=gcd(p-1,q-1). With tau=p+q-2k^2, one has G|k^4 and tau-2=-2k^2 mod G, so G divides (tau-2)^2. AM-GM gives tau>0. The value tau=2 would force (p-q)^2=8k^2 and is impossible. Consequently N<=3^((tau-2)^2)-1. For even k, all prime divisors are 1 modulo 8 since k has order 8, and tau is 2 modulo 8. In particular tau>=10. Each fixed tau excludes every sufficiently large candidate with two prime factors.

## 2. No infinite fixed-slope Chernick-type family can have this shape

Fix r>=2 and positive integers a_1,...,a_r, allowing repetition. Only finitely many positive integers d,k satisfy

    product_i (1+a_i d)=k^4+1.

Set P(T)=product_i(1+a_i T). All its roots are real. Its derivative's roots are real by Rolle's theorem including multiplicities. For real t away from the roots, the derivative of P'/P is -sum_i a_i^2/(1+a_i t)^2<0. Every critical point away from P=0 thus has P'' nonzero. Therefore every root of F=P-1 has multiplicity one or two, and 0 is simple since P'(0)=sum a_i>0. Write s for the number of simple roots, m for the number of double roots, so r=s+2m. The cover y^4=F(t) is geometrically irreducible: at the simple zero 0 the polynomial in y is Eisenstein over the local ring. At a root of multiplicity b (and at infinity, with b=-r), the ramification contribution is 4-gcd(4,|b|). Indeed an analytic unit has a fourth root locally, reducing the normalization to y^4=z^b with gcd(4,|b|) places. Riemann-Hurwitz gives

    2g-2=-8+3s+2m+4-gcd(4,r)=r+2s-4-gcd(4,r).

Since s>=1, s has the parity of r, and r>=2, the right side is nonnegative (check r=2,3,4 directly; for r>=5 use the odd/even split). Siegel's theorem now gives only finitely many integral points on this affine curve, including the finitely many possible singular points. For squarefree N, a uniform bound on all (p-1)/gcd_{q|N}(q-1), for p|N, gives only finitely many tuples because the numerators are distinct. This remains a finiteness assertion without an effective universal cutoff. For the standard integral-points theorem see https://doi.org/10.1007/s00209-022-03030-7 (introduction).

There is also a polynomial obstruction to obtaining all factors as Cunningham factors at T=3^u. Let K be a real polynomial of degree d>0. If every complex root of K(T)^4+1 lies on the unit circle, then K=+T^d or -T^d. The excess of multiplicities of the roots over the number of distinct roots is at most deg K'=d-1, since each root of multiplicity j is a root of K' of multiplicity j-1. Thus there are at least 3d+1 distinct roots. At each root z we have |K(z)|=1, so K(T) T^d K(1/T)-T^d vanishes there. This polynomial has degree at most 2d and must vanish identically. Consequently K has no nonzero root, and its leading coefficient must equal +1 or -1. In particular only these monomials can satisfy K(T)^4+1 | T^M-1 in R[T]. They give |K(3^u)| divisible by 3 and odd. Such a k cannot solve the base-3 question: if N were a pseudoprime then for every odd p|N the order of k is 8 and the order of 3 is odd, so p=1 mod 8 and the quadratic character of 3 is +1, implying p=1 mod 24. But k^4+1 is 2 mod 16 and (k^4+1)/2 is 2 mod 3.

## 3. A Pell sequence with guaranteed two factors

Let s+c sqrt(2)=(1+sqrt(2))(3+2sqrt(2))^j, j>=1. Then s^2=2c^2-1 and both s,c are odd. Put k=2cs. Direct expansion gives

    k^4+1 = [1+8c^3(c-1)] [1+8c^3(c+1)].

Both factors grow and exceed 1. Indeed their product minus 1 is 16c^4(2c^2-1)^2. Their shifted greatest common divisor is 16c^3 since gcd(c-1,c+1)=2. The first k are 70,2378,80782,2744210,93222358,3166815962,107578520350,3654502875938. Testing j=1,...,175 by exact modular exponentiation excludes all these indices: neither individual factor divides 3^(k^4)-1 at any of them. Other terms remain undecided.

## 4. Exhaustive continued-fraction search without scanning k

Write any factorization of k^4+1 as (ad+1)(bd+1), with 1<=a<b, gcd(a,b)=1, d the gcd of the two factors minus one individually. Factor primality is unnecessary. Then k^4=d(abd+c), c=a+b. Let d=R x^4 and abd+c=S y^4 with R,S fourth-power-free. R and S have the same prime support, and RS=rad(R)^4. Every prime in their support divides c because gcd(d,abd+c)=gcd(d,c). Enumerate the four possible exponents 0,1,2,3 in R, for each prime dividing c, and choose the forced complementary exponent in S. If g=gcd(x,y), then g^4|c. Put X=x/g,Y=y/g,C=c/g^4. The resulting primitive positive pairs satisfy

    S Y^4 - ab R X^4=C.

Conversely every such normalized solution supplies the original factorization with d=R(gX)^4 and k=rad(R)g^2 X Y. Given a cap X<=T, find small X with X^2<C by integer fourth roots. For the remaining X put alpha=(abR/S)^(1/4)>0. Factoring a difference of fourth powers gives

    0 < Y/X-alpha < C/(4 S alpha^3 X^4) <= C/(4X^4).

The last inequality follows from S alpha^3 = S^(1/4)(abR)^(3/4)>=1. Take M=8T^2 and u=floor(M alpha), computed exactly as floor(fourth_root(floor(abR M^4/S))). Then |Y/X-u/M| < 1/(2X^2) for X^2>=C. By Legendre's criterion the reduced ratio Y/X is a convergent of u/M. Enumerate those with denominator at most T, checking the original equation by integers. This uses no floating point in the large-domain computation. Since k^4=d(abd+c)>d^2>=X^8, k<=T^2 implies X<T.

For all 12231 coprime slope pairs 1<=a<b<=200, at T=2^200, the exhaustive calculation traversed 240824 normalized equations and 28383948 convergents. Exactly 20 original factorizations arose, all with k<=80782. This excludes every factorization in that slope range for all 200000000000<k<=2^400. An independent direct d enumeration through 2500 recovered exactly the same 16 configurations in its overlap. Direct multiplication checks all surviving factorizations. The executable also tests the Pell sequence.

Complete (a,b,d,k) list:

2 3 2000 70
3 13 256 40
1 14 240 30
1 15 16 8
14 15 390224 2378
9 17 8 10
11 29 8 12
13 35 432 96
1 40 1 3
7 58 16 18
11 64 3 9
1 79 6480 240
31 79 88 66
1 80 81 27
84 85 77228944 80782
25 96 121 77
5 117 8 14
11 149 128 72
14 195 3344 418
113 199 24 60

Run: node parametric-factors.js
Source Git blob: 7b7bc26b0a2cb1ad4b93ae148ddedb860b8c2ebf (tharunekam/math-work).
