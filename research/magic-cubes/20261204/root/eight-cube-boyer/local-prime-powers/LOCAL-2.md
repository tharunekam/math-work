# Dyadic local obstruction and its intersection with the 3-adic condition

Keep the coefficient ordering and roots a,b,c from the companion 3-adic note. Let E=A+D=1388224=64·21691. Put R=20n1+n2+5n3+15n4 modulo 48. An all-height necessary condition for a rational missing cube is

    R does not belong to {10,22,34}.

The only dyadic residue requiring any further test is R=46. The two finite-prime rules together reject 7/27 of all coefficient vectors. Taking all 2-adic and 3-adic digits gives exact rejected density 17/63.

## Exact local cube condition

If v2(c)<2, the valuation of c³−E is 3v2(c). If v2(c)>2 or c=0 it is 6. These valuations are multiples of 3, and every unit in Z2 is a cube by simple-root Hensel lifting. For v2(c)=2 put u=c/4 and let β be the unique 2-adic cube root of 21691. Here β=3 modulo 8. Since the factor u²+uβ+β² is odd, c³−E is a cube exactly when u=β or v2(u−β) is divisible by 3. In particular u=1,5,7 modulo 8 is impossible. For a uniformly occupied odd u-disk, v2(u−β)=j has conditional measure 2^(−j) for j≥1. The accepted conditional measure is Σ(k≥1) 2^(−3k)=1/7.

## Finite quotient

Use the minimal model y²+y=x³−8890072185121, with X=4x and Y=8y+4. It has good reduction at 2 and three points over F2: the point at infinity and (1,0),(1,1). The kernel E_h of reduction to the identity at precision 2^h has formal parameter t=−x/y. The successive quotients E_h/E_(h+1) have order two. On this model a1=0, so the doubling series has initial term 2t+O(t³). This gives v2(t(2T))=v2(t(T))+1 for each T in E_1. The exact arithmetic in verify-local.cjs gives v2(t(3P2))=1. Consequently P2 has order 48 modulo E_5 and generates E(Q2)/E_5.

The four basis points equal respectively 20P2,P2,5P2,15P2 modulo E_5. For the three nonidentity differences the exact formal depths are 6,6,5. Within the residue disk of integral even c and odd b the expressions

    x=3D/(c−b)
    y=(((9D−1)/2)c+((9D+1)/2)b)/(c−b)
    c=(y+(1+9D)/2)/(3x)

are integral with unit denominators. The plane equation c³−b³=D is smooth at 2. Its derivative with respect to b is a unit here, so the even c-coordinate parametrizes the entire disk with one odd choice of b for each c. The finite reduction of the minimal model modulo 2^h is therefore equivalent to the reduction of c modulo 2^h inside this disk. This also gives uniform distribution as h varies.

Among the 48 exact representatives RP2, only R=10,22,34,46 have v2(c)=2. Their c modulo 32 values are 4,28,20,12. The first three already fail modulo 512. Sixteen of the 48 representatives have c even and four have valuation exactly two. The latter disk has density 1/12, with conditional exclusion 6/7, giving total dyadic exclusion 1/14.

## Two-prime independence

The component condition at 2 involves R modulo 3 as well as R modulo powers of 2. Modulo 3 the three linear functionals I,J,R are independent. For example the columns of n1,n2,n4 give a nonzero three-by-three determinant. After fixing all coefficients modulo 3, varying n2 by 3 fills all three higher digits of i with its prescribed i modulo 3. Varying n2 by 9 fills the entire undecided formal 3-adic disk. Hence the conditional 3-adic density depends on I,J modulo 3 and is independent of R modulo 3. At each finite precision the 2-primary coefficient digits are independent of all 3-primary coefficient digits by the Chinese remainder theorem, and n2 has coefficient one in R. Thus the two-prime finite retained fraction is (64/81)(15/16)=20/27. The complete local retained density is (92/117)(13/14)=46/63.

The combined verifier evaluates all 625 vectors in [−2,2]^4 by exact rational group addition. It compares the finite coefficient laws to direct cubes modulo 512 and 6561, keeping affine poles. Forty fail at 2, 134 at 3, and 168 fail at one or both primes. The other 457 pass both tests. These comparisons test local conditions and do not assert rational completability.
