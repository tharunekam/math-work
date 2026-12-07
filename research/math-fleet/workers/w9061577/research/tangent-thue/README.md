# Integral points in five rational tangent planes of the shifted cubic

Let F(x,y,z) be the sum of x³−x, y³−y and z³−z. A representation of 8782 by three generalized square-pyramidal numbers is equivalent to an all-odd integer solution of F=210768, via x=2a+1. The five seeds P/d are the second through sixth entries in cases.json. For each seed the receipt excludes every other integral point of max-norm at most 10^240 in its tangent plane. The two integral seeds themselves have mixed parity. Permuting the three coordinates gives the same result for the corresponding permuted planes. This leaves all other plane sections and the unbounded existential open.

## Reduction to primitive binary cubics

Write P=(a,b,c) with denominator d>0. The integral normal vector to its tangent plane is proportional to A=(3a²−d²,3b²−d²,3c²−d²). The checker obtains a basis U,V of the integer solutions to A·v=0 via Bézout, then Gauss-reduces it. It verifies that the cross product is the primitive normal up to sign. Therefore any primitive integer direction has form W=mU+nV with coprime integers m,n.

If an integral point R differs from P/d on the tangent section then dR=P+kW with integral nonzero k, since dR−P is an integer vector proportional to the primitive W. Substitution shows

    k C(m,n) = −Q(m,n),
    C(m,n) = sum_i W_i³,
    Q(m,n) = 3 sum_i P_i W_i².

In each case C has no projective rational zero, as witnessed by the prime in the receipt at which its primitive cubic has invertible leading coefficient and no finite root. Conversely an integer quotient k gives the proposed integral point precisely when d divides each component of P+kW. The checker tests the original F equation and parity on reconstructed coordinates.

Write C=cC0 and Q=qQ0 with positive contents, and g=gcd(c,q). The binary resultant R0=Res(C0,Q0) is nonzero. For primitive (m,n), gcd(C0(m,n),Q0(m,n)) divides R0. The two integral Bézout identities for the homogeneous resultant give this divisibility after multiplication by powers of m and n, which are coprime. Thus D=|C0(m,n)| divides |R0|q/g. The program computes the integer Sylvester determinant and checks its contents, the exact factorization of the divisor bound and recursive Lucas certificates for every input prime.

## Projective congruences and Thue equations

For each power p^e exactly dividing D, the primitive direction satisfies C0=0 modulo p^e and Q0=0 modulo p^e/gcd(p^e,q/g). One of m,n is a unit. The checker enumerates the two disjoint charts n invertible and m invertible with n divisible by p, using direct lifts at small primes. For a large prime with e=1 and both active equations the polynomial gcd gives every finite projective root. The linear constraints at different primes combine by CRT to a lattice of determinant D. Substituting its basis into C0 and dividing by D gives an integral binary cubic H. The desired solutions satisfy H(x,y)=±1. Unimodular basis changes preserve all integer solutions.

All the binary cubics used here have negative discriminant, with one real root alpha of H(t,1)=a t³+b t²+c t+d and a>0. Let beta be a nonreal root and K=a Im(beta)². If H(x,y)=±1 and y>0, then gcd(x,y)=1 and

    |x/y−alpha| ≤ 1 / (K y³).

Once y>2/K, Legendre's criterion makes x/y a regular continued-fraction convergent of alpha. An elementary lower bound for K follows from |disc H|=4a⁴ Im(beta)² |alpha−beta|⁴ and the Cauchy bound on all roots. When needed, dyadic bracketing of alpha improves the lower bound via 4aK=3a²alpha²+2ab alpha+4ac−b². All bounds use integer arithmetic. Small y and y=0 are tested directly.

The continued fraction is generated exactly. After extracting t=floor(alpha), replace H(X,Y) by −H(tX+Y,X), whose unique real root is 1/(alpha−t) and whose leading coefficient is positive. Binary search at integer arguments finds each partial quotient. For max(|m|,|n|)≤10^250, the inverse lattice matrix gives the sufficient denominator bound for the transformed fraction. The two-by-two minors of the original tangent basis show that every physical point with max norm ≤10^240 is in range, which the program verifies explicitly for each seed.

The first case, on F=192, is a positive control. Its distinct all-odd solution (−5,−3,7) is recovered from the mixed-parity rational tangent point (−3,2,6).

## Reproduction

From this directory run

    node verify.mjs | diff -u receipt.json -

No external algebra library or floating-point root approximation is used by the certified search.
