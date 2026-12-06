# No base-3 quartic-plus-one pseudoprime for k twice any prime

**Theorem.** For every prime L, if k=2L and k^4+1 is composite, then 3^(k^4) is not 1 modulo k^4+1. There is no upper bound on L in this statement.

Write N=k^4+1 and assume the congruence. The case L=2 is checked with the small cases below. For the rest L is odd. The integer N is odd, coprime to 3 and L. Every p|N satisfies p=1 mod 8 because k has multiplicative order 8 modulo p.

**Removing the L-primary part.** From N take the product D of all full prime powers p^e||N for which L does not divide the order of 3 modulo p^e. These orders divide k^4=16L^4 and hence divide 16. Consequently D divides

    3^16-1 = 2^6 * 5 * 17 * 41 * 193.

As each p is 1 mod 8, D is a product of a subset of 17,41,193. Each p outside D is 1 modulo L, because L is different from p and divides its multiplicative order, a divisor of p^(e-1)(p-1). Thus N/D is 1 mod L and N is 1 mod L, so D is also 1 mod L. Unless L divides one of the seven positive integers D-1 from a nonempty subset, D must equal 1. In that case each p|N is 1 mod 8L.

**Counting factors.** The following independent observation applies to every k>1. If all prime divisors of k^4+1 are 1 mod k and the number is composite, there are exactly two prime factors counting multiplicities. Four or more would already have product at least (k+1)^4. With three factors, write them as 1+kA,1+kB,1+kC. Each of A,B,C is at least 2: k+1 cannot divide k^4+1 as its remainder is 2, less than k+1. Expanding gives k|(A+B+C) and ABC<k. But A+B+C<=ABC for A,B,C>=2, a contradiction.

**Vieta descent.** If (1+kA)(1+kB)=k^4+1, expansion gives the positive integer

    H=(A+B)/k = k^2-AB = (A^2+k^2)/(Ak+1).

For positive x<=y with x^2+y^2=H(xy+1), set z=Hx-y=(x^3-y)/(xy+1). This is integral, nonnegative (its numerator is greater than minus its denominator), and strictly smaller than x (use y>=x). Also z^2+x^2=H(zx+1), and gcd(z,x)=gcd(x,y). Descent reaches (0,g), where H=g^2 and g=gcd(x,y). This gives H=gcd(A,k)^2. The descent is the argument used for the divisibility theorem in IMO 1988, problem 6; the factor application here needs the explicit gcd identity.

Apply these facts in the D=1 case. If N were composite its two prime factors p,q would be 1 modulo 8L, so A=(p-1)/k and B=(q-1)/k are multiples of 4. Neither A nor B is divisible by L. Indeed if p=1 mod L^2, then q=1 mod L^2 since their product is 1 mod L^2. Being 1 modulo 8 as well, both would be at least 8L^2+1 and their product would exceed 16L^4+1. Therefore gcd(A,k)=2 and H=4. Write A=4s,B=4t. Then A+B=4k and AB=k^2-4 give

    s+t=2L,   4st=L^2-1,   (s-t)^2=3L^2+1.

Put w=|s-t|. It is even and w>1. The odd positive integers w-1,w+1 are coprime and have product 3L^2. At least one of them is coprime to L and thus divides 3. Consequently w-1<=3, which implies L<=2 and contradicts odd primality.

**Finite closure.** Exhaustive trial division of the seven D-1 values plus L=2 leaves L in {2,3,5,19,23,29,41,43,59}. For 2,3,23,41,59 the moduli 257,1297,4477457,45212177,193877777 are prime by trial division through each square root. For 5,19,29,43 the Fermat residues are 7454,201639,9411094,27964485. They are all different from 1. The ordinary Node.js verifier reconstructs the factorization and the complete finite check using only integer arithmetic.

This proves the displayed theorem. It leaves other bases k in the registered existence question unresolved.
