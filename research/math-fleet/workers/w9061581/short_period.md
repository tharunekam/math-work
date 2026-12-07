# A necessary lower bound on the binary period

Let n > 1 be odd, let d be the multiplicative order of 2 modulo n, and let c be the least positive return in the map from the registered statement. Assume n−1 = c·2^x for x>0. Then exactly one of these alternatives holds:

* n = 2^(2^r)+1 for some r≥0. Here d=2·2^r and 2^d=(n−1)^2.
* 2^d > n². More precisely, if a is the 2-adic valuation of n−1, then (2^d−1)/n ≥ n+2^(2a)−2.

In particular, a composite with binary period at most 2 log₂(n) can satisfy this cycle condition only if it is a Fermat number. This theorem concerns the cycle branch of the statement. The Mersenne branch is independent.

## Proof

Put Q=(2^d−1)/n. Its d binary digits give the repeating block of 1/n in base 2, allowing leading zeros. The number of ones in this block equals the number of odd residues in the doubling orbit of 1 modulo n: an old remainder r gives binary digit 1 exactly when its next remainder 2r mod n is odd. The map on odd residues in the exact conjecture takes the first return of inverse doubling to the odd residues. Consequently c is the number of ones in Q. See also [the orbit derivation](balanced_semiprimes.md).

Since (n−1)Q = 2^d−(Q+1), Q is odd, and 0<Q+1<2^d, put a=v₂(n−1)=v₂(Q+1). In particular a≥1. Define the positive odd integers b=(Q+1)/2^a and s=c/2^v₂(c). The cycle hypothesis gives n=2^a s+1. The identities Q=2^a b−1 and nQ+1=2^d yield

    2^d = 2^a (2^a b s + b − s).

As n≥2^a+1 and Q≥2^a−1 we have d≥2a. Therefore 2^a divides b−s. The binary digits of Q consist of the digits of b−1 followed by a ones. Hence

    s ≤ c = a + popcount(b−1) ≤ a+b−1.

If s≥b then 0≤s−b≤a−1<2^a, so s=b. Now 2^d = 2^(2a) b² forces the odd integer b to equal 1. Thus s=1, Q=2^a−1 and c=a. Since the odd part of c is 1, a is a power of 2. This gives exactly the Fermat family and verifies the displayed relation for d. Its orbit also follows directly from [the formula for 2^h+1](fermat.md).

Otherwise b−s is positive and divisible by 2^a. Hence

    Q−n = 2^a(b−s)−2 ≥ 2^(2a)−2 > 0.

Multiplying by n and adding 1 gives 2^d>n².

## Two infinite repunit families

Let B=2^h with h≥2. For k≥3, the base-B repunit n=(B^k−1)/(B−1) has d=hk. Indeed n divides 2^(hk)−1 and is larger than 2^(hk/2), so no proper divisor of hk can be its order. Its repeating block has value (2^(hk)−1)/n=B−1, giving c=h. But the odd part of n−1 is 1+B+…+B^(k−2)>h. The cycle condition fails. Since n≡1 mod 4, n+1>2 has 2-adic valuation 1, excluding the second branch.

For odd k≥3 take n=(B^k+1)/(B+1). Now 2^(hk)≡−1 modulo n, so d is even and hk/(d/2) is odd. If this odd integer exceeded 1 then d/2≤hk/3, whereas n≥(B−1)B^(k−2)+1 > B^(k/3)+1. This contradicts n dividing 2^(d/2)+1. Thus d=2hk. Negation pairs all orbit residues with opposite parity and gives c=hk. The odd part of n−1 is

    (B−1)(1+B²+⋯+B^(k−3)).

For k≥5 this exceeds hk, as B−1≥h and 4^(k−3)>k. At k=3 the cycle condition requires 2^h−1=3·oddpart(h). It fails for h≥4 since 2^h−1>3h, and direct inspection of h=2,3 leaves only h=2 and n=13, a prime. Here again n≡1 mod 4 excludes the Mersenne branch.

The two formulas rule out every composite in both stated families, independently of its base-10 order.
