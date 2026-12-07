# Perfect powers with exponent at least four

Let a>1 be odd and e≥4. Then n=a^e cannot satisfy n−1=2^x c(n) for any x≥1, where c(n) is the original A226014 least return. This includes bases having arbitrarily many distinct prime divisors. The Mersenne alternative also fails for every odd proper power, as proved in lean/MersenneProper.lean.

## Reducing to the fixed support

Let r be the product of the distinct primes in a, D=ord_r(2), R=gcd(n,2^D−1) and m=n/R. The fixed-support identity and full-lift obstruction give ord_n(2)=mD and m<R for any candidate. In particular R²>n. The odd-representative bound c(n)<mD gives, on writing B=2^x,

    BD > (n−1)/m ≥ R−1.

Here D≤r−1≤a−1. All quotients in these inequalities are ordinary real quotients.

## Exponents at least five

For odd e≥5, put t=(e−1)/2. Then t≥2 and R>a^t. It follows that BD>R−1≥a^t and B>a^{t−1}≥a. But the quotient (a^e−1)/(a−1) is odd, so the power of two B dividing a^e−1 divides a−1.

For even e=2t≥6 one has t≥3, R>a^t and therefore B>a^{t−1}. On the other hand, the standard even-exponent 2-adic formula yields B≤e(a+1)=2t(a+1). If a≥7, then a^{t−1}>2t(a+1). At t=3 this is a²>6(a+1), already true at a=7, and each further increase in t multiplies the left side by a while the right side grows by a factor at most 4/3. The remaining odd bases 3 and 5 are covered by prime_power_exclusion.md.

## Fourth powers

Prime-power bases are already excluded, so suppose a has at least two distinct prime factors. Write r=pv, where p is an odd prime, v>1 is odd and gcd(p,v)=1. The order of 2 modulo r divides lcm(p−1,φ(v)). Both arguments of the lcm are even, so D≤(p−1)φ(v)/2≤(a−1)/2.

Since R>a², we now have BD>R−1≥a², giving B>2a. Put h=max(v₂(a−1),v₂(a+1)). One of the two valuations is 1, and v₂(a²+1)=1. Therefore B divides 4·2^h and 2^h>a/2. The one of a−1,a+1 having valuation h equals 2^h: it is a positive odd multiple of 2^h at most a+1≤2^{h+1}. Thus a=2^h±1. As r divides a, the order D divides h in the minus case and 2h in the plus case. It follows that

    (2^h−1)² ≤ a² < BD ≤ 8h·2^h.

For h≥6, one has 2^h−2≥8h, by induction from h=6. Multiplying by 2^h and adding 1 contradicts the last strict inequality. Among odd bases 2^h±1 for h≤5, the only ones with at least two distinct prime divisors are 15 and 33. For a=15, D=4 and R=gcd(15^4,15)=15. For a=33, D=10 and R=gcd(33^4,1023)=33, since 1023=3·11·31. Both contradict R>a².

## Scope and verification

This proof extends the prime-power result to all odd perfect powers of exponent at least four in the binary branch. Squares and cubes with mixed prime support remain outside this argument. The fixed-support reduction used above is proved in fixed_prime_support.md. The generalization in this manuscript has not been assembled in Lean. The worker's formal Mersenne result applies already for exponent two.
