# Exactly which two projected sites represent a common prime power?

Let M(n,k)=lcm(n+1,...,n+k), with k,l positive, n+k<=m, and set G=gcd(M(n,k),M(m,l)). The preceding projection theorem bounds G by the gcd of the sum and difference interval LCMs. Those intervals alone forget whether chosen sites arise from the same two original entries.

For a prime power q=p^e, q|G if and only if some integers s,d>=0 satisfy all six tests:
1. 2n<s-d<=2(n+k).
2. 2m<s+d<=2(m+l).
3. 2q divides both s-d and s+d.

Here the first two lines each give two inequalities, and the last gives two divisibilities. For the forward implication the prime-power property supplies a in the first interval and b in the second, both divisible by q. Then s=a+b, d=b-a. Conversely these inequalities and divisibilities give owners a=(s-d)/2 and b=(s+d)/2 in their required intervals, with q dividing both. The prime-power hypothesis is used only to get both individual owners from divisibility of the LCMs; an arbitrary composite divisor need not have a single owner. In the formal Nat statement the subtraction is truncated; the lower bound ensures s>d.

There is a useful implementation in the projected coordinates. Restrict s to [n+m+2,n+m+k+l] and d to [m-n-k+1,m+l-n-1]. The doubled-modulus requirement is equivalent to s and d both being multiples of q and their quotients having the same parity. Necessity follows by adding and subtracting the two divisibilities and cancelling 2. Sufficiency follows by writing the multiples explicitly. When q>=k+l-1 there is at most one multiple in each projected interval; thus at most one ordered pair has to be checked. This works at the dyadic prime using the parity of the *quotients*.

Example: the two length-five blocks 1..5 and 6..10 have common part 60. Their projected LCMs have gcd 2520, divisible by 9. The unique candidate s=d=9 gives s-d=0 outside the allowed range. For 1..5 and 13..17, the projected gcd is 55440, divisible by 16, but the original gcd is again 60. Neither example is a collision.

A finite independent regression compared the criterion with direct Python LCMs and gcds, over 52,479 pairs of intervals and 1,836,765 prime-power tests. The naive projected-divisibility condition gave 193,087 false positives (126,053 had unique candidate sites); the exact test had none. These finite controls are not the proof of the iff theorem and are not a universal collision exclusion. The criterion preserves the missing compatibility information; a new arithmetic argument would still be required to show all possible collisions fail it for some prime power.
