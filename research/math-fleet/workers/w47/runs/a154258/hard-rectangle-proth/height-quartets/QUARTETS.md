# Four consecutive inputs with exact least maximum indices (2k−2, k, k, k)

Let h(n) be the smallest value of max(s,t) among the original Sun representations of n. For every k≥5 with 3∤k, there are arbitrarily large even integers n such that

    (h(n), h(n+1), h(n+2), h(n+3)) = (2k−2, k, k, k).

A single odd prime p witnesses all four exact heights, using the index pairs (2k−2,k−2), (2,k), (3,k), (4,k), respectively. The first target can require almost twice the index of each of its three immediate successors.

## Intrinsic heights of the four shifts

Put x=F_k². The standard doubling identity gives

    F_{2k−2} = F_{k−1}(F_k+F_{k−2}) = F_k²−F_{k−2}².

So (2k−2,k−2) represents the shift x. Its Fibonacci terms cannot both be even, since that would require both k−1 and k−2 to be divisible by three. For t≥k the sum F_s+F_t² strictly exceeds x. For t≤k−1 and s≤2k−3 it is strictly smaller, by the exact identity

    F_k² − F_{k−1}² − F_{2k−3} = F_{k−1} F_{k−4} > 0.

Indeed, use F_{2k−3}=F_{k−1}²+F_{k−2}² and the Fibonacci recurrence. The least possible maximum index for x is therefore precisely 2k−2. For j=1,2,3 choose the ordinary Fibonacci value j and the squared value F_k. The latter is odd by 3∤k. Every pair of indices strictly below k gives a shift smaller than x, by the same inequality. Thus the three intrinsic heights for x+j are exactly k.

## Simultaneous realization at arbitrarily large inputs

Take D at least x+3 and at least F_{2k−2}+F_{2k−2}². Apply the previously proved `A154258.Isolated.repeat_pattern D B` from `isolated-shifts/IsolatedPattern.lean`, for an arbitrary lower bound B. Its uniqueness clause supplies an odd prime p>B such that, for every c,d≤D and prime q with q+c=p+d, one has q=p and c=d. Put n=p+x. All shifts in the four earlier rectangles are at most D. Any smaller-height representation would therefore have its own shift exactly x+j, contrary to the intrinsic bounds just proved. The four displayed pairs give the upper bounds. Since p and x are odd, n is even. This establishes all four exact original heights at once. Only the prime-isolation step is inherited from the earlier theorem.

## Explicit examples

| k | Heights in order | Digits in the common prime | Eligible earlier ordered pairs checked |
|---:|---|---:|---:|
| 13 | 24, 13, 13, 13 | 117 | 750 |
| 25 | 48, 25, 25, 25 | 419 | 3,286 |
| 26 | 50, 26, 26, 26 | 415 | 3,584 |
| 49 | 96, 49, 49, 49 | 1,213 | 13,734 |
| 73 | 144, 73, 73, 73 | 2,341 | 31,350 |

The decimal first inputs and common primes are in certificates.json. In total the twenty target integers require testing 52,704 eligible earlier pairs. The verifier enumerates them all. Even residuals exceed two. Each remaining residual shares a divisor larger than one with the supplied positive modulus M, which is strictly smaller than every earlier residual. This gives an actual proper divisor in every case. Each common p=b·2^e+1 has positive odd b<2^e and an exact Proth witness a with a^((p−1)/2)≡−1 mod p. Python checks these congruences using integer modular exponentiation. JavaScript independently searches the prime progression by a small-prime sieve and certifies with a Jacobi-negative base.

Run `python verify.py` to check the exact data. The infinite quartet result and these twenty inputs sharpen the height obstruction for represented inputs. The universal existence assertion at all inputs remains open.
