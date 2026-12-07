# Density of everywhere locally soluble primitive index lines for 8782

Choose the four integers `(A,B,u,v)` uniformly in `[-X,X]^4`, restricting the sample to primitive directions `gcd(u,v)=1`. Use the original integer indices `(A+uk,B+vk,c)` and the signed square-pyramidal polynomial `P(t)=t(t+1)(2t+1)/6`. As the integer `X` tends to infinity, the proportion of parametrizations for which `P(A+uk)+P(B+vk)+P(c)≡8782` has a solution for every positive modulus tends to

```
δ = product over bad primes p of (1 − 1/[p(p+1)]),
0.927597331037280376161824 ≤ δ ≤ 0.927597423797013480111576.
```

Here a prime is bad if `t³−t≡210768 (mod p)` has no solution. The statistic counts the four integer parameters in this box. Different parametrizations of the same integral line are included with their box weights. No bound or count for actual integral representations follows from this density.

For a primitive line let `D=gcd(u+v,A+B+1)`. By the complete affine-line local criterion in this directory, if `D>0` the obstruction is exactly a bad prime dividing `D`. Indeed each root at a good prime can be lifted to every prime power: at primes at least 5 one may choose a simple root, at 3 the derivative is a unit, and at 2 the even root is simple. For `D=0` both sums vanish and reduction at 5 already rejects the line. In particular, a good prime never obstructs a primitive line.

For a fixed prime `p`, there are `p²−1` allowable nonzero direction pairs modulo `p`. Exactly `p−1` have `u+v=0`, and independently `p` of the `p²` offset pairs have `A+B+1=0`. Thus the conditional probability of an obstruction at a bad `p` is exactly `1/[p(p+1)]`. On first requiring primitivity and admissibility only at primes up to a fixed cutoff `Y`, the Chinese remainder theorem gives the product of the corresponding local factors. For the unrestricted direction sample, the primitive factor at each prime is `1−p⁻²`.

To remove the cutoff in the genuine integer box, first omit the pairs `u=v=0` and the tuples `u+v=A+B+1=0`. Each exceptional set has relative size `O(X⁻²)`. Any remaining prime that witnesses nonprimitivity or rejection divides a nonzero integer of absolute value at most `2X+1`. For either event and each prime `p`, its relative frequency is `O((1/p+1/X)²)`, with an absolute constant: for nonprimitivity count the multiples in each direction interval; for rejection fix `u,A` and count independently the allowed residues of `v,B`. Summing over all integers `Y< p ≤ 2X+1` bounds the discarded proportion by `O(1/Y+log(X)/X)`. The product limit follows by taking `X→∞` and then `Y→∞`; division by the positive primitive density `1/ζ(2)` gives the conditional result above.

Run `node research/fixed-difference/affine-lines/density.mjs` from the worker directory. The existing quotient-ring prime classifier tests every prime through 10,000,000 and finds 221,714 bad ones. The new calculation uses integer-only rounding outward before and after each multiplication. The tail product lies between `H/(H+1)` and 1 because `∑_{k>H}1/[k(k+1)]=1/(H+1)` and a product of `1−aᵢ` with nonnegative `aᵢ≤1` is at least `1−∑aᵢ`. The final interval in `density.json` includes both this infinite tail and all rounding error of the finite Euler product.
