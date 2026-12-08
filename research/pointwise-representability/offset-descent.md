# A fixed-input two-square test for restricted offsets

Put S = R² + T², with R = 2^a 3^b and T = 2^c 5^d. For n ≥ S, let g = gcd(n,S). Then there are free coordinates x,y with n = S+x²+y² exactly when (n−S)/g is a sum of two squares.

Indeed, an odd prime p ≡ 3 (mod 4) cannot divide T. If p divided S, then (R/T)² ≡ −1 (mod p), contradicting Euler’s criterion. Every divisor of S is therefore supported on 2 and primes 1 modulo 4. Dividing the residual by g changes none of its valuations at primes 3 modulo 4. Fermat’s two-square criterion proves both implications, including residual zero by direct representation.

In particular, take arbitrary integers u ≥ v ≥ 1 with v dividing S. At the input n = u(S/v) these particular restricted roots work exactly when u−v is a sum of two squares. This follows since n−S = (S/v)(u−v) and the first factor has no inert prime divisor.

For all b,d ≥ 0 put r=3^b and s=5^d. At 7(r²+s²)/2 the prescribed roots work, with free coordinates (r+3s)/2 and |3r−s|/2. At 23(r²+s²)/2 the same roots fail, since 21 contains 3 and 7 to odd exponents. If b and d have equal parity, both inputs are 7 modulo 8: each of 9 and 25 is 9 modulo 16, with square 1. For b=d=2 the inputs are 2,471 and 8,119. The first is 9²+25²+1²+42².

The criterion requires a choice of restricted offset on the given n. It does not prove that every n>1 has a successful choice. The second family excludes only the displayed pair, not other representations of the same input.
