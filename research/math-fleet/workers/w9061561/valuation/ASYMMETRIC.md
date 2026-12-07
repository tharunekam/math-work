# A sharp common-factor obstruction and an aperiodic compatible construction

Let T(n)=n(n+1)/2 and let D concatenate ordinary adjacent unsigned decimal differences. The centered indices are u=2n+1 and v=2m+1, so 8T(n)+1=u².

## An unconditional restriction on every exact pair

If D(T(n))=T(m) and 5 divides both centered indices, then T(n)≡3 modulo 500 and 25 does not divide u. Thus gcd(u,v) is never divisible by 25. The pair n=122, m=22, T(n)=7503, D(T(n))=253 shows that a common factor 5 is possible. No restriction on the magnitude of n or m is assumed.

Indeed, 5 divides 2j+1 precisely when T(j)≡3 modulo 25. For T(n)≥100, write its final three input digits as a,b,c, allowing zeros within this terminal block. The two simultaneous residue requirements are

    100a+10b+c ≡ 3 (mod 25),  10|a−b|+|b−c| ≡ 3 (mod 25).

There are exactly two pairs of residues (003,03) and (503,53). One can check just the 40 first residues 3+25i, 0≤i<40. The three small input indices n=2,7,12 with T(n)<100 and 5|2n+1 have differences 0,6,1 respectively and none is 3 modulo 25. When T(n)=500t+3, (2n+1)²=4000t+25 has 5-adic valuation exactly 2. Further, n modulo 200 lies in {2,77,122,197}. This follows by the exact 1,000-index period of T(n) modulo 500 and a finite calculation.

## An infinite compatible family with arbitrarily large output valuation

For every decimal precision k≥2 and every r≥1 with 2r≥k there are genuine nonnegative triangular indices n,m with

    v₅(2n+1)=1,   v₅(2m+1)=r,   D(T(n))≡T(m) (mod 10ᵏ).

The constructed input and difference suffixes are nested as k grows and the low-to-high output word is not eventually periodic. This gives a simultaneous solution at every finite decimal precision outside the periodic templates used in the earlier two-block searches. The modular conclusion leaves the leading digits unrestricted.

Start with the three-digit input suffix A₂=003 and the two-digit output suffix Y₂=03. At precision k insist 5ᵏ divides 8Yₖ+1. The unique e∈{0,1,2,3,4} such that (8Yₖ+1)/5ᵏ+8·2ᵏe≡0 modulo 5 gives Yₖ₊₁=Yₖ+e·10ᵏ. If a is the leftmost digit of the current input word, prepend a legal digit b at distance e from a. Such a digit exists since max(a,9−a)≥5. Choosing the least legal b gives a deterministic construction. The input stays 003 at its low end. Its k adjacent differences are exactly the padded digits of Yₖ.

For the true triangular input, write Aₖ=3+25s; s is a multiple of 40. Solve f(z)=2z²+z≡s modulo 10^(k+1) by the nonsingular lift starting at z=0 modulo 10. Set n=10z+2, using a positive representative of the lifted class large enough to retain all k+1 suffix digits. The exact identity T(5i+2)=25T(i)+3 gives T(n)≡Aₖ modulo 10^(k+1). Its center is 5(4z+1), of valuation 1.

For the true output triangle, solve f(b)≡Yₖ modulo 2ᵏ by binary lifting. The derivative 4b+1 is odd so every binary correction is unique. Impose additionally b≡(5ʳ−1)/4 modulo 5^(r+1) by CRT; the integer on the right exists because 5≡1 modulo 4. Then v₅(4b+1)=r, while 8f(b)+1=(4b+1)²≡0 modulo 5ᵏ. Since 8Yₖ+1≡0 modulo 5ᵏ, f(b)≡Yₖ modulo 10ᵏ. Taking m=2b gives the claimed two actual triangles. Both n and m can be increased without bound along their respective index classes.

An eventually periodic sequence of low-to-high decimal digits would give a 5-adic rational with reduced denominator dividing 10ʰ−1 for some h≥1, hence an odd denominator. Our output's 5-adic value satisfies 8Y+1=0, so would equal −1/8, a contradiction. This proves nonperiodicity directly from the construction. Paired input and output form a 10-adic solution: the compatible input suffixes have 8A+1 square in Z₅ by the foregoing normalized lift, every 1 mod 8 unit is square in Z₂, and the output has singular 5-adic root 0; both have compatible systems of ordinary triangular-index roots.

The separate executable constructs and checks the actual integer index pairs at precisions through 512. Each decimal edge is calculated from the ordinary positive input triangle a second time. At the last precision the output index has center valuation 512 and the input has center valuation 1. No constructed modular equality is reported as equality of the whole integers.
