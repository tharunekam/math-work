# Sixteen-bit integer cores in every large even dimension

For every odd `5≤d≤65535` with `3∤d`, other than the eleven Gold/Kasami cores listed below, an explicit small-field certificate records three simple distinct input pairs for `D_d(X)=(X+1)^d+X^d` in a field of degree `m` with `gcd(m,ord_d(2))|2`. There are 21,833 such certificates. Their fields have degrees between 3 and 19 and their endpoint pairs, if present, are ordinary simple inputs for a positive odd exponent. The one-field proof supplies a component defined over the four-element field from each certificate regardless of its small test degree. Its ordinary six-input Hasse–Weil bound gives
```
Δ(n,d)≥6    for all even n with    2^(n/2)≥2(d−3)²(d−5)+9.
```
Across the entire range, `n≥98` suffices. The separate verifier checks irreducible binary moduli, both the multiplicative order and its primal-factor minimality, the six values, the six simplicity conditions, and exact range coverage.

The only remaining cores are
```
5, 13, 17, 65, 241, 257, 1025, 4033, 4097, 16385, 65281.
```
They are precisely the eligible Gold and Kasami exponents in this range. Each gives four-uniform permutations in infinitely many even degrees. An arithmetic progression with `gcd(k,n)=2` and `n≡2 mod4` suffices for the corresponding even Gold or Kasami parameter `k`.

## The remaining Kasami dimensions

For `K=2^(2k)−2^k+1`, even `k`, every `g=gcd(k,n)>2` yields at least `2^g` inputs because the restriction to the degree-`g` subfield is the identity. When `n≡2 mod4` and `g=2`, the known positive Kasami condition applies. For `4|n` and `4|k`, again the four-dimensional subfield is fixed. Consider `k≡2 mod4`. In the field defined by the binary polynomial `X⁸+X⁴+X³+X²+1`, the representatives 8, 24, 70 and their translates by 1 give equal derivatives for exponent 13 at output 68; all six inputs are simple. The integer representation uses polynomial coefficients from the low bit upwards. For `k≡2 mod8` the exponent `K` equals 13 modulo 255; for `k≡6 mod8` it equals 208, which is `16·13 mod255`. The output Frobenius preserves equalities. In either case `gcd(K−1,255)=3`, so the simplicity condition is the same for these six inputs.

The identity `(2^k+1)K=2^(3k)+1` implies `ord_K(2)|6k`. In the case `k≡2 mod4` this gives `gcd(8,ord_K(2))|4`. The degree-eight simple fibre therefore supplies an admissible triple component defined over degree dividing four. Whenever `4|n`, the same six-input cutoff applies for this `K`. The convenient bound `n≥12k+2` suffices for every even `k≥2`, since `K−3≤2^(2k)−1`. This handles 4033 as well as 13 without requiring an unconditional differential spectrum for all parameters.

It follows, using the standard Gold kernel formula, that every four-uniform permutation in even `n≥98` whose exponent, or whose multiplicative inverse exponent, has binary support in a cyclic interval of length sixteen belongs to the registered standard families. Rotate the support into the bounded range, remove the output Frobenius factor, and apply the table or the Gold/Kasami cases. An odd core of one is linear; a multiple of three cannot be a permutation in even degree.

The all-parameter positive rational theorem is an independent result for proper rational representatives with both odd indices greater than one. Here the smaller index is one; the bounded range and the Kasami congruence handle a complementary case.
