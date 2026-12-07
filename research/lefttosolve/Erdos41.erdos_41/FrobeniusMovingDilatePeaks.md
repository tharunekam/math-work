# Full moving-label Frobenius matchings at critical B_h peaks

Fix h≥2 and a prime p≡1 modulo h. There exist finite B_h rows of size q=p^k and diameter smaller than q^h, all of whose sites are permuted by x↦p x−n with only p moving labels. Their symbolic limiting law can be the uniform independent process on those p labels. Furthermore any prescribed finite nonnegative B_h prefix extends to one infinite B_h row with arbitrarily late critical peaks having 1−o(1) matched fraction at dilation p, using p² moving labels there. The symbolic limit at those peaks is uniform independent on the p² label pairs. The latter row has limsup A(X)/X^(1/h)=(h²−h+1)^(−1/h) and liminf zero. Thus macroscopic motion of the palette in [DilateMatchingPrice.md](DilateMatchingPrice.md) is genuinely necessary even for a single ordinary infinite row, and [MultinomialDilateEntropy.md](MultinomialDilateEntropy.md) is a nonvacuous restriction on moving alphabets.

## A Frobenius-invariant normalized Bose chart

Let a generate F_q^*, take θ^h=a, and let g generate F_(q^h)^*. To check that θ has degree h, the q-Frobenius sends θ to a^((q−1)/h)θ; the multiplier has order h, giving precisely h conjugates. The normalized Bose exponents are
```
s_t = log_g((θ+t)/θ)  mod V,       V=q^h−1,   t∈F_q .
```
Equality of two h-fold exponent sums yields equality at θ of the two monic degree-h products, whose difference has degree below h. Equality of polynomial factors proves B_h. Also θ^p=a^((p−1)/h)θ. Raising the chart point to the p-th power sends its parameter t to t^p/a^((p−1)/h), a permutation of F_q. Multiplication by p thus permutes the exponents modulo V with no additive translation. Multiplication of the entire chart by any common unit u modulo V preserves these properties. Least representatives x give the claimed exact x↦p x−cV for c=0,…,p−1.

Choose u(q) making the representatives x/V equidistributed. More strongly, put R=V/(q−1); the pairs (x/R mod 1, x/V) can be made jointly equidistributed on the two-torus. Write f(m)=q^(−1)Σ_t exp(2πi m s_t/V). Orthogonality and modular B_h give Σ_m |f(m)|^(2h)≤V h!/q^h≤h!. For a fixed frequency pair (i,j)≠(0,0), the joint Fourier coefficient after unit dilation is f(u((q−1)i+j)). Its expected 2h-th absolute moment is at most h!/φ(V/gcd(V,(q−1)i+j)); the denominator diverges because the frequency is eventually nonzero and has absolute size O_(i,j)(q). Diagonal selection over fixed frequencies gives the stated torus limit. The map on each coordinate under a single Frobenius step is multiplication by p mod 1. Hence the first j carry digits floor(p x/V) converge jointly to j independent uniform digits for every fixed j, by the Haar measure of base-p cylinder intervals. This proves the finite-row statement, including the entropy model.

## Keeping all old sites with a two-digit carry

For an old B_h row bounded by M, take q→∞ with M=o(q). Discard the fixed t=0 chart site, which is the only zero projective residue. Write the other multiplied exponents x=r+R l with 1≤r<R and 0≤l≤q−2. The projective residues r form a B_(h−1) chart for fixed summand count: equality modulo R lifts to proportional monic products of linear factors evaluated at θ, and their difference has degree at most h−1. The multiplicative normalization by θ is the same in any fixed-count comparison. A unit dilation remains invertible modulo R.

Use the [projective radix extension](AllOrderProjectiveRadixExtension.md)
```
T=(h−1)q+hM+1,       B=(h−1)T+hq+hM+1,       X=B r+T+l .
```
The radix proof separates different numbers of fresh sites by their low tags. For equal counts below h, projective uniqueness fixes the fresh multiset, and for all h fresh sites the high and low sums recover their full Bose sum. Thus adjoining all q−1 sites extends the original B_h prefix. Removing the one fixed parameter preserves their Frobenius permutation. If x'=p x mod V, put c=floor(p r/R) and d=floor(p x/V). The exact identities p r=r'+Rc and p l+c=l'+(q−1)d give
```
p X−X'=(BR−1)c+(q−1)d+(p−1)T,        0≤c,d≤p−1 .
```
For large q the p² possible labels are distinct because BR−1>(p−1)(q−1). Every fresh site therefore has a genuine matched image. With the old count o(q), their fraction of the total tends to one. The two-torus limit above proves that every fixed sequence of j ordered carry pairs has frequency tending to p^(−2j); the two coordinates and the successive times are independent in the limit.

Choose each q large enough relative to all preceding heights, counts and Fourier tolerances. The endpoint BR is asymptotic to (h²−h+1)q^h. Equidistribution of r/R, the local projective B_(h−1) small-window bound, and the empty interval before the first fresh site give the claimed upper and lower limits exactly as in the cited radix construction. These peaks use a row-dependent macroscopic alphabet at each stage. No fixed-label critical matching or positive lower h-root density is asserted.
