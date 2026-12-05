# A lower bound from every prime power dividing the width

Write `n=∏ ℓᵉ`, taking the product over distinct prime divisors of `n`. For every pair `(ℓ,j)` with `1≤j≤e`, one can choose a **different** prime `r(ℓ,j)≠3` of odd valuation in `10ⁿ−1`, satisfying

```
vℓ(ordᵣ(10)) = j,        r(ℓ,j) ≥ ℓʲ + 1.
```

In particular, for `n≥2`,

```
sf(10ⁿ−1) ≥ ∏_{ℓᵉ∥n} ∏_{j=1}^e (ℓʲ+1)  >  ∏_{ℓᵉ∥n} ℓ^{e(e+1)/2}.
```

At indices which are `d`th powers this gives `sf(10ⁿ−1)>n^((d+1)/2)`. At a prime power `n=ℓᵏ` it gives `sf(10ⁿ−1)>ℓ^{k(k+1)/2}`. In particular the squarefree part grows faster than any fixed power of the index along powers of a fixed prime.

To prove the selection, repeat the smallest-prime descent in the full-order proof down to index one. At the step whose current index `N` loses the prime `ℓ`, put `j=vℓ(N)`. The fresh odd-valuation prime supplied by that proof has `vℓ(ordᵣ(10))=j` and does not divide `10^{N/ℓ}−1`. By construction the primes selected at the smaller indices have odd valuation at every larger index along the chain. They are all distinct. Since `ordᵣ(10)|r−1`, the displayed bound follows. For a `d`th power each nonzero `e` is at least `d`; summing the exponents gives the stated consequence. [Full-order theorem and proof](FULL_ORDER.md)

For a primitive H2 upper word at a prime-power width `w=ℓᵏ`, each sign's cyclic span `h` thus satisfies `h>k(k+1)log₁₀(ℓ)/2`. For any `d`th-power width `w≥2` it satisfies `h>(d+1)log₁₀(w)/2`. These are sharper than the general logarithmic bound along widths rich in repeated prime factors. If the sign instead lies in a coset of size `m` and its spacing `n=w/m≥2` is a `d`th power, use `sf(10ⁿ−1)≤9m²` to obtain `w^(d+1)<81m^(d+5)`. [Span and grid divisibilities](FULL_ORDER.md)
