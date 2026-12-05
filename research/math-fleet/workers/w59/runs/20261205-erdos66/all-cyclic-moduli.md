# Uniform logarithmic counts on every sufficiently large cyclic group

For each fixed `c>0` and every sufficiently large integer `m` there is a set `B⊂Z/mZ` with

    max_{z mod m} |r_B(z)−c log m| = O_c((log m)^(5/6)).

Here all representations are ordered. The construction uses the repaired prime-field mask and the padded embedding from `prime-field-parabolas.md` and `cyclic-padding.md`. The parabola and padded embeddings originate in [Cilleruelo, Ruzsa and Vinuesa, Theorems 3.1 and 4.1](https://arxiv.org/abs/0909.5024).

**Changing the modulus.** Suppose a set `T⊂[0,Q)` has all its modular counts within `δ` of `µ`. For `m≥Q`, put `H=⌊m/Q⌋` and `R=m−HQ`, and use the representatives `B=T+Q{0,…,H−1}⊂[0,m)`. Let `a_r,b_r` denote the ordinary counts of `T` at `r,r+Q`, for `0≤r<Q`. Write `w(u)` for the ordered sum count of `[0,H)` at the integer `u`, extended by zero on all out-of-range arguments. At the ordinary target `qQ+r` the exact count is `w(q)a_r+w(q−1)b_r`. Since `w` is 1-Lipschitz on the integers, this differs from `w(q)(a_r+b_r)` by at most `µ+δ`.

A modular row at `0≤z=qQ+r<m` comprises exactly the two ordinary targets `z` and `z+m`. The second target has quotient `q+H+e` on division by `Q`, where `e=⌊(r+R)/Q⌋∈{0,1}`. The triangular weights satisfy `w(q)+w(q+H)=H` for `0≤q<H`. At `q=H` their sum is `H−1`. Shifting the second argument by `e` changes the sum by at most one. Both base rows are within `δ` of `µ`, so the modular count is `Hµ+O(Hδ+µ+δ)` uniformly, including the incomplete terminal interval.

**Parameters.** Put `X=log m`. By Bertrand's postulate choose a prime `p` comparable to `√m/X^(1/6)` with absolute comparison constants. Set `L` to the nearest integer to `p√(cX/m)`, set `K=⌊X^(1/6)⌋`, and set `Q=Kp²`. Then `L` has order `X^(1/3)` with constants depending on `c`; in particular `2≤L≤p^(1/12)` eventually. The prime-field result and the first padding step yield a set `T` with `µ=KL²` and `δ=O(KL^(3/2)+L²)`. Also `H=⌊m/Q⌋` has order `X^(1/6)`. Rounding `L` and `H` gives `Hµ=cX(1+O_c(L^(−1)+H^(−1)))`. The relative error from the two transfer estimates is `O(L^(−1/2)+K^(−1)+H^(−1))=O_c(X^(−1/6))`. This proves the assertion for each `m`, including prime and dyadic moduli.
