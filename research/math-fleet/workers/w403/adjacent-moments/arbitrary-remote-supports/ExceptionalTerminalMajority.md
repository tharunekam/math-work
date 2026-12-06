# A three-quarters bound at the smaller exceptional order

In a positive affine family for @kamijyojapan's adjacent-support question, let `k,j` count the ordinary and exceptional moving marks. Let `C,B` be their fixed dyadic marks. Let `u` be the smallest positive velocity and `b` the number of exceptional marks there. Assume the smaller terminal order is exceptional, `K=j+3=2^A`, `A` is odd, and the ordinary terminal order `Q=k+1` satisfies `g=Q−K≥3`. If the fixed exceptional cardinality is nonzero modulo three, then **at least three quarters of K occur at the least exceptional velocity**, and each of the two residue populations of those marks is divisible by three.

The only alternative with fewer than `3K/4` has exactly `b=K/2`. Its fixed exceptional marks have positive and negative residue populations congruent to 2 and 1 modulo three, respectively. Every power of three is locally compatible with this exception in the constant, top and top-minus-minimum equations simultaneously, after prescribing arbitrary initial binary masks. These constraints allow isolated finite configurations and both unrestricted signed residuals remain open.

## Two terminal coefficients

Write `W_d(U)=Σ(d)_t e_t(U)`, with rising factorial and dyadic weights. At the top, after moving weight products and factorials have been divided out, `W_K(B)=r W_Q(C)`. The factor `r` contains the integers from `K` through `Q−1`, times a dyadic unit at three. It contains `K+1≡0 mod 3`. Therefore `W₂(B)≡0`. With `σ=Σ_{w∈B}w` we have
\[
 W_2(B)\equiv1-\sigma,\qquad W_1(B)\equiv1+\sigma+\sigma^2-|B|\pmod 3.
\]
This uses only the first two elementary symmetric functions and `w²≡1`. Hence `σ≡1` and `W₁(B)≡−|B|`.

At the top degree minus `u`, exactly one minimum mark is omitted. The ordinary factorial divided by the exceptional one is `2(k−1)!/(j+1)!`, containing `K−1,…,K+g−2`. It also contains `K+1`. If `3∤|B|`, the exceptional fixed factor `W_{K−1}(B)≡W₁(B)` is a unit. It follows that the exceptional minimum reciprocal sum is zero modulo three. Dyadic units are their own reciprocals in this field, so the positive and negative populations agree modulo three.

By [the minimum-class primitive criterion](MinimumVelocityMajority.md), neither population can equal two modulo three. To recall the reason, put `K₀=K−b`, also a power of two. The polynomial `Z^(K₀−1)∏(1+wZ)` over exceptional minimum marks has a primitive with dyadic rational coefficients, since `oddpart(K₀+t)|e_t` for every `t`. Over the field of three elements, a nonzero derivative cannot have a root of multiplicity two modulo three. Translation to that root proves the assertion directly. The two populations are therefore both zero or both one modulo three. Their total is zero or two, whereas `b=K−K₀` is zero or one since `K≡2`. Both populations must be zero. The powers `K,K₀` agree modulo three, so their exponents differ by at least two. This gives `b≥3K/4`.

If `b<3K/4`, the preceding dichotomy for two distinct powers of two gives `b=K/2`. The exceptional minimum sum is now nonzero modulo three since the total is one modulo three and the two populations individually avoid two. The same coefficient equation forces `W₁(B)=W₂(B)=0 mod 3`. Thus `|B|≡0` and `σ≡1`, giving the asserted two fixed populations.

## Why the three equations can lift together

For every odd exponent `A`, every integer `Q≥2`, and every pair of 3-adic multiples of three `r,s`, consider the three equations
\[
 W_K(B)=rW_Q(C),\quad
 W_{K-1}(B)=sW_{Q-1}(C),\quad
 W_1(C)=W_3(B).
\]
For the half-size exception the reciprocal sum on the exceptional side is a unit, so the actual first two ratios have exactly the displayed form.

Fix arbitrary low masks on both sides and a power `3^t`, with `t≥1`. Adjoin up to six exceptional marks so that their total residue populations are `(2,1) mod 3`, using at least one new mark of each sign. Adjoin up to five ordinary marks so their populations are `(0,0) mod 3`, with at least one new positive residue mark. The three equations now hold modulo three. Vary one new exceptional weight of each sign and one new positive ordinary weight, with the other weights fixed. The derivative of `W_d` in a single weight is `d W_{d+1}` on the remaining marks. In these three variable columns the Jacobian of the displayed system modulo three is
\[
 \begin{pmatrix}2&2&0\\1&2&0\\0&0&2\end{pmatrix}.
\]
For the second row, removing an exceptional positive or negative weight leaves a sum zero or two modulo three. For the third row the ordinary sum after removing a positive weight is minus one. The determinant is nonzero. Given a solution modulo `3^i`, its three next digits satisfy a uniquely solvable linear system over the field of three elements. Iteration proves a lift to the required modulus. Since two generates the units modulo `3^t`, every selected weight is a power of two modulo that modulus. Increasing each exponent by multiples of `2·3^(t−1)` makes all the new exponents distinct and larger than any prescribed cutoff. The initial masks do not change. The solutions may depend on the modulus.

The [ordinary Node replay](verify-exceptional-majority.cjs) checks both factorial intervals, all reduced population branches in its stated range, and the three-equation digit lift by enumerating all 27 digit triples at each step. It converts every lifted weight back into a distinct high binary exponent and rechecks all three equations. The [exact receipt](exceptional-majority-check.json) records 216 lifts, 540 successive digit steps, and 1,728 realized high marks.
