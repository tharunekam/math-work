# How many large gaps occur in a dyadic rank block?

Let `a_0<a_1<⋯` be a B₃ sequence of nonnegative integers, meaning that equality of two triple sums implies equality of the two unordered triples with repetitions. Suppose `a_i≤[d(i+1)]³` for a positive integer `d`. An eventual cap of this shape implies the stated cap after enlarging `d` to cover the finite prefix. Put

```
B_v(K) = #{i : 2^v ≤ i < 2^(v+1), a_(i+1)−a_i > K(i+1)²}.
```

For each nonnegative integer `K` and every integer `J≥4`,

```
Σ_(v=J)^(2J) 1/(B_v(K)+1) ≤ C d(K+1)
```

with an absolute constant `C`. The calculation below permits `C=262144`. In particular the number of blocks in this range with at most `p` exceptional gaps is at most `C d(K+1)(p+1)`. For any fixed positive proportion `η`, at least a proportion `1−η` of these exponents have `B_v(K)+1 ≥ η(J+1)/(C d(K+1))`. This is a count of separate large gaps. Positive logarithmically averaged mass in the large gaps alone permits that mass to concentrate in a bounded number of gaps per block.

## Signed tickets from all smooth stretches

Consider consecutive exponents `v=s,…,u`, where `s≥J` and `u−s≤⌈J/4⌉`. Set `m=2^v`, `X=2^(2u)`, and `r=2^(2(u−v))`, so that `m²r=X` exactly. Remove the `B_v(K)` bad gap indices from the block `[m,2m)`. The remaining consecutive stretches have lengths `ℓ` with total `m−B_v(K)`. In a stretch starting at rank `b`, every step from `b` through `b+ℓ−1` is at most `4Km²`.

Use every stretch with `ℓ≥32r+256d+32`. Set `t=⌊ℓ/16⌋` and `e=⌊t/(4d)⌋`. Then `t≥ℓ/32`, `t≥r`, `t≥8d`, and `e≥t/(8d)≥1`. Use every anchor rank `i∈[e,2e)` and every middle rank `j∈[b,b+t)`. They satisfy `i<j`, `0<a_i≤t³`. Indeed `i+1≤2e≤t/(2d)`, while `t≤m/16`.

The interval from rank `b+t` through rank `b+10t` has value span at least `9t³`. To see this, translate its values by their minimum and take triples with one member in each of three disjoint consecutive groups of `3t` ranks. Their `27t³` distinct sums lie between zero and three times the value span. Thus the first rank `c` with `a_c≥a_i+a_j` satisfies `j<c≤b+10t`.

For every `0≤q<r` issue the signed value `a_i+a_j−a_(c+q)`. All intervening gaps from `c−1` through `c+q−1` belong to this same smooth stretch. The signed value is in `[−4K m²r,0]=[−4KX,0]`. These values are pairwise distinct over all the stretches of all the chosen exponents. For an equality `a_i+a_j−a_k=a_I+a_J−a_H`, the B₃ property gives equal multisets `{i,j,H}={I,J,k}`. Since `k>j>i`, the occurrence of `k` on the left forces `k=H`; cancellation and increasing order give `i=I`, `j=J`. The middle rank `j` identifies both its dyadic block and its smooth stretch. For fixed `i,j`, the first crossing rank is unique, so the offset agrees.

The stretch contributes `etr≥ℓ²r/(8192d)` distinct values. The shared integer interval has at most `4KX+1` elements. Hence

```
Σ_v Σ_used_stretches (ℓ/m)² ≤ 8192d(4K+1).
```

## Short stretches and the count of exceptional gaps

At one scale the unused stretches contribute at most `(32r+256d+32)/m` to the sum of squared normalized lengths, since their total length is at most `m`. Geometric summation gives

```
Σ_(v=s)^u r/m ≤ (8/7) 2^(2u−3s),    Σ_(v=s)^u 1/m ≤ 2^(1−s).
```

Here `2u−3s≤−J/2+2`, so these errors total `O(d+1)` uniformly. Partition the exponents from `J` to `2J` into at most five intervals of width at most `⌈J/4⌉` and sum. The result is `Σ_v Σ_stretches(ℓ/m)² ≪ d(K+1)`.

An explicit bound uses just two pieces, `J≤v≤⌊3J/2⌋` and `⌊3J/2⌋<v≤2J`. Both have `2u≤3s`, hence `r_s≤2^s`. Within each piece `Σ r/m≤2` and `Σ 1/m≤2`. The contribution of short stretches is at most `512d+128`. The contribution of long stretches is at most `8192d(4K+1)`.

There are at most `B+1` smooth stretches when `B=B_v(K)`. For `B≤m/2`, Cauchy–Schwarz gives `Σ(ℓ/m)² ≥ (1−B/m)²/(B+1) ≥ 1/[4(B+1)]`. For `B>m/2`, use `1/(B+1)≤2/m`. These inequalities prove the stated bound, with each piece contributing at most `32768d(4K+1)+2048d+516`. Twice this number is at most `262144d(K+1)` for all `d≥1` and `K≥0`.

Choosing `p` fixed also gives `O_(d,K,p)(log(2+V))` exceptional exponents through `V` by dividing the exponent interval into dyadic pieces. Thus `B_v(K)→∞` in density for each fixed `K`. An ordinary-integer sequence need not converge outside a single fixed exceptional set by this calculation alone, although a density-one subsequence follows by a diagonal selection.

## Verification status

The complete pinned-kernel theorem `Erdos41.ManyExceptionalGaps.count` and the ceiling-rounded inverse-sum theorem `Erdos41.StretchDyadic.inverse_window` passed at `ae5cd542cccc141840c98b6997b4a2a631c4ea95`. The latter includes the exact denial of cheap long smooth stretches on either exponent piece. The terminal `#print axioms` audits list only `propext`, `Classical.choice`, and `Quot.sound`. The proof source uses `badCount` applied to the decidable test `K(j+1)²<a_(j+1)−a_j` on the consecutive indices of each dyadic block. The limiting density statements in this note follow from the checked finite count.
