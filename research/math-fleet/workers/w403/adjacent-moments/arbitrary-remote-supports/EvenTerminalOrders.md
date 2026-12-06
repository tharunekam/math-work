# A binary density obstruction for every even larger terminal order

Let `K=2^A` and `Q>K` be the smaller and larger moving terminal orders in a positive affine family for @kamijyojapan's adjacent-support problem. These orders are `k+1` and `j+3`, in either orientation. Earlier endpoint and moving-count bounds give `A≥4`. Uniformly in all moving cardinalities, fixed masks and velocities, an explicit density **85/128 of the even positive integers Q** is impossible. For each fixed `A`, the fraction of even integers passing the test is exactly `1/3+2/(3·4^A)`. The test is necessary; its surviving integers need not occur in a collision.

Every terminal gap `Q−K=2^t≥4` is impossible except `Q=2K`. In that remaining case the fixed masks must both have least exponent exactly 1. These theorems address unbounded gaps and do not assert either signed residual of the registered problem.

## The necessary factorial residue

Put `F(n)=oddpart(n!)`. After removal of dyadic powers from the top polynomial coefficient and comparison of their valuations, the exact odd identity is
\[
 W_K(D)=\frac{F(Q-1)}{F(K-1)} W_Q(E),
\]
where `D,E` are the fixed bases on the smaller and larger sides. Every fixed weight is even. For `d≥1`, every nonconstant term in `W_d` is divisible by `2d`. If `Q` is even and `s=ν₂(Q)`, it follows that
\[
 F(Q-1)\equiv F(K-1)\pmod{2^{1+\min(A,s)}}.
\]
Also `F(2K−1)/F(K−1)=(2K−1)!! ≡1 mod 2K`: multiply all units modulo `2K`, pair inverse elements and observe that the four self-inverse elements have product one when `A≥2`. Thus `F(2^A−1) mod 2^(a+1)` is the same for every `A≥a≥2`. The analogous residue modulo four is always three.

## The explicit run test and the power-of-two gaps

Write `Q=2^s(2v+1)`. Let `ρ(v)` count maximal runs of ones in the binary expansion, with `ρ(0)=0`. Already modulo four, `ρ(v)` must be odd if `s=1` and even if `s≥2`. To see this, decompose the factorial into odd layers. Each layer contributes the sign `(−1)^floor((m+1)/4)` for `m=floor(n/2^i)`. The total sign exponent modulo two equals the number of ones of `n` above positions 0 and 1, plus the number of adjacent pairs of ones in `n`. For `n=Q−1`, the low `s` ones, one separating zero, and upper word `v` give exponent `ρ(v)` for `s=1`, and `1+ρ(v)` for `s≥2`. Equating to the sign of `F(K−1)≡3 mod 4` proves the assertion.

For `Q=2^A+2^t`, `A≠t`, `A,t≥2`, the upper word has exactly one run, violating this test. For `Q=2K`, the factorial ratio is `(2K−1)!!` with `ν₂((2K−1)!!−1)=A+1`. In fact `D_n=(2^n−1)!!` has `ν₂(D_n−1)=n` for every `n≥3`. Start from `D₃=105`. The quotient `D_(n+1)/D_n²` is the product of `1+2^n/i` over positive odd `i<2^n`. Its first-order sum vanishes modulo `2^(n+2)` since the odd inverse residues modulo four sum to zero. Higher terms also vanish at this modulus. Squaring `D_n` then gives the claimed next valuation. The integer constant equation forces the fixed masks to have the same least exponent: the lowest occupied weight occurs with an odd coefficient in either moment. Both cannot be empty because the ratio exceeds one. For fixed minimum exponent `h`, the unique least singleton term gives exact orders `A+h` in `W_K(D)-1` and `A+1+h` on the larger side before multiplying by the odd ratio. Comparing the odd identity gives `h=1`.

## Equidistribution with fixed low bits

For every `r≥3` the odd part `F(n)` is asymptotically uniform on all units modulo `2^r`, even when any finite block of low binary digits of `n` is prescribed. Write `J(n)` for the product of the odd positive integers at most `n` modulo `2^r`. The complete unit product is one, so `J` is periodic with period `2^r`. The identity `F(n)=∏_{i≥0} J(floor(n/2^i))` expresses the residue as a product of functions of consecutive windows of `r` bits.

In a block of `2r` free upper bits consider the three patterns of zero guards of length `r−1` on both ends enclosing the two-bit words `00,01,11`. All three yield identical crossing-window contributions. Their relative multipliers are `1,g,h`, where `g,h` are the contributions of one isolated bit and two adjacent isolated bits, away from the integer's low edge. Modulo eight the odd-prefix table for residues zero through seven is `1,1,1,3,3,7,7,1`, giving `g≡3` and `h≡7`. Consequently `g h≡5 mod 8` generates the entire subgroup of units congruent to one modulo four: successive squaring gives order `2^(r−2)`. The additional element `g≡3 mod 4` supplies the other coset.

For any nontrivial character `χ` of the finite unit group, `|1+χ(g)+χ(h)|/3<1`. Condition on which of disjoint freely chosen upper blocks give one of the three special patterns, retaining the actual pattern for every other block. Within each special block the three substitutions are independent and equiprobable. As the number of blocks grows, the character average therefore tends to zero exponentially, because each block is special with probability `3·2^(−2r)`. Orthogonality gives uniform distribution of the residues. Arbitrary initial intervals follow by partitioning into aligned binary intervals, first dropping a terminal part of arbitrarily small relative size; prescribed high bits in such intervals do not affect the block argument. Reduction from modulus eight supplies modulus four.

At fixed `s`, the proportion meeting the necessary congruence is thus `2^(−min(A,s))`. Among even integers the density of `ν₂(Q)=s` is `2^(−s)`. Summing over `s≥1` gives `1/3+2/(3·4^A)`, with the summable large-`s` tail also justifying the countable partition. For unknown `A≥4`, the common congruence up to `1+min(4,s)` admits exactly `43/128` of even integers, excluding the remaining `85/128`.

The [Node verifier](verify-even-terminal-orders.cjs) checks 327,670 direct stripped-factorial products, 65,536 exact binary run comparisons, 9,603 power-of-two pairs and every unit subgroup up to modulus 4,096. Independent integer frequency tables are included in the [replay receipt](even-terminal-orders-check.json). All density claims above are limiting natural densities established by the block proof.
