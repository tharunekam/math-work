# Uniform ordered representation counts in the prime-field plane

Let `r_A(z)` count ordered pairs in `A × A` with sum `z`. For every sufficiently large odd prime `p` and every integer `2 ≤ L ≤ p^(1/12)`, there is a set `A ⊂ F_p²` with

    max_z |r_A(z) − L²| = O(L^(3/2) + L² p^(−1/4) + 1).

The constants are absolute. The origin is included in the maximum. The construction uses translates of an interval of slopes, then adds a small number of points to correct the origin. This is a finite-group statement.

The family of parabolas, the translated slope interval and the quartic character-sum estimate are due to Cilleruelo, Ruzsa and Vinuesa, *Generalized Sidon sets*, Theorem 3.1 and its proof; their Theorem 4.1 also uses the padded cyclic embedding. Their stated conclusions are upper bounds for generalized Sidon sets. Here we keep both bounds and explicitly correct the origin to obtain a two-sided estimate on every row. [Cilleruelo, Ruzsa and Vinuesa, §§3–4](https://arxiv.org/abs/0909.5024)

## A translate with small signed sums

Extend the quadratic character `χ` by `χ(0)=0`. For `b ∈ F_p` and `h=2,…,2L`, write

    W_h(b) = Σ_{1≤i,j≤L, i+j=h} χ(b+i)χ(b+j).

In `W_h(b)²`, at most `2L` terms use identical unordered index pairs. Each contributes at most `1` after averaging over `b`. All other terms use two distinct unordered pairs of the same integer sum. These pairs are disjoint: one common index forces the other index to agree. At most one pair may be diagonal. The resulting monic quartic `(X+i)(X+j)(X+k)(X+l)` has a root of odd multiplicity, even when a pair is diagonal. Distinct integer indices in `[1,L]` remain distinct modulo `p`.

The complete multiplicative character bound gives absolute average at most `3/√p` for each such quartic: the quadratic character has order two, the quartic is not a square, and it has at most four distinct roots. See Rudolf Lidl and Harald Niederreiter, *Finite Fields*, 2nd ed., Theorem 5.41. The same theorem is stated as Lemma 2.1 in [Kim, Yip and Yoo, Explicit constructions of Diophantine tuples over finite fields](https://doi.org/10.1007/s11139-024-00888-5).

Consequently `E_b W_h(b)² ≤ 2L + 3L²/√p`. By Cauchy–Schwarz and summation,

    E_b Σ_h |W_h(b)| ≤ (2L−1) √(2L + 3L²/√p).

Exclude `b` for which some `b+i=0` or some `2b+h=0`; as `p` is odd, this excludes at most `3L−1` translates. The conditional expectation on the remaining translates is at most twice the displayed bound for large `p`. Choose a remaining `b` attaining at most that conditional expectation, and put `T=b+[1,L]`. In particular `0∉T` and `0∉T+T`.

## Quadratic graphs

For `t∈T`, take `P_t={(x,x²/t):x∈F_p}` and `A₀=⋃ P_t`. For fixed `t,w`, the count of ordered pairs from `P_t × P_w` summing to `z=(s,y)` is the number of roots of

    ((t+w)x−t s)² = tw(t+w)(y−s²/(t+w)).

The coefficient `t+w` is nonzero. The root count is `1+χ(t)χ(w)χ(t+w)χ(y−s²/(t+w))`, including the zero-discriminant case. Grouping the signed terms for `t=b+i`, `w=b+j` by `h=i+j` bounds the total error for the multiset union by `Σ_h |W_h(b)|`, uniformly in `(s,y)`. The graphs meet only at the origin, which has multiplicity `L` in the multiset and multiplicity one in `A₀`. For each nonzero `z`, passing to `A₀` loses `2(L−1)` precisely when `z∈A₀`, and loses zero otherwise. Hence the asserted bound already holds on every nonzero row. Also `A₀∩(−A₀)={0}`, since two graph points summing to zero would require `t+w=0` or `x=0`. Thus `r_{A₀}(0)=1`.

We need a bound on differences as well. For `z=(s,y)≠0`, the equation `(x,x²/t)−(x−s,(x−s)²/w)=z` is quadratic when `t≠w` and has at most two solutions. For `t=w` and `s≠0` it is linear with nonzero coefficient. For `t=w` and `s=0`, it has no solution because `y≠0`. This gives at most `2L²` ordered differences in every nonzero row. Ordered sum counts in `A₀` are also at most `2L²` on every row by the quadratic root bound.

## Correcting the origin

Choose a subset `R` of `A₀\{0}` of size `M=⌊(L²−1)/2⌋` by the following greedy rule. This ambient set has `Q=L(p−1)` elements. Maintain that every nonzero `z` belongs to at most two translates `A₀−r` for `r∈R`, and that unordered pairs of distinct points of `R` have distinct sums. Both conditions hold at the start.

For `r'≠r''` already selected, `(A₀−r')∩(A₀−r'')` has at most `2L²` points by the difference bound at `r'−r''`. Thus at most `2L² M²` nonzero rows have already been hit twice. Each such `z` forbids at most `2L²` future choices `r∈A₀` with `r+z∈A₀`, again by the difference bound. To preserve distinct off-diagonal sums, forbid points `r=r_j+r_k−r_i` with `r_i,r_j,r_k` already selected. This forbids at most `M³` points. Two different new off-diagonal pairs added in the same step cannot have the same sum by cancellation. Including already selected points, fewer than `M+4L⁴M²+M³=O(L⁸)` choices are forbidden. This is smaller than `Q` in the stated range for sufficiently large `p`. Taking the first remaining point in lexicographic order at each step produces the required `R`.

Now let `A=A₀∪(−R)`. This union is disjoint. In the zero row, precisely `2M` mixed pairs and no new–new pairs are added. Hence `|r_A(0)−L²|≤1`. At each nonzero `z`, the first greedy condition allows at most four ordered mixed pairs. Distinctness of the off-diagonal sums allows at most two ordered off-diagonal new–new pairs, and `2r=−z` has at most one solution because `p` is odd. Thus at most seven ordered pairs are added to any nonzero row. This proves the assertion. The translate `b` can likewise be selected by a finite scan.
