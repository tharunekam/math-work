# Reverse decimal digits on centered lines of A087597

Let `T(n)=n(n+1)/2`, and let `D(m)` be the integer obtained by writing the absolute differences of consecutive decimal digits of `m`, from left to right. Fix coprime odd integers `0<u<v`, and let `Cᵤ,ᵥ(N)` count index pairs with `1≤n≤N`, `D(T(n))=T(j)` and `v(2j+1)=u(2n+1)`. Each `n` determines at most one `j`.

1. If `5|v`, the entire centered line has finitely many solutions. There is no bound on `v` in this result. It follows from deterministic reverse digit reconstruction and Siegel's theorem. This argument does not provide the finite list for an arbitrary input ratio.
2. If `5∤v`, then `Cᵤ,ᵥ(N) = Oᵤ,ᵥ(N^log₁₀(41/21))`; the exponent is about 0.290565. Specific lines admit smaller exponents certified by their exact finite graphs.
3. On the union of all reduced positive odd slopes with `v≤100`, the count is `O(N^log₁₀(1.080744))`, with exponent about 0.033723. This uses W109's completed classifications for 994 lines and the nine new graph bounds below. Whether any of the remaining lines contains infinitely many pairs remains open.

## Why a denominator divisible by five forces one previous digit

Put `P=u²`, `Q=v²`, and for a positive decimal prefix `x` put `K(x)=Q D(x)−Px`. On a solution, `8K(T(n))=P−Q`. If the prefix `x` ends in `b` and we append digit `a`, then

```
K(10x+a) + P a = 10 K(x) + Q |a−b|.
```

Assume `5|v`. Then `Q≡25 (mod 50)` and `K(x)≡−Pb (mod 5)` because `5|Q` and `x≡b (mod 5)`. Also `|a−b|≡a+b (mod 2)`. Combining these three facts gives

```
K(10x+a) + Pa − 25a ≡ 5(5−2P)b  (mod 50).
```

`5−2P` is odd and prime to five. The residue on the left determines `b` modulo 10, and `0≤b≤9` determines it uniquely. Once `b` is known, the transition equality determines `K(x)` exactly. This uniqueness holds for every physical prefix. `CenteredReverse.lean` proves it over arbitrary prefix integers, including the two permitted residue classes of `u²` modulo five.

The W109 forward graph has vertices `(last digit,K)` with `−Q≤K≤P`. Every accepted word stays inside it. Indeed `K>P` implies the next carry is at least `10K−9P>P`, and `K<−Q` implies it is at most `10K+9Q<−Q`. The terminal carry `(P−Q)/8` lies between the two bounds. The initial vertex of a one-digit prefix `b` has `K=−Pb`. Keep the subgraph reachable from these positive initial digits and leading to a terminal vertex. Each vertex has at most one predecessor by the calculation above.

In particular there are at most ten possible input words **per length** on the given line before imposing triangularity. Fix a terminal digit and its terminal carry, and trace the unique predecessor orbit. The orbit stops or eventually runs around a cycle. A valid word starts where this reverse trace reaches an initial state. Before the cycle there are finitely many such lengths. On the cycle, split by phase and by initial state. Reversing the trace gives each infinite family the shape `U Vᵏ W` with `U` nonempty and starting with a nonzero digit, `V` nonempty, `W` possibly empty, and `k≥0`. The affine coefficients associated to the words in such a family have the form

```
m(k) = A qᵏ+B,     q=10^length(V),  A>0,
A=(value(U)+value(V)/(q−1)) 10^length(W),
B=value(W)−10^length(W) value(V)/(q−1).
```

Both denominators divide the odd integer `d=q−1`. If `m(k)=T(n)`, then

```
Y² = c qᵏ+e,   Y=d(2n+1),    c=8d² A>0,   e=d²(8B+1)≠0.
```

Here `c,e` are integers. The nonvanishing follows because `d(8B+1)=8(dB)+d` is odd. For each `k=3h+r`, put `L=c qʳ`, `X=L qʰ`, `Z=LY`. This gives the integral points `Z²=X³+L²e` on a nonsingular elliptic curve. Siegel's theorem gives only finitely many such integral points. Increasing `h` gives different `X`. The number of templates and phases is finite, establishing the first result. This last use of Siegel is a paper proof. A reference is J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Chapter IX, §3, [DOI](https://doi.org/10.1007/978-0-387-09494-6_IX).

## A prefix count for every other centered line

Assume `5∤v`. Then `Q` is a unit modulo ten, so a current vertex `(a,K')` determines the distance `δ=|a−b|` by `δ≡Q⁻¹(K'+Pa) (mod 10)` and `0≤δ≤9`. The only possible previous digits are `a−δ` and `a+δ` inside the decimal alphabet, counting distinct digits once. Both have the same previous carry `(K'+Pa−Qδ)/10`.

Give digits 0 through 9 the positive integer weights `(11,15,18,20,21,21,20,18,15,11)`. For every `a,δ`, the sum of weights of these distinct previous digits is at most `(41/21)` times the weight of `a`. This is a finite integer calculation over 100 pairs, reproduced in `check_bounds.py`. Thus for any terminal state the number of backwards walks of length `h` is at most `(21/11)(41/21)^h`. Summing over all finite states bounds the number of input prefixes of length `h` that occur in an accepted word by `Oᵤ,ᵥ((41/21)^h)`.

To pass from words to triangular indices, fix a decade `10ʰ≤n<10^(h+1)` with `h≥1`. The digit length `L` of `T(n)` is one of `2h`, `2h+1`, `2h+2`. For each `L` and each leading `h`-digit input prefix, `T(n)` lies in a single interval of length `10^(L−h)≤10^(h+2)`. Consecutive triangular numbers in this range are spaced at least `10ʰ` apart. At most 101 indices fit per prefix and length. Summing the resulting geometric bounds over decades proves the second result.

## Quantitative bounds on the nine remaining lines

For the finite graph trimmed to valid starts and accepting ends, let `B` be the reverse adjacency matrix with rows indexed by current states. Then `(B^k 1)ₛ` counts length-`k` backward walks starting from state `s`. If the largest such count at `k=1024` is `M≤λ¹⁰²⁴`, submultiplicativity of the maximum row sum gives `||B^h||∞≤Cλʰ` for all `h`, with finite `C` accounting for the remainder. The prefix argument gives `Cᵤ,ᵥ(N)=Oᵤ,ᵥ(N^log₁₀λ)`. The following bounds use the least multiple of `1/10000` covering `M^(1/1024)`. They do not claim the optimal spectral radii.

| Centered ratio | Vertices | Edges | Certified λ | log₁₀λ (approx.) |
|---|---:|---:|---:|---:|
| 3/11 | 209 | 228 | 1.0825 | 0.0344279 |
| 5/19 | 88 | 92 | 1.0440 | 0.0187005 |
| 9/19 | 265 | 280 | 1.0575 | 0.0242804 |
| 5/27 | 209 | 217 | 1.0394 | 0.0167827 |
| 1/49 | 190 | 192 | 1.0108 | 0.0046652 |
| 19/49 | 358 | 371 | 1.0393 | 0.0167409 |
| 9/67 | 567 | 578 | 1.0192 | 0.0082594 |
| 15/71 | 129 | 131 | 1.0179 | 0.0077051 |
| 15/77 | 447 | 459 | 1.0222 | 0.0095359 |

`check_bounds.py` constructs each graph backward, trims from initial states and counts reverse walks. `verify_bounds.py` starts from the positive initial digits, tests every forward digit by the original integer transition, trims toward acceptance and propagates counts along forward edges. The stored integer maxima and both scaled power inequalities are in `bounds.json`. To replay, run `python check_bounds.py` and `python verify_bounds.py` from this directory. The first writes its certificate to standard output and the second checks the stored one.

## Near-sharp growth rates of the nine digit languages

Each strongly connected component of the reverse graph is either a directed cycle, an acyclic singleton, or contains internal branching. The exact component decomposition finds one branching component in each of the nine graphs. For the adjacency matrix `A` of each branching component, `spectral.json` supplies integer vectors `v,w>0` and consecutive integers `l,h` satisfying strictly in every coordinate

```
10⁶ A v > l v,      10⁶ A w < h w.
```

Iteration and the positive eigenvector of an irreducible nonnegative matrix give `l/10⁶ < ρ(A) < h/10⁶`. Every other component has spectral radius zero or one. In block triangular order the whole graph has spectral radius `ρ(A)`. For every `λ>ρ(A)`, matrix powers are `O(λᵏ)` (Jordan form suffices), so the displayed upper endpoints replace the previous 1,024-step bounds. A path from an initial digit to the branching component, and then from it to an accepting state, exists by trimming. Long walks staying inside that component give distinct feasible digit prefixes and attain the same exponential rate as a limsup. Thus these intervals bracket the exponential prefix-cover rate; the number of actual triangular solutions may be substantially smaller.

| Centered ratio | Certified interval containing the graph spectral radius |
|---|---:|
| 3/11 | (1.080743, 1.080744) |
| 5/19 | (1.042985, 1.042986) |
| 9/19 | (1.056711, 1.056712) |
| 5/27 | (1.038242, 1.038243) |
| 1/49 | (1.010288, 1.010289) |
| 19/49 | (1.038266, 1.038267) |
| 9/67 | (1.017800, 1.017801) |
| 15/71 | (1.017381, 1.017382) |
| 15/77 | (1.020611, 1.020612) |

The largest upper bound is 1.080744. `verify_spectral.py` uses only the Python standard library to reconstruct the graph, find its components by a different algorithm, and verify every integer inequality. The optional `spectral.py` uses SciPy to propose vectors and checks them with integer arithmetic before writing them. Reproduce the stored certificate with `python verify_spectral.py`.
