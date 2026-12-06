# Short signed relations forced by a failed matching

Take integers `n ≥ 1` and `t ≥ 5`. Suppose a translation of a window of `2nt` integer slots has a Hall-deficient set `V ⊆ {1,…,n}` of size `s`. Thus fewer than `s` distinct slots are divisible by at least one direction in `V`. Define

$$h=\lceil t/2\rceil,\qquad r=\min\{j\ge1:(h-1)^j\ge s/t\}.$$

Then `V` contains **strictly more than `s/(4r)` pairwise disjoint sets of directions**, each supporting a signed relation of length between `3` and `2r`. Every coefficient is `+1` or `−1`. Each relation comes from consecutive multiples inside the same block of `2n` slots. In particular, the congruences below must hold simultaneously across the entire collection.

## Counting the cycles

Split the long window into `t` disjoint consecutive blocks of `2n` integer slots. Count the occupied slots block by block. Their total is less than `s`, so some block has `u < s/t` occupied slots. For each `d ∈ V`, take any two consecutive multiples of `d` in that block. There are at least two since `d ≤ n`. Draw an edge between the two selected integers and label it by `d`. The resulting undirected graph has `s` edges on at most `u` vertices. It is simple because the absolute difference of the endpoints determines the positive label, and each label was used once.

Retain any subset of at least `s/2` edges. Delete vertices of degree below `h` as long as possible. If all vertices were deleted, the starting graph would have at most `(h−1)u` edges. This is less than `s/2` because `h−1 < t/2` and `u < s/t`. A nonempty subgraph with minimum degree at least `h` therefore survives.

Such a graph contains a simple cycle of length at most `2r`. Otherwise, the nonbacktracking paths of length `r` from one vertex have distinct endpoints. Each such path is simple, and two different paths to the same endpoint would create a cycle of length at most `2r`. There are at least `h(h−1)^(r−1) > (h−1)^r ≥ s/t` paths, more than the entire block has vertices.

Delete the edges of one such cycle, retaining all other edges, and repeat while at least `s/2` edges remain. Once the procedure stops it has deleted more than `s/2` edges, at most `2r` per cycle. Thus its number of cycles is greater than `s/(4r)`. Different cycles use different row labels, although they may share an integer vertex. Traversing any one cycle gives a signed sum of its row labels equal to zero.

If `t ≥ n^ε`, `ε > 0` and `n^ε ≥ 16`, then `h−1 ≥ t/4 ≥ n^(ε/2)`. Since `s ≤ n`, we can take `r ≤ ⌈2/ε⌉`. Every failed matching at that width therefore forces more than `s/(4⌈2/ε⌉)` row-disjoint signed relations of length at most `2⌈2/ε⌉`.

## The congruence constraints

For one cycle, write its successive row labels as `d₁,…,dℓ`, its traversal signs as `e₁,…,eℓ`, and its partial sums as `P₀=0` and `Pᵢ=Pᵢ₋₁+eᵢdᵢ`. The vertices along the cycle are `x+Pᵢ` for one integer `x`. A simple cycle satisfies all of the following conditions.

- `Pℓ=0` and `P₀,…,Pℓ₋₁` are distinct.
- The span `max Pᵢ − min Pᵢ` is at most `2n−1`.
- For every `i`, the integer `dᵢ` divides `x+Pᵢ₋₁`. By the generalized Chinese remainder theorem, such an `x` exists exactly when `gcd(dᵢ,dⱼ)` divides `Pᵢ₋₁−Pⱼ₋₁` for all `i,j`.

There is a stronger joint condition. Index the cycles by `c` and give each its own partial sums `P(c,i)`. There is one integer anchor `b_c` per cycle with

$$1-\min_i P(c,i)\ \le b_c\le\ 2n-\max_i P(c,i).$$

For every pair of edges `(c,i)` and `(c′,j)`, including edges from different cycles,

$$\gcd(d_{c,i},d_{c',j})\mid b_c+P(c,i-1)-b_{c'}-P(c',j-1).$$

Indeed, all the left endpoint offsets are measured in the same block `[A+1,A+2n]`, so `A ≡ −b_c−P(c,i−1) (mod d(c,i))` for all edges. Conversely, these pairwise congruences and anchor bounds are sufficient to realize the listed cycles by consecutive multiples in one translate. Solve the simultaneous system for `A` by generalized CRT and add a multiple of its period to make `A` nonnegative. These conditions characterize placement of the cycles. Hall deficiency additionally constrains the union of all hits of all the selected directions.

## Directions from a short interval

If all the rows under consideration lie in `[N,N+Δ]` and `2rΔ<N`, then every extracted relation is balanced. Write `dᵢ=N+aᵢ` with `0≤aᵢ≤Δ`. The relation gives `N∑eᵢ=−∑eᵢaᵢ`, whose right-hand side has absolute value at most `2rΔ<N`. Hence `∑eᵢ=0` and `∑eᵢaᵢ=0`. Each cycle consequently exhibits two disjoint, equally large subsets of the offsets with equal sum.

A direction family has distinct divisible representatives in every `2nt`-slot window if every subset of size `s` supports at most `s/(4r)` disjoint jointly placeable relations of the stated lengths. This follows from the packing result and Hall's theorem. Applying it to all the rows `1,…,n` would require a new estimate on those jointly placeable families.
