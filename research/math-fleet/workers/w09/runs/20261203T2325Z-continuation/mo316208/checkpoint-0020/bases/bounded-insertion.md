# A limit on bounded blocks of equal-difference insertions

Start with a permutation of `1,…,n₀`. Fix a positive integer `L`. A stage extends an initial interval `1,…,n` to `1,…,n+k` for some `1 ≤ k ≤ L`. Partition the new labels into pairs. For each pair choose a distinct edge of the path as it stood at the start of the stage. Label the old endpoints `a<b` and the fresh labels `c<d`. Require

```text
b² − a² = d² − c².
```

Replace the undirected old edge by the path `a,c,d,b`, traversed in either direction as the original permutation requires. Adjacent chosen edges may have a common endpoint. This operation preserves the rational edge sum because the first and third inserted terms cancel, and the middle term equals the removed term.

**Proposition.** Every construction of this form from a fixed finite initial permutation has bounded final height. This holds for every choice of the gap lengths, multiplicative factorization, and selection of the old edges.

**Proof.** Give every edge its own identity when it is created. Write `g=d−c` and `h=b−a`. The identity `h(a+b)=g(c+d)` and the strict inequality `a+b<c+d` give `h>g`. The new inner edge `(c,d)` has gap `g≤L`. Whenever an inserted inner edge later serves as the old edge for another insertion, the positive integer gap strictly decreases.

The other two edges created by an insertion have equal absolute square differences, since `c²−a²=d²−b²`. To bound their common difference from below, observe

```text
a < (a+b)/2 = (g/h)(c+d)/2 ≤ (L/(L+1))(n+L).
```

Thus `c−a ≥ (n−L²)/(L+1)`. For `n≥2L²`, this gives `c²−a² ≥ n²/(2(L+1))`. Fix a final height `N`. Every old edge consumed by that height has square difference `g(c+d)≤2LN`, because its paired fresh labels are at most `N`. A cross edge born at a stage starting at `n≥2L²` that is ever consumed by height `N` therefore satisfies `n≤2√(L(L+1)N)`.

Put `T=max(2L²,2√(L(L+1)N))`. All usable cross edges were born in stages starting at most at `T`. Those stages end by height `T+L`. Each fresh pair creates two cross edges, so together they create at most `T+L` cross edges.

Partition all insertions into chains. The first insertion of a chain consumes an initial edge or a cross edge. Continue a chain whenever its just-created inner edge is consumed. Each insertion has at most one such successor, and tracing backward reaches a unique starting edge. Within a chain the positive fresh gaps strictly decrease from a value at most `L`, so the chain contains at most `L` insertions. An edge can be consumed only once. There are at most `n₀−1+T+L` eligible starting edges and therefore

```text
(N−n₀)/2 ≤ L (n₀−1+L+T).
```

The left side grows linearly with `N`. For fixed `n₀,L`, the right side grows at most as a constant plus a constant times `√N`. This provides the claimed finite bound. ∎

The proposition applies to the elementary insertion identity above with a uniform bound on contiguous fresh blocks. It leaves open insertions on growing blocks, other rewrites, and the original existence conjecture. It is a mathematical proof written for this investigation. No Lean verification of this proposition is claimed.

## Stronger statement for arbitrarily large blocks

The same obstruction applies with no bound on the number of fresh labels in a stage. Assume only that both fresh labels exceed both endpoints of the edge being replaced, that the labels are fresh positive integers, and that every paired gap is at most G. At final height N assume the construction has filled the whole initial interval.

With the preceding notation, a < (g/h)(c+d)/2 ≤ G(c+G/2)/(G+1). Consequently c−a ≥ (c−G²/2)/(G+1). If c≥G², each cross edge born from this pair has square difference at least c²/[2(G+1)]. To be used again before height N this difference must be at most 2GN. Therefore the smaller fresh label of any pair whose cross edge is subsequently consumed is at most T=max(G²,2√(G(G+1)N)).

The smaller fresh labels are distinct positive integers. At most 2T cross edges can start chains by height N. Every chain has at most G insertions as before, giving

`(N−n₀)/2 ≤ G(n₀−1+2T).`

For fixed n₀ this also forces the maximum gap G attained by height N to be Ω(N^(1/4)). Indeed 2√(G(G+1)N)≤2√2 G√N. If G²≥√N the conclusion is immediate. Otherwise G²<√N, so the right side is at most G(n₀−1)+4√2 G²√N. This quantitative bound applies even when a whole dyadic or larger interval is added in a single stage. It gives a necessary unbounded-growth condition and does not settle the conjecture.
