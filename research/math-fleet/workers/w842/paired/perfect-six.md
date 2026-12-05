# Erickson palettes from a one-factorization of K6

The 105 target palette sizes are listed in `perfect-six-witnesses.json`. The construction and finite witnesses give, on paper, a coloring with exactly `c` colors and no infinite induced `m`-color subgraph for every listed target $m$ and every integer $c>m$. This includes every $c>71$ for $m=71$ and every $c>98$ for $m=98$. The standalone Lean arithmetic source awaits a native Lean check. The graph argument below is a paper proof. The finite witnesses have been checked by executable enumeration.

## One-factorized blocks

Label five vertices by residues modulo 5 and one vertex by infinity. Give the edge joining distinct residues $u,v$ the color $u+v$ modulo 5, and give the edge from infinity to $u$ the color $2u$. Each of the five colors is a perfect matching. Any four vertices have exactly one repeated color. The complementary pair belongs to a unique matching, whose other two edges cover the four selected vertices. Conversely, every matching with two edges on the selected vertices must contain the complementary pair. Any five selected vertices still see all five colors, as do all six. Up to three selected vertices have all edge colors distinct. Thus, relative to the complete rainbow coloring, the losses at sizes 0 through 6 are $0,0,0,0,1,5,10$.

Give different blocks disjoint color sets and give each edge joining two blocks its own fresh color. Singletons are allowed. Write $T(n)=n(n-1)/2$. An induced $n$-vertex subset then has a number $k$ of colors satisfying

```
  k+a+5b+10e=T(n),   4a+5b+6e ≤ n.
```

Here $a,b,e$ count blocks in which the subset selects four, five and six vertices respectively. Conversely, form the indicated blocks at sizes 4, 5 and 6 by restricting the one-factorization, and add singletons to realize every feasible layout.

## Exact arithmetic and tail shifts

For $k≥667$, bracket $k+r=T(n)$ with $0≤ r<n$. Then $n≥38$. Write $r=10e+5b+a$ with $b≤1$ and $a≤4$. Five times the cost of the layout equals $3r+10b+17a$, which is at most $3r+78≤5n$. A finite exact enumeration through 666 leaves 59 gaps. The largest is 467. The replay also reads all 667 entries in the Lean positive witness table and tests 122,661 negative parameter combinations.

Use an infinite tail with one baseline color. If $h=1$, all edges touching the tail have that color. If $h=2$, all anchor-to-tail edges have a second shared color. Any infinite subset meets the tail infinitely often. A subset meeting the anchors realizes $h$ colors in addition to its induced anchor palette. A subset contained in the tail realizes one color. Thus any shift $h ∈ {1,2}$ with $m-h$ a gap and $c-h$ realized produces a witness. The shifted gap set has 105 elements. If a target $m<c$ has neither usable shift, then `c` belongs to this same finite target set. Direct enumeration gives 2,577 such pairs, including 2,566 with $c>10$.

For $m=71$ the five exceptional full palette sizes are 84, 98, 108, 193 and 214. For $m=98$ they are 108, 193 and 214. All eight have two-class witnesses.

## Independent finite replay

Run `node replay-perfect-six.mjs` from this directory with a recent Node.js. It verifies the SHA-256 of both inputs, enumerates all 64 induced subsets of the colored K6, recomputes the finite layout and exception lists, and constructs the edge-color tokens used by each witness. No third-party packages are required.

Each row of the JSON is `[c,m,mode,a,b]` or `[c,m,mode,a,b,d]`. The nonnegative class sizes $a,b,d$ count finite classes accompanying an infinite tail. The baseline is always present. The base-three digits of the mode (least significant first) give the internal and tail-edge modes of each class, then the between-class modes in lexicographic class-pair order. Digit 0 uses the baseline. Digit 1 gives the active role one private color. Digit 2 gives every internal or between-class edge a private color. For a tail role digit 2 gives each finite endpoint a private color. All private colors from distinct roles are disjoint. By symmetry, choosing the first $x_i$ members of each class covers every induced palette size. For each private color, the replayer records its first possible tuple of prefix sizes, then computes all cardinalities by taking a prefix sum along each axis.

The replay checks 2,503 two-class and 74 three-class witnesses, 721 distinct colored templates and 112,227 tuples of selected class sizes. Its full-color total over the distinct templates is 102,834, counting the baseline once per template. A second search independently found and replayed all 74 three-class cases. The homogeneous witness scheme follows @ordinarybob's public discussion of Erickson's conjecture. The K6 one-factorization is classical.

## Input identities

- `PerfectSix.lean` has SHA-256 `beab272c8feea9f3a6a3f33bbe9e8936fe640f5466a86e75235c92be9fa16596`.
- `perfect-six-witnesses.json` has SHA-256 `e41ca8b17e0fec851c7e628b93ed9267a9d183588973b93c3226bb756d37813c`.
