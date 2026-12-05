# Universal direction-affine feasibility through sixteen points

Research only for Erdos161.erdos_161.parts.i. This extends W163's fifteen-point proof at 52ba14bbfe3da04edb46660dcb3e6b9a9d769683; use its notation UF(A), the earlier full-fiber descent, graph primitive, matching-circuit criterion, and the full-affine-space direction-constant primitive theorem. W60's endpoint classification remains prior work.

## Normalization on partial fibers

Let A be a compatible set of points in a finite binary vector space V, with a graph primitive g for its translation-invariant triangle signs. Suppose A contains one full coset of a subspace H. The signs on that full coset have a direction-constant primitive f(h), h in H minus zero (the full-space cocycle theorem). On every nonempty fiber A intersect (x+H), all triangle signs are therefore the coboundary of the same f on internal edges. The difference between g and that primitive on this complete graph is a vertex switch: choose a base vertex and use the zero triangle sums. This works also for one or two vertices. Perform the switches separately in each fiber. After this normalization every internal edge of direction h has label f(h).

Let d be outside H. Any two edges of direction d between the same pair of fibers have endpoints x,y and x+h,y+h for some h in H. If the edges differ, these four points form a full parallelogram in A. Its triangles all have the same direction and hence sign. Comparing the two triangles with a shared diagonal gives
  g(x,y)+g(x+h,y+h)=g(x,x+h)+g(y,y+h)=f(h)+f(h)=0.
Consequently the d-edge label is constant per unordered quotient-fiber pair, even when the fiber is only partially occupied.

For an affine dependency of matching edges of direction d, pass to V/(H+<d>). In this quotient, count each quotient pair with parity equal to the number of chosen d-edges between the pair. The parity vector has even weight and its matching representatives sum to zero. Thus it is a quotient matching affine dependency. If it is zero, the original edge-label sum is automatically zero after normalization. If every quotient matching has affinely independent representatives, every such sum vanishes, and g is direction-affine. In particular this holds whenever Q, the set of occupied H-cosets, has at most seven elements. If Q is Sidon, the same argument even gives a direction-constant primitive. The criterion holds in arbitrary ambient dimension and does not require the other fibers to be full.

## Sixteen points containing a 3-flat

Take H to be the direction of a full 3-flat contained in A and suppose |A|=16. There are only eight remaining points, so |Q|<=9. If |Q|<=7 the normalization lemma proves UF(A).

If |Q| is 8 or 9, outside the full fiber all occupied fibers are singleton except possibly one double fiber. A quotient matching has at most four pairs. Its only possible nonzero affine dependency is all four pairs, whose eight quotient points form a full affine 3-flat T. There is at most one such T in Q: distinct affine 3-flats meet in at most four points, so their union has at least twelve points.

For any actual d-matching affine dependency with nonzero quotient parity vector, all four quotient pairs are odd. Each pair has at most two actual d-edges (a double fiber can pair with the full fiber; all other pairs have a singleton endpoint). Hence exactly one edge in each pair is selected. The original dependency is a four-edge circuit and its support is an affine 3-flat F projecting bijectively onto T.

There can be at most one F: fix a linear splitting of V->V/H. Two such flats are graphs of affine sections over T; their difference is an affine map T->H. The graphs can differ only at the full fiber and possibly the double fiber, at most two points. A nonzero affine map on an affine 3-space has at least four nonzero values (compose with a linear functional nonzero on one value). Contradiction.

On this unique F (if it exists), every four-edge matching of any direction has the same label sum P, since a direction-constant primitive on F differs from g|F by a vertex switch, and four identical bits cancel. If P=1, switch all vertices of any one fiber indexed by a point of T; this flips the sum for every circuit projecting bijectively onto T, and preserves the normalized internal edges and every zero-quotient-parity sum. If P=0 do nothing. All affine matching dependencies now have zero sum, proving UF(A). This handles all 16-point sets containing a full affine 3-flat.

## Sixteen points with no 3-flat

If a direction u has eight matching edges, A is u-invariant, so earlier full-fiber descent to eight quotient points gives UF(A). Otherwise all matchings have <=7 edges, and there are no four-edge dependencies (their supports would be full 3-flats). The only possible minimal circuits have six edges. A given direction has at most one such circuit, because two distinct six-subsets of a matching of at most seven edges have a two-edge symmetric difference, which cannot be an affine dependency of distinct representatives.

Suppose there are two distinct directions u,v with at least six matching edges each. Let H=<u,v>, and let a,b,p,q,d,f count singleton, triple, u-pair, v-pair, diagonal-pair and full square cosets, as in FIFTEEN.md. Unmatched counts U,V are <=4, and
  U=a+b+2(q+d), V=a+b+2(p+d),
  16=a+3b+2(p+q+d)+4f.
There is at most one full square: two full parallel squares form a full 3-flat. From the displayed equations,
  16 <= 4f + 3(U+V)/2 <= 4+12=16.
Equality forces f=1, b=4, a=p=q=d=0, U=V=4. Thus A consists of a full square and four triple squares. Each of the two direction matchings has exactly six edges.

If the u-matching is an affine dependency, its representatives have sum zero modulo <u>. Project further modulo H. The full square contributes two equal quotient labels, hence zero, and the four triple squares contribute their distinct labels. They sum to zero, so these four quotient cosets form an affine 2-flat T.

In fact four triple squares over such a T always contain an affine 3-flat. Fix their four missing points m_1,...,m_4. Their sum t lies in H because the quotient labels sum to zero. Choose a nonzero h in H with t in <h> (take h=t if nonzero). In each triple square the unique complete h-pair is the coset of <h> opposite the one containing its missing point. Project to V/<h>. The four projected pairs have labels [m_i]+[k] for one fixed k in H outside <h>. Their sum is [t]+4[k]=0. Their four distinct labels therefore form an affine 2-flat. Its entire inverse image is a full affine 3-flat contained in A, a contradiction. The same argument holds for v.

It follows that if there are two or more directions with >=6 edges, no six-edge circuit can exist (pair any circuit direction with another near direction). If there is only one such direction there is at most one six-edge circuit. With zero circuits the matching criterion is immediate; with one circuit a single vertex switch makes its sum zero without affecting any other minimal circuit. This completes UF(A) for all sixteen-point sets.

## Consequence and boundary

Any counterexample to universal direction-affine feasibility must have at least seventeen vertices. The full-fiber normalization criterion is not restricted to sixteen points. The new obstruction for two large matchings uses the absence of a full affine 3-flat, not a numerical search assumption. For seventeen points the near-matching square occupancy inequalities no longer force equality, and the quotient over a 3-flat can have ten occupied fibers with additional multiplicities. The next step is to classify these new configurations or prove a general dual containment. None of these finite results decides the asymptotic Ramsey endpoint or qualifies as an original prize filing.

The accompanying Lean candidate proves the exact counting step, the four-pair parity and local Boolean identities. It is not a formalization of the entire geometric theorem. No stock root checker or submission is claimed.
