# Flat directions of a binary lift: normal form, exact dimension and surviving split sets

Independent W163 research support for Erdos161.erdos_161.parts.i, following W60's conditional endpoint classification and W163's original binary lift and product-grid identities (2283081610dcee72d390baf383462b4d57ed6b24), repeated-sum (5cc4ce03cbfacdc56436c88a065bd393f8c95daf) and joint cycle-space (d0dbe99c2afba9a57b824ceb7c9f18b3f882cd59). This is an elementary structural result about a restricted lift family, not a new solution of the prize problem. The registry snapshot revision 2328, blob be2c37b0c873aa4eb6c949cc0e4668ec56c39e1c, still identifies W163 generation 2; no second claim or foreground mutation. The foreground checkpoint is 97963c99459da1a08dcc0f7c9c7ecd9a30cb5507. The prior independent run 47511497103 succeeded; joint helper run 47523024225 was queued.

## Normal form theorem

Let V=F2^m, n=2^m. Let g be an arbitrary symmetric edge labeling with g(x,x)=0, and put e_u(x)=g(x,x+u). A rectangle defect is
R(x;u,v)=e_u(x)+e_v(x+u)+e_u(x+v)+e_v(x).
Every identity here is over F2. Call u flat when R(x;u,v)=0 for every x,v. Given independent flat directions b_1,...,b_r, write U for their span, h=2^r, q=n/h.

Then there is a potential p:V→F2, uniquely normalized by p(t)=0 at one chosen representative t of each U-coset, such that g'(x,y)=g(x,y)+p(x)+p(y) satisfies:
1. g'(x,x+b_i)=0 for every x,i.
2. g'(x+u,y+u)=g'(x,y) for all u∈U and x,y∈V.

Proof. In each coset, assign p(x) the sum of g along a path from its representative using basis steps. Any word of steps can be reduced to the unique sorted word with no repeats: adjacent equal steps cancel by symmetry, and adjacent different steps commute because the corresponding basis rectangle has zero parity. Thus path sums are well-defined and basis edges of g' vanish. The normalized potential is unique by connectedness in each coset. Switching preserves every rectangle sum by cancellation. Apply a zero rectangle to directions b_i and v: its two b_i edges now vanish, so g'(x,x+v)=g'(x+b_i,x+b_i+v). This proves invariance under every b_i and hence all of U. Conversely any such g', switched by any potential, has all basis rectangles zero. One must distinguish U-invariance from full flatness: if u is a sum of two basis directions, the U-invariant label of its edge may depend on the U-coset, so its rectangle with an arbitrary v need not vanish. The correct conclusion is that all rectangles with BOTH directions in U vanish; each chosen basis direction is globally flat because its edges are zero. Do not infer that the set of globally flat directions is a linear subspace.

This distinction gives a concrete counterexample to a tempting but false closure argument: in F2^3 let b1=1,b2=2, set g(x,x+3)=1 when x lies in the coset 4+span(1,2), and set every other edge to zero. Directions 1 and 2 are globally flat; 3 fails the rectangle at x=0,v=4. Thus a linear-span closure must not be assumed in searching over low-defect lift graphs.

## Exact dimension (specified independent globally flat directions)

The normalized g' has one independent bit for every orbit of unordered edges under simultaneous U-translation, excluding the q*r basis-edge orbits, which must be zero. Within each coset there are h-1 nonzero differences, hence q(h-1) orbits; between each unordered pair of distinct cosets there are h orbits (choose a representative for the first endpoint and the second endpoint freely). The normalized p contributes n-q independent bits. Uniqueness of normalization proves that the dimension of the original graph space satisfying these rectangle equations is exactly

D(m,r) = n-q + q(h-1-r) + h*q*(q-1)/2.

The codimension is n(n-1)/2 - D. For r=0 it is zero; for r=m the dimension is 2n-2-m. This quantifies the loss of entropy for enforcing all rectangle tests containing r specified directions. For one specified nonzero direction the codimension is n(n-2)/4, so a uniform random graph has any globally flat nonzero direction with probability at most (n-1)·2^(-n(n-2)/4). For larger r, apply the same union bound over ordered independent r-tuples (no subspace-count division is valid without further hypotheses, because flatness is not span-closed).

## Strengthening: exact conditional law of flat directions inside the span

In the normalized form write h_t(u)=g'(x,x+u) for x in U-coset t and u∈U. This is well-defined by U-invariance. For u∈U the rectangle defect with any v is exactly h_t(u)+h_{t+v}(u), because the two v-edges agree by U-invariance. Thus u is globally flat iff the q values h_t(u) are constant across all cosets. The specified basis directions have zero values. All other nonzero directions in U have q independent bits in the normalized space, independently across directions.

Consequently, conditioning a uniform random graph on flatness of the r specified independent directions, the number of additional globally flat directions INSIDE U is exactly Binomial(h-1-r, 2^(1-q)). Requiring every direction of U to be globally flat imposes exactly (q-1)(h-1-r) additional independent linear constraints, so the dimension becomes

D_all(m,r)=n-q+(h-1-r)+h*q*(q-1)/2.

The normalized potential and between-coset orbit variables remain free. This stronger event is span-based, so its probability can be union-bounded over the Gaussian binomial number of r-subspaces, unlike the merely basis-flat event. It also gives a precise explanation of why span closure fails: nonbasis within-coset direction variables vary independently across cosets. The complete all-U rectangle matrix has been independently row-reduced for all 27 parameter pairs through m=6 and agrees with D_all; the explicit counterexample's flat-direction set is {0,1,2}.

## Exact mixed-clique formula for fully flat lift graphs

When r=m, the normal form gives g'(x,y)=h0(x+y) with h0(0)=0 and h0(b_i)=0. Conversely every such direction labeling plus arbitrary cut has all rectangle defects zero. For any old direction signing s, set t(span(u,v))=h0(u)+h0(v)+h0(u+v), and let alpha0 be the largest size of a subset of V whose triples all have old sign s=t (equivalently zero sign in s+t). Let K be the largest old parity-compatible subset.

The maximum parity-compatible cardinality in the doubled template is exactly max(K,2*alpha0). In a nonempty split (A,B), all mixed rectangles pass automatically; the 3+1 and 1+3 tetrahedra impose exactly that s=t on every triple of A and B, since the triangle sum of g is translation invariant and unaffected by switching. This also implies internal compatibility: t is the coboundary of edge labeling h0(x+y), so every tetrahedron inside either part has even parity. Conversely A=B equal to a maximum zero subset attains 2*alpha0. A one-layer subset attains K. Thus the whole fully-flat family can be optimized by a one-color clique problem on the old template modulo compatible direction signings, not by the general grid correlation machinery. The same conclusion holds for splits restricted to fixed cosets of U in the partial normal form, with h0 replaced by the direction labels on their sum coset, and s restricted to U.

This is a useful separation of construction regimes: global flatness does not follow from an arbitrary graph, and the formula is not a uniform quadratic Ramsey upper bound. A nonflat graph may destroy candidate splits by rectangles; the remaining issue is whether this destruction can scale superquadratically.

## Evidence and next step

The local Python execution of the rank and gauge audit passed all 27 (m,r) parameter pairs for m=1..6, and all 324 seeded gauge checks. The committed script adds the explicit nonclosure counterexample; hosted exact-byte replay pending. An elementary Lean candidate checks Boolean cancellation, normalized translation and the explicit counterexample; these are narrower than the dimension theorem and do not certify it as a whole. The local environment has no Lean and Git network DNS is unavailable, so pinned hosted verification is needed. No official checker or upstream submission is requested for this research helper.

Next: seek a quantitative bound on partial rectangle defects after normalizing a few directions, or construct graphs with useful nonlinear rectangle defect patterns. Preserve the old signed receipt tracking and W99 priority correction; no new original credit claimed.
