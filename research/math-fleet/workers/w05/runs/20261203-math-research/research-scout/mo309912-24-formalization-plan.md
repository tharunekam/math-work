# Formalization interfaces for the 24-vertex witness

The [canonical comparison](mo309912-canonical-comparison.md) records the later source check and the accepted neighborly proof. This earlier planning note concerns an unimplemented refinement.

This is a mathematical implementation specification, not Lean source or a compiler receipt. It supplements the complete [23-simplex proof](mo309912-24-proof.md) and its [independent review](mo309912-24-review.md). The exact canonical `ExposedIn` definition must be read before implementing its interface. Internal ownership and the site's assignment remain prerequisites.

## Shared data and conventions

Use labels `i = 0,...,23` with unsigned direction `j = floor(i/2)` and positive sign at even labels. Consecutive labels `2j, 2j+1` are antipodal in each projected frame. Directions 0 through 5 are the scaled coordinate basis; directions 6 through 11 are the columns of the explicit integer matrix M.

Keep three integer arrays from the certificate: P and Q, each 24 by 6, and W, 12 by 11. Q agrees with P on labels less than 12 and is its negative on the other labels. The ambient real vertex has three blocks:

    v(i) = (P(i)+Q(i), P(i)-Q(i), 29 sqrt(3) W(floor(i/2))).

The ambient dimension is 6+6+11 = 23. All arithmetic data can be literal integer tables, or small computable definitions whose closed evaluations produce the same tables. The Python certificate is a source of explicit data, not a trusted oracle for Lean.

## Finite certificate interface

Let dot denote an ordinary finite integer dot product. Certify these statements with the Lean kernel, using ordinary decidable evaluation or short algebraic proofs of the basis identities. No native evaluation axiom is admissible.

1. The weighted ambient expression

       dot(P(i)+Q(i),P(j)+Q(j))
         + dot(P(i)-Q(i),P(j)-Q(j))
         + 2523 dot(W(floor(i/2)),W(floor(j/2)))

   is 58029 when i=j and -2523 otherwise. This has 576 index pairs.
2. For either frame X=P,Q, the diagonal Gram entries are 7569 and all distinct-label entries are at most 3654. This proves every singleton strictly exposed.
3. If i,j have different unsigned directions and k is distinct from both, then

       dot(X(i),X(k)) + dot(X(j),X(k)) + 261
         <= dot(X(i),X(i)) + dot(X(j),X(i)).

   Symmetry of dot and the constant diagonal give equality of the two endpoint scores. There are 5,808 actual edge-versus-outsider inequalities per frame, or 13,824 triples before filtering.
4. Sign-flip exchanges labels 2j and 2j+1, is fixed-point-free, and negates both frame rows. Each unsigned-direction fiber contains exactly these two labels. For every such pair there is another sign-flip pair outside it. These are tiny finite facts.

The Q certificates can alternatively be transported from P along the explicit permutation that swaps signs only on directions 6 through 11. That permutation preserves unsigned direction. Choose this optimization only if it materially reduces compilation work; both direct tables are small.

## Real vector and projection interface

Define a block concatenation map J(f,g,u) into Euclidean 23-space and establish its inner-product formula once. Split the finite coordinate sum at 6 and 12. Integer casts commute with each finite sum and dot product.

The sole radical calculation is (29 sqrt(3))^2 = 2523. Combining this identity with the integer ambient certificate gives real inner products 58029 or -2523. The squared-distance identity then gives 348^2 for distinct labels, and nonnegativity of distance yields distance 348.

Let D+(x)=J(x,x,0) and D-(x)=J(x,-x,0), viewed as real linear maps from Euclidean 6-space. Their ranges V and W have dimension six: first-block restriction is a left inverse, and the map to its range is surjective. The two ranges are orthogonal by the block inner-product formula.

For arbitrary f,g,u, the projection onto V is D+((f+g)/2), and the projection onto W is D-((f-g)/2). Prove each using membership in the range and orthogonality of the residual to every range vector. For the explicit vertices these specialize to D+(P(i)) and D-(Q(i)).

The same geometry interface serves both the 24-vertex witness and the all-rational 32-vertex alternative. In the current witness the tail never contributes to a projected support score, so no radical occurs in an exposure inequality.

## Exposure interface

Read the actual definition before choosing bundled linear functionals versus normal vectors, index sets versus finite sets, and strict-maximizer versus relative-boundary language.

For a singleton row x, use the normal D+(x)/2 or D-(x)/2 as appropriate. Its score on a projected row is the six-coordinate dot product. The diagonal/off-diagonal certificate supplies strict exposure.

For a pair of different unsigned directions, use the corresponding normal constructed from x+y. The two endpoint scores agree, and every outsider is lower by at least 261. These inequalities expose exactly the segment, so they satisfy both the intended geometric question and a strict-maximizer definition.

For a same-direction pair, the two projected vectors are negatives. If both maximize a linear functional, their common score must be zero. Under strict-outsider semantics another sign-flip pair would have to have two opposite scores both strictly below zero, a contradiction. This proves absence of the exposed pair without a topological argument.

If the canonical definition instead uses proper support or relative boundary, retain the source-faithful nonedge proof: the convex hull contains the signed coordinate cross-polytope spanning the projection space, hence zero is in its relative interior. A segment whose midpoint is zero is not contained in the relative boundary. Ambient boundary in the whole 23-space would be an unsuitable definition for the source question and must not be exploited.

The final stronger theorem should classify distinct-label exposure in each projection by exactly the same condition: the unsigned directions differ. It gives the 12 missing antipodal pairs explicitly. Derive the registered existence theorem with n=23, d=348, V and W from that classification and the singleton/distance/dimension lemmas.
