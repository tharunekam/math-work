# Exact mixed-grid law for arbitrary repeated sums

This supersedes the conditional interpretation of the periodic quotient result for genuine translation-invariant old templates. No periodicity, affine-primitive hypothesis, or sum injectivity is needed.

## Theorem

Let A,B be nonempty internally compatible subsets of a binary vector space W with a fixed translation-invariant triple template t. Extend t by an arbitrary graph g on W (the one-coordinate lift described in ../README.md). Write S=A+B and let D be the unordered graph edges in S occurring as the image of a horizontal or vertical edge of the product grid A×B. Put n=|S| and E=|D|.

**There always exists a compatible mixed extension on this particular split A,B. Exactly 2^(n-1) assignments to D are compatible.** For independent fair graph bits the probability is therefore 2^(-E+n-1).

More generally for arbitrary symmetric Boolean pair primitives α,β with zero diagonals, if the product grid equations are consistent at all then the number of compatible g assignments on D is exactly 2^(n-1). The compatibility criterion below is necessary and sufficient for arbitrary primitives. For actual old-template primitives every test in the criterion holds identically.

All arithmetic on labels below is in F₂. Extend t by zero for repeated vertices. Choose primitives α,β with triangle sums equal to t on A,B (possible by internal compatibility). Write p(a,b) for a grid potential. The equations are

g(a+b,c+b)=p(a,b)+p(c,b)+α(a,c)
g(a+b,a+d)=p(a,b)+p(a,d)+β(b,d).

## 1. Forced fiber contrasts (necessity, and uniqueness modulo sum switches)

If a+b=c+d, compare the horizontal edge from (a,b) to (c,b) and the vertical edge from (c,b) to (c,d). Their unordered sum-image edges are identical because a+b=c+d. Adding the equations gives

p(a,b)+p(c,d)=α(a,c)+β(b,d).               (1)

This remains true when the positions coincide (both sides zero). In particular any two solutions have potential difference constant on each sum fiber. Conversely adding any function q(a+b) to a potential and replacing g(s,u) by g(s,u)+q(s)+q(u) preserves the equations. Hence, if a single solution exists, the entire set of compatible g on D is a single cut-switching orbit on the image graph (S,D). The image graph is connected: the product grid is connected and its sum map is surjective onto S; consecutive grid vertices have distinct sums. Its cut space has dimension n−1, since exactly the two constant q have zero cut. This proves the conditional count for *arbitrary* primitives.

## 2. Existence of fiber contrasts

For each s∈S fix one representative (a_s,b_s). Define p₀(a,b)=α(a,a_s)+β(b,b_s) for a+b=s.

For two positions in the same fiber, the triangles (a,c,a_s) and (b,d,b_s) are translates of one another (translation by s). Thus the sums of α on the first triangle and β on the second are equal. Adding them proves that p₀ satisfies (1). Repeated-vertex triangles have zero sign and cause no exception.

For arbitrary primitives this triangle-equality condition on every triple of positions of each fiber is precisely the consistency condition for (1).

## 3. Descending horizontal and vertical edge labels

For each grid edge define its tentative graph value using p₀ and the corresponding α or β label. We check that it is independent of its occurrence. Orient two occurrences of a common unordered image edge so that their first endpoints have the same sum, and similarly their second endpoints.

Horizontal/horizontal: write the edges as (a,b)–(a',b) and (c,d)–(c',d). Equal sums imply c=a+h, c'=a'+h and d=b+h. Using (1), the difference of the tentative values is

α(a,a')+α(c,c')+α(a,c)+α(a',c').

This is the sum of the α triangles (a,a',c) and (a',c,c'), after cancelling the shared diagonal. The triangles are translates by a+c'=a'+c, so their t values are equal. (If h=0 or h=a+a', the quadrilateral degenerates and the same calculation with repeated triangles works.) Hence the difference is zero. Vertical/vertical is identical with β.

Horizontal/vertical: write the edges as (a,b)–(a',b) and (c,d)–(c,d'). Put h=a+c=b+d and δ=a+a'=d+d'. By (1) the difference of tentative values is

[α(a,a')+α(a,c)+α(a',c)] + [β(b,d)+β(b,d')+β(d,d')].

These are the triangle signs of (a,a',c) and (b,d,d'). Their unordered difference sets are both {δ,h,δ+h}, so they have the same two-dimensional direction, hence the same t. If a triangle is degenerate, both are degenerate. Thus the difference is zero.

This exhausts all possible edge occurrences. Define g₀ on D by the resulting tentative values and arbitrarily outside D. The grid equations hold with p₀, proving existence. Together with Step 1 this proves the exact law. QED.

For arbitrary primitives, the fiber triangle tests and the three types of edge comparisons just displayed (with their literal primitive sums set to zero) are also necessary, by (1) and subtraction of the original edge equations. They are sufficient by the same representative construction. Deliberately inconsistent examples in the preceding periodic synthetic audit can therefore occur for artificial primitives, but not for primitives of a shared genuine old direction-plane template. This corrects the previous suggestion that genuine quotient collisions could make P₀ vanish.

## 4. Exact combinatorial expression for E

For δ≠0 let A_δ=A∩(A+δ), B_δ=B∩(B+δ). The set of vertices incident to image edges of direction δ is exactly

U_δ=(A_δ+B) ∪ (A+B_δ).

Every such edge is counted at both endpoints and only once by direction. Consequently

E = (1/2) Σ_{δ≠0}|U_δ|.

There is no hidden rank parameter left. The injective formula and periodic factorization follow immediately by counting D and S. Also for every s∈S and representation s=a+b, its image neighbors include (A+b)∪(a+B) minus s. In fact, if r_s is the number of representations of s as a+b, then the intersection (A+b)∩(a+B) has cardinality exactly r_s: the intersection points are in bijection with pairs (a',b') with a'+b'=s, by (a',b')↦a'+b=a+b'. Thus each represented neighborhood has size |A|+|B|−r_s−1 (the center s is excluded). The union over all representations has at least this size. Summing degrees and using Σ_s r_s=|A||B| gives the sharp bound

    2E ≥ n(|A|+|B|−1)−|A||B|.

Equality holds iff the union (A+b)∪(a+B) depends only on s=a+b. In particular it holds for injective sum maps, common full-period pairs with injective quotient sum maps, and A contained in a translate of a subspace B. Writing Δ_s for the excess of the actual degree over |A|+|B|−r_s−1, we obtain the exact slack identity 2E=n(|A|+|B|−1)−|A||B|+Σ_s Δ_s. Consequently the unbiased mixed compatibility exponent E−n+1 is at least (n(|A|+|B|−3)−|A||B|+2)/2 (and also nonnegative). The lower bound uses no compatibility hypothesis; it is an exact count of the image graph's neighborhoods. A sharper growth estimate must exploit the distribution of these sumset neighborhoods and the number of internally compatible pairs, or deliberately select graph switches outside all forbidden orbits. Merely inducing repeated-sum inconsistency within an actual shared template cannot work.

## 5. Verification status

Independent executable GF(2) audit compares the representative construction to the full joint linear system, and directly checks every tetrahedron of the constructed mixed lift for genuine templates. Exact results: {"templateCases":4336,"arbitraryCases":480,"arbitraryInconsistent":222,"collisionCases":3106,"aperiodicCollisionCases":2968,"equations":178368,"faceChecks":313546}. This is an analytic proof, not yet a full Lean formalization or an official root submission. The original asymptotic Ramsey comparison remains open. No novelty claim beyond the fleet's prior notes has been externally reviewed.
