# Arbitrary weights on multipartite orientations with square components

Let a complete multipartite graph be oriented between its parts. Form a triple system contained in the complemented Fon-der-Flaass family, so its ordinary edges have neither an isolated vertex nor an outgoing fork. Repeated-colour triples use the same arcs. Suppose the chosen ordinary family is tetrahedron-free. If every strongly connected component of every induced two-part orientation is a singleton or a directed four-cycle, its normalized ordinary density is at most **5/9 for arbitrary nonnegative real weights**. The theorem allows arbitrarily many parts, colours, and disjoint square components in a two-part orientation.

In particular it resolves all 254 square-containing complete E485/A108 assignments with unrestricted weights. Together with the previous square-free classification, all 14,718 complete multipartite assignments in the sharp catalogue satisfy 5/9. Every one of the remaining 18,173 sharp assignments has an incomplete blank component. The catalogue and classification are separate from the following analytic proof.

Normalize total mass to one. Put sᵢ for a part mass and oᵥ for weighted outgoing mass. Set V=Σ pᵥ(oᵥ−1/3)² and f(s)=s(1/3−s)(2/3−s). If M is the sum of the products of weights on unordered missing ordinary faces from the complemented orientation, the exact gap is

    5/9 − D = 3V + Σ f(sᵢ) + 6M.

Indeed the full complemented density is 1−Σsᵢ³−3Σpᵥoᵥ², and 2Σpᵥoᵥ=1−Σsᵢ². These are the exact finite identities in the worker's BlockOrientation module. When at most one part exceeds one third, the existing MultipartiteDeficit argument gives Σ f(sᵢ)≥0. For two heavy parts A,B write their excesses x,y>0 and q=x+y. The remaining parts have total 1/3−q. Combining two of their masses does not increase the sum of f, since f(u)+f(v)−f(u+v)=uv(2−3(u+v))≥0 in this range. Hence Σ f(sᵢ)≥−3qxy≥−3q³/4.

In the orientation on A∪B, order strongly connected components so that a component sends no arc into the still-unprocessed components. At removal write t=1/3 minus the total mass outside the as-yet-unprocessed set, including the current component in that set. A vertex of the current component can send to the outside and to its own internal out-neighbours. Thus (oᵥ−1/3)²≥(t−internal outgoing mass)₊².

For a singleton of mass w the inequality (t₊³−(t−w)₊³)≤3w(t₊)² follows by integrating the decreasing derivative as mass is removed. For a directed cycle on masses a→b→c→d→a, at least one of its four faces is missing by tetrahedron-freeness. Rotate the naming so that this face is abd. With L=a+b+c+d, the finite cubic certificate below gives

    t₊³−(t−L)₊³ ≤ 3[a(t−b)₊²+b(t−c)₊²+c(t−d)₊²+d(t−a)₊²] + 2abd.

The endpoint t decreases by each component's mass and starts at q. The square components have disjoint vertex sets, hence their selected missing faces are distinct. Summing yields q³≤3V+2M. Consequently for every covered template the stronger bound **5/9−D≥(3/4)V+(9/2)M** holds, including the case of at most one heavy part. This also shows strict inequality for positive weights on any omitted ordinary face.

For the scalar certificate t≤0 is immediate. Otherwise scale t=1. Clip each of a,b,c,d individually to 1. This can only decrease the right hand side. In the term where that mass is a head the positive part was already zero whenever clipped. If clipping occurs, L remains at least 1 and the left hand side stays 1. On the unit cube the positive parts at heads are ordinary squares.

Subdivide the cube into 24 lattice simplices by sorting the fractional parts of the four cumulative sums. For fractional parts yᵢ, coordinates of the original cube are y₁ and yᵢ−yᵢ₋₁+[yᵢ<yᵢ₋₁]. The five vertices of a chamber arise by successively switching the sorted y's from 1 to 0. Every point off the chamber walls occurs in one of these simplexes, and their closed union covers the entire cube. Each lies on a single side of L=1, so the homogeneous polynomial tested in the verifier is cubic on each cone.

The verifier polarizes by finite differences. The resulting symmetric trilinear form equals six times the cubic on the diagonal. Nonnegative evaluations on all 35 unordered triples of five rays imply nonnegativity throughout their cone by trilinearity. When necessary, bisect the longest simplex edge and repeat with integral homogeneous rays. For missing-face coefficient 2 this takes 100 terminal simplexes at depth at most six. Coefficient 6 needs only 36 at depth at most one. The standard-library script strong.py reproduces every signed-integer certificate. The 254-assignment check uses verify.py and its two hashed catalogue inputs in the parent directory.

The proof above uses exact finite arithmetic and the recorded multipartite score identities. The full square-component theorem is not yet a Lean declaration. The unrestricted Erdős 712 density problem remains open.
