# Odd signed levels and their parity double covers

Let G be SL₂(ℤ/n) with the actual four registered moves S, S⁻¹, T, T⁻¹. Assume n≥3 odd. Write h(x) for the registered word distance and N=|G|. There are two minimum lengths for each x when the parity of the word is prescribed. The smaller is h(x). Write the larger as h(x)+g(x); thus g(x) is a positive odd integer.

**Uniform parity delay.** There exists c>0 independent of odd n such that for every integer j≥0
$$
\frac{|\{x:g(x)\ge 2j+1\}|}{N}\le(1+c)^{-j}.
$$
In particular at least c/(1+c) of the matrices have alternate-parity words just one letter longer than their shortest words, and the average of (g−1)/2 is at most 1/c.

The graph X on G×ℤ/2 with each of the four moves flipping the second coordinate is the Cayley graph of a congruence quotient. Indeed reduction modulo 2n identifies the two matrix factors modulo n and modulo 2 by CRT. Project the latter factor SL₂(𝔽₂)≅S₃ by its sign. The images of both S and T are transpositions; in particular the Cayley graph is connected. Distances from (1,0) give the two prescribed-parity distances above each x. Selberg's congruence property (τ), for these fixed generators, supplies a uniform vertex expansion factor 1+c for the closed neighborhood of each set of size at most half this graph. The expansion descends from the full level 2n by inverse images under the quotient homomorphism. Multiplicities of directed moves leave this vertex-neighborhood assertion valid.

Let J interchange the sheets, L be the distance from (1,0), and f(u)=L(Ju)−L(u). Values are odd since X is bipartite, f(Ju)=−f(u), and f changes by at most two along an edge. Each pair contributes exactly one vertex to A₀={f≥1}. For Aⱼ={f≥2j+1} we have Nclosed(Aⱼ₊₁)⊂Aⱼ. Hence |Aⱼ|≤N(1+c)^{-j}. Every x with g(x)≥2j+1 contributes one vertex to Aⱼ. Summing for j≥1 gives the mean bound. The estimate determines a positive fraction, uniformly even when the shortest odd relation grows.

**Horizontal edges.** Every edge from A₀ to its complement projects to an original horizontal edge (one joining two vertices at equal registered height). To see this, an edge in the cover switches word parity, and being in opposite selected sheets means that the two minimum lengths downstairs have the same parity. Adjacent heights differ by at most one, so they are equal. Conversely each undirected original horizontal edge has exactly two lifts across the cut. Thus the number of horizontal undirected edges in the genuine signed Cayley graph is at least cN/2. Every endpoint of such an edge has g=1 by appending the edge to a shortest word for its neighbor. This count applies to the full generating set. Along each right T-coset the number of directed horizontal T-edges is odd since the n-cycle has as many rises as falls. This gives at least N/n directed horizontal T-edges regardless of the expansion constant.

**Exact radius transport.** Let H(z)=Σₓ z^{h(x)}, let B(z) be the sphere polynomial of the parity double cover, and define the nonnegative polynomial
$$
Q(z)=\sum_x z^{h(x)+1}\sum_{i=0}^{(g(x)-1)/2-1}z^{2i}.
$$
An empty inner sum contributes zero. In ℤ[z],
$$
B(z)=(1+z)\bigl(H(z)-(1-z)Q(z)\bigr).
$$
Indeed an x with g=2k+1 contributes z^h+z^{h+2k+1}; subtract (1+z)z^h and factor z^{h+1}(z^{2k}−1). The coefficients a_d of B/(1+z) are nonnegative: right T permutes the cover in cycles on which distance changes by one, so counting the upward crossings from d to d+1 gives b_d=a_{d-1}+a_d. Count every signed move with its direction as above. The total masses of (a_d) and (h_d) are both N.

Consequently the original sphere measure stochastically precedes the normalized upward-crossing measure of the genuine congruence cover. The discrepancy between their cumulative counts through radius d is exactly the coefficient Q_d≥0. Their one-dimensional Wasserstein distance is Q(1)/N=E[(g−1)/2]≤1/c. Pointwise the adjacent signed difference satisfies
$$
 h_{d+1}-h_d=a_{d+1}-a_d+Q_{d+1}-2Q_d+Q_{d-1}.
$$
The second difference in this last identity is still uncontrolled pointwise. It is precisely the odd-level correction needed in any shape argument through this comparison.

The expansion input is the Selberg congruence property for SL₂(ℤ), e.g. Lubotzky, *Expander graphs in pure and applied mathematics*, Theorem 2.12 and the immediately following congruence Cayley graph application, https://www.cs.princeton.edu/~zdvir/expanders/lubotzky%20survey.pdf . The double-cover, parity-delay, crossing and transport statements above concern the original MO515077 marking. They do not assert the full open unimodality statement.
