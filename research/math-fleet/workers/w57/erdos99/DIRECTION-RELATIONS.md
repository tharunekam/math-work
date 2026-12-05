# An arithmetic condition on the contact directions of a minimizer

Let A be a globally minimizing configuration with attained minimum separation 1 and diameter D>1. Let B be its unique unit-contact component that contains the endpoints of a diameter pair. Choose a unit vector from each unoriented unit-contact direction occurring in B, say $u_1,\ldots,u_r$. Then the **indexed family**
$$
 1,\quad u_i\cdot u_j\quad(1\le i<j\le r)
$$
is linearly dependent over the rationals. All other components can be arbitrary. Reversing any of the chosen unit vectors changes only the signs of some coefficients.

In fact one can exhibit the relation from either a simple cycle of unit edges in B or two paths between endpoints of diameter chords in B. Write b=|B|. Its coefficients can all be taken integral and of absolute value at most $2b^2$.

### Consistent labels, or a relation from a cycle

Use the [component translations](DIAMETER-PATH.md) to make all diameter pairs internal to B. Its vertices have moved by the same translation, so its directions and internal distances are unchanged. Every pair from B to another component now has strict separation above 1 and strict distance below D.

Assign to each oriented contact edge one signed standard basis vector ±e_i according to its actual displacement ±u_i. If a closed walk has a nonzero sum of these formal labels, some simple cycle does, since closed walks split into simple cycles and backtracks. With k the nonzero integer sum for that cycle, $\sum_i k_i u_i=0$ and $\sum_i |k_i|\le b$. Squaring gives the desired relation with nonzero constant coefficient $\sum_i k_i^2$.

Otherwise the formal sum of labels along any path depends only on its endpoints. Fix an origin in B; this gives a label $z(p)\in\mathbb Z^r$ to each vertex. Its actual position is the origin plus $\sum_i z(p)_i u_i$. Distinct vertices have distinct formal labels, and each unit edge changes exactly one label coordinate by 1. This consistency on the finite graph suffices even if the ambient additive subgroup of the plane is dense.

### A relation from competing diameters, or a feasible improvement

For an integer difference d of two labels, define the polynomial
$$
 P_d(s)=\sum_i d_i^2+2\sum_{i<j}d_id_j s_{ij}.
$$
Its value at $s_{ij}=u_i\cdot u_j$ is the squared distance between those vertices. Any diameter difference d has $\sum_i|d_i|\le b-1$, by taking a simple contact path between the two vertices.

If two old diameter differences have distinct polynomials, their difference at the actual Gram coefficients is a nonzero integer relation as claimed. The constant coefficient and all cross coefficients have absolute value at most $2b^2$ by the simple-path bound.

Suppose instead that every diameter difference has exactly the same polynomial. If some diameter difference d has at least two nonzero entries, put $w=\sum_i d_i u_i$. At least one nonzero entry d_j has u_j nonparallel to w: the chosen directions are pairwise distinct up to sign and w is nonzero. Rotate only u_j through a small signed angle t. The derivative of $|w|^2$ is $2d_j\,w\cdot u_j^\perp$, which is nonzero. One sign of t therefore strictly shortens that chord. Because **all diameter polynomials are identical**, all old diameter chords shorten by the same squared-distance change. The label embedding with the rotated generator preserves unit lengths on every old contact in B. Finite strict slack protects every other separation and upper-diameter bound, including all points outside B, for small enough t. This contradicts global optimality.

If no diameter difference has two nonzero entries, all old diameter chords are axial and their common length D is an integer at least 2. Replace the term $z(p)_i u_i$ in the embedding by a polygonal chain at integer indices whose unit steps alternate between u_i rotated by ε and by −ε. Start the chains at coordinate zero and include negative indices as needed. Every old unit edge remains a unit step. Each axial diameter is the sum of at least two successive unit steps that are not parallel with the same orientation, so its length becomes strictly smaller. Take ε small to protect the finite strict slacks as before. This is again impossible.

These give all possibilities and prove the arithmetic condition. For two directions it forces a rational cosine. For three or more it requires an integer relation involving their pairwise cosines; it does not determine the relation or force the cosine of a 60° angle. Obtaining an exact unit triangle in the unrestricted problem still requires geometric incidence information.
