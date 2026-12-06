# Sharp transport for sparse halves and 59 explicit inner simplices

For a finite vertex set, write Q(t) for the sum of t(i)t(j) over ordered adjacent pairs. Each undirected edge in the W160 simple graph contributes twice. A capacity vector is nonnegative with sum one. A feasible half t has sum one-half and satisfies 0≤t≤w coordinatewise. Write f(w) for the infimum of its feasible energies.

## Moving a half

For capacities w,v and a feasible t at w, put z=min(t,v) coordinatewise and a=1/2−Σz. The available space v−z has total 1/2+a, so one may add a nonnegative vector of mass a to z without exceeding v, obtaining a feasible half s. Monotonicity gives Q(z)≤Q(t). Every summand of s(i)s(j)−z(i)z(j) is nonnegative. Summing over all ordered pairs gives Q(s)−Q(z)≤1/4−(1/2−a)²=a−a². This argument works for arbitrary binary relations.

Clipping loses at most the mass where w exceeds v. The equality of the two capacity totals gives a≤D=min(1/2,‖w−v‖₁/2). Since a−a² increases on [0,1/2], it follows that |f(w)−f(v)|≤D−D², by taking infima and reversing the direction. The same argument transports any particular feasible half.

For a witness of energy E≤1/25 put h=1/25−E. Here 0≤h≤1/25. A sufficient closed ℓ¹ radius is 1−√(1−4h). The rational radius 2(h+h²) is also sufficient since h+h²≤1/2 and (h+h²)−(h+h²)²=h−2h³−h⁴≤h. At a strict witness this rational radius exceeds 2h.

## Extremal simple graphs

Let the graph consist of a clique on 2n vertices and one isolated vertex, n≥1. Give each clique vertex weight 1/(2n). Move the entire weight of r clique vertices to the isolate, 0≤r≤n, and set D=r/(2n). A half placing mass x on the clique has energy x²−Σt(i)². Since each clique capacity is at most 1/(2n), this is at least x²−x/(2n). Initially x=1/2. After moving the mass, x≥x₀=(n−r)/(2n). When r<n the lower polynomial increases for x≥x₀, since x₀≥1/(2n). For r=n use nonnegativity instead. Each lower bound is attained by saturating n clique vertices at the first weighting, and n−r remaining clique vertices together with the isolate at the second. Subtracting the two attained values gives exactly D−D²−D/(2n).

For every fixed real D∈[0,1/2], one may instead scale all clique weights to (1−D)/(2n) and place D on the isolate. A competing half saturates the isolate and distributes 1/2−D evenly on the clique. Its clique energy is (1−1/(2n))(1/2−D)². Together with the first exact minimum 1/4−1/(4n), the difference of optimal costs is at least D−D²−1/(4n), converging to the universal bound. Letting D approach zero gives the optimal linear coefficient 1/2 in the unscaled ℓ¹ norm over finite simple graphs. This family establishes sharpness for general simple graphs. W160 itself uses a particular triangle-free graph.

## Larger cells for the original 59 centers

The original W160 packet at fd0c2ae1484a56fde8df752d56540048f8eb9a5e supplies 59 rational feasible halves and center costs in its ten-class simplices. We use these given witnesses directly. Rebuilding every normalized center and the cost of each half confirms the input used here.

For a fixed witness t in an undirected graph set B=max_i Σ_{j adjacent to i} t(j). The filled half has s=z+u with u≥0 and total mass a. Expanding the energy and using z≤t gives Q(s)≤Q(t)+2Ba+a². Thus it suffices that Q(t)+min(a−a²,2Ba+a²)≤1/25. Both functions of a increase on [0,1/2]. The loss a(v)=Σ_i max(t(i)−v(i),0) is convex in v. If every vertex of a proposed capacity simplex passes this bound, its entire convex hull has a sparse half.

For each original vertex p, choose the furthest dyadic λ on the grid with denominator 1,048,576 for which (1−λ)w+λp passes the bound. Each coordinate of the positive-part loss along this ray is nondecreasing: it starts at zero, and only a positive slope can make it nonzero. The program checks the selected endpoint and the following grid point when it exists. Its computations are integral after scaling the center and ray denominators. The ten endpoints bound an inner simplex. If β_i are the original positive normalized barycentric coefficients of w and λ_i the ten fractions, its relative nine-dimensional volume is (∏λ_i)(Σ_i β_i/λ_i). Indeed its barycentric row matrix is diag(λ)+(1−λ)βᵀ, giving the formula by the determinant lemma.

Across all 590 rays, every resulting distance exceeds 7/5 times that allowed along the same ray by the original linear radius 2h. For each of the 59 individual simplices, its relative volume increases by more than a factor of 1,000 over the inner simplex formed by intersecting those same ten rays with the original existence ball. This comparison is between the two ray-cut simplices. The new relative volumes range from approximately 2.286·10⁻¹² (root 281) to 6.600·10⁻⁹ (root 804). No whole original simplex is certified by these cells. The earlier donor-separation radii remain a distinct statement.

The exact rational endpoints, new rational ℓ¹ radius, relative volume and old-to-new ray-simplex volume factor are stored in rays.json. Run `node verify.mjs` in this directory, or pass that file's name to Node from another directory. The program checks each source against its original Git blob and SHA256, recomputes every figure and compares the full result. Its integer core was independently executed during preparation. The native Lean job for the general clipping and infimum statements is 47609389009, with its actual status available from the run. The finite ray computation, extremal proof and graph-specific B bound in this note are separate from those Lean statements.
