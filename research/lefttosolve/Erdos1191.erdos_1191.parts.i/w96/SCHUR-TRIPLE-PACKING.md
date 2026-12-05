# A positive critical lower limit forces disjoint additive triples of fresh differences

Let A be an infinite Sidon set of positive integers. Write A(x) for the number of its marks up to x and L for the lower limit of A(x) times sqrt(log(x)/x). Suppose L>0. Fix 0 ≤ α < 1/2, put β = 2−2α, and choose 0 ≤ γ < β.

For positive integers q,t, let T_q(t) be the maximum size of a family of triples of differences {u,v,u+v} subject to the following conditions.

- All difference labels are positive multiples of q below t. No two labels anywhere in the family are equal, including labels inside a triple.
- Each triple comes from three marks x<y<z of A with t^γ < x and z ≤ t floor(t^(β−1)). Its three labels are y−x, z−y and z−x.

Then, with q ranging over positive integers,

$$
 \liminf_{t\to\infty} \min_{q\le t^\alpha}
       \frac{q}{t}\,T_q(t)
 \ \ge\ \frac{L^2}{24}\log\left(\frac{\beta}{\max(1,\gamma)}\right).
$$

Every one of these labels is absent from the positive differences of the earlier marks at most t^γ. Thus deleting fewer than the stated asymptotic number of labels from the available multiples cannot make them sum-free. A positive cardinality lower bound for available labels alone does not give this conclusion: the upper half of an interval of positive integers contains no Schur triple.

## Packing a single cell

Take k marks in one consecutive window of at most t integers and one congruence class modulo q. For k ≥ 3 choose the largest n ≤ k such that n = 6r+3. Then k−n ≤ 5. On n=3s marks with s=2r+1, use Bose's Steiner triple construction. Label the chosen marks arbitrarily by pairs (x,i) in Z/s × Z/3 and take these blocks:

1. For each x, the three vertices (x,0),(x,1),(x,2).
2. For each unordered pair of distinct x,y and each i, the three vertices (x,i),(y,i),((x+y)/2,i+1).

Here division by two is well-defined modulo odd s. Every pair of vertices occurs exactly once. Two vertices in one layer determine the second type of block. For vertices (x,i),(z,i+1) in successive layers, equal first coordinates determine the first type. Otherwise y=2z−x determines the unique second vertex in layer i, different from x since two is invertible modulo s. The cyclic order of layers fixes the orientation. This also works for s=1 with just the vertical block.

There are n(n−1)/6 blocks. In each, sort the actual integer marks and take the three positive differences. They are distinct: equality of consecutive gaps would violate Sidon uniqueness. Across different blocks, equality of any difference would force the two ordered endpoints to be equal, whereas each graph edge lies in one block. The same argument separates labels from disjoint cells. All gaps are multiples of q below t. As k−n ≤ 5, n(n−1) ≥ k²−11k. For k=0,1,2 the latter bound holds using the empty packing.

Consequently, for disjoint such cells with populations k_jr, total S and all endpoints in the required range, there exists a packing of size T satisfying

$$
 6T \ge \sum_{j,r} k_{jr}^2 - 11 S
 \ge q^{-1}\sum_j b_j^2 - 11 S,
 \qquad b_j=\sum_r k_{jr}.
$$

The final inequality is Cauchy–Schwarz. This finite statement also bounds the size of every transversal of the Schur triples in the still-available differences.

## Applying the prefix count

Choose max(1,γ)<σ<β and 0<c<c'<L. Set F(x)=sqrt(x/log x), K=floor(t^(β−1)) and J=ceil(t^(σ−1)). The distinct positive differences of the points at most t^γ give binom(A(t^γ),2) ≤ t^γ. Hence A(t^γ)=o(F(t^σ)). For large t the marks in (t^γ,x] number at least cF(x) for every x≥t^σ, by the lower bound c'F(x) on the whole prefix.

Use consecutive bins ((j−1)t,jt], j=1,…,K, retaining only the first S=ceil(cF(Kt)) eligible tail marks. Then for J≤j≤K their cumulative population through bin j is at least cF(jt). The choice of S preserves all these inequalities. Let v_j=F(Jt)/J for j≤J and v_j=F(jt)−F((j−1)t) for j>J. These numbers are positive and nonincreasing for large t: F is then increasing and concave, and tF'(Jt)≤F(Jt)/J. Since the weights only drop at or after J, summation by parts gives sum(b_j v_j)≥c sum(v_j²), including the terminal drop to zero. Cauchy–Schwarz yields sum(b_j²)≥c² sum(v_j²).

For j>J, v_j≥tF'(jt), with F'(x)=(1−1/log x)/(2 sqrt(x log x)). Integral comparison for the decreasing summand 1/(j log(jt)) gives

$$
 \liminf_{t\to\infty}\frac{1}{t}\sum_j v_j^2
 \ \ge\ \tfrac14\log(\beta/\sigma).
$$

The residue split makes the previous finite packing bound available, and qS/t = O(1/sqrt(log t))+o(1) uniformly for q≤t^α, since Kt≤t^β and α+β/2=1. Taking c up to L and σ down to max(1,γ) proves the stated bound. This uses the cumulative-bin argument of W69, replacing its unordered-pair count by a packing whose labels also satisfy additive equations. It leaves open whether the guaranteed triples can be incompatible for different horizons.

[W69's localized dyadic energy estimate and moving lower cutoff](https://github.com/tharunekam/math-work/blob/8aeafc4bb0cb3e678ee9348449db5f217da91201/research/lefttosolve/Erdos1191.erdos_1191.parts.i/EXTENSION-OBSTRUCTION.md) · [Bose's construction, East Tennessee State University design theory notes, §1.2](https://faculty.etsu.edu/gardnerr/Design-Theory/notes-Design-Theory-LR2/Design-Theory-LR2-1-2.pdf)
