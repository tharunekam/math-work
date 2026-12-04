# A sharp rank bound for every simplicial boundary restriction

Let V be finite, k≥2, C a family of k-subsets and D a family of (k−1)-subsets. Join R∈D to F∈C if R⊂F. One may delete any further incidences. Let r be the maximum cardinality of a matching in this bipartite graph. Its support contains a square triangular submatrix with nonzero diagonal of order at least
$$
\left\lceil\frac{kr}{2k-1}\right\rceil.
$$
Consequently any matrix supported exactly on these incidences over any field has at least this rank. For an oriented integral simplicial boundary or its row/column restrictions, the displayed triangular minor has determinant ±1.

## Scaling a matched square

Restrict to the endpoints of a maximum matching, a square of order r with a perfect matching. Work with r>0. For positive facet weights w_F put
$$
\pi_{FR}=\frac{w_F}{\sum_{G\sim R}w_G},\qquad
u_F=\sum_{R\sim F}\pi_{FR}.
$$
For every ε>0 one can choose weights so that all |u_F−1|<ε. To see this, set w_F=exp(z_F) and
$$
\Phi(z)=\sum_R\log\left(\sum_{F\sim R}e^{z_F}\right)-\sum_Fz_F.
$$
A fixed perfect matching supplies one summand to each row and gives Φ≥0. Its gradient has coordinates u_F−1. Each row Hessian is a probability covariance, positive semidefinite with quadratic form bounded above by the squared Euclidean norm, including ambient zero coordinates. Thus the Hessian of Φ is bounded above by r times the identity. Gradient descent with step 1/r lowers Φ by at least the squared gradient norm divided by 2r. The lower bound on Φ forces arbitrarily small gradient norms.

## A vertex order that produces simultaneous pivots

Take independent mean-one exponential random variables T_x on the actual vertices. Give each facet F score
$$
s_F=\frac{\prod_{x\in F}T_x}{w_F}.
$$
All scores of distinct facets differ almost surely, since they differ in a vertex with continuous clock. Say F wins R if it has the least score among neighboring facets. Choose one won row for each winning facet. Different winning facets have different chosen rows. Ordering winners by increasing score puts zeros before the diagonal in the chosen rows, giving a triangular square minor.

Fix F. Its active rows are R_i=F−v_i at distinct vertices v_i∈F, at most k in total. The other facets in row i have the form G=R_i+x with x outside F. Thus F wins this row precisely when
$$
T_{v_i}<L_i,\qquad L_i=\min_{G\sim R_i,\ G\ne F}\frac{w_F}{w_G}T_{G\setminus R_i}.
$$
Here the subscript on T denotes the unique vertex in the singleton. A row of degree one gives a certain win. Otherwise each L_i is exponentially distributed with rate
$$
\lambda_i=\sum_{G\sim R_i,G\ne F}\frac{w_G}{w_F}=\frac{1-\pi_{FR_i}}{\pi_{FR_i}},
$$
because within this row the competitors use distinct outside vertices. Dependencies between *different* L_i are allowed. Conditional on the outside clocks, the independent inside clocks give probability exp(−Σ_iL_i) that F wins no row.

Write a_i=1/λ_i>0 and A=Σ_i a_i. Hölder with exponents A/a_i gives
$$
\mathbb E e^{-\sum_iL_i}
\le \prod_i(\mathbb E e^{-(A/a_i)L_i})^{a_i/A}
=\prod_i(1+A)^{-a_i/A}=\frac1{1+A}.
$$
Padding the list of incident probabilities with zeros to length k and using convexity of x/(1−x) gives
$$
A=\sum_i\frac{\pi_{FR_i}}{1-\pi_{FR_i}}\ge\frac{u_F}{1-u_F/k}.
$$
Consequently the win probability is at least k u_F/(k+(k−1)u_F). This lower bound also holds when there is a degree-one row since u_F≤k. With the scaling above and 0<ε<1, the expected number of winning facets is at least
$$
r\frac{k(1-\varepsilon)}{k+(k-1)(1-\varepsilon)}.
$$
The largest attainable integer number of winners does not depend on ε, and letting ε tend to zero proves the bound.

## Sharpness and genuine topological consequence

For all k-faces and all (k−1)-faces in size notation on 2k−1 vertices, the graph is k-regular on both sides and has a perfect matching. The ordinary oriented simplex boundary has rank binom(2k−2,k−1) over every field. The terms in each column sum to the cone-boundary relations through a fixed vertex, and the columns through it are independent by their distinct non-apex ridges. Dividing this rank by the matching number binom(2k−1,k) gives k/(2k−1) exactly.

For any rational-acyclic complex with f top facets of size k, the boundary columns are rationally independent, hence their support has a matching of cardinality f. Over each prime field, the normalized top Betti number therefore satisfies
$$
\frac{\beta_{k-1}(K;\mathbb F_p)}f\le\frac{k-1}{2k-1}<\frac12.
$$
In particular no two actual factors meet the strict normalized Betti sum criterion in SIMPLICIAL-TRANSFER.md, in any dimension. The theorem controls all candidate families, including nonsymmetric and unbalanced ones. It does not decide integral unit-basis extension.
