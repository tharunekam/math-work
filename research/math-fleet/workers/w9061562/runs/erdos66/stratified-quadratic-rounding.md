# Bounded prefix discrepancy and averaged quadratic rounding in the same set

Use the exact registered fractional profile at a=1/2,

    p_i = (1/2) sqrt((1+log(i+1))/(i+1)),    e_i=1_A(i)−p_i.

There is a single A⊂ℕ₀ such that |Σ_{i≤m}e_i|≤2 for every m and

    sup_{n≥0,d≥1}  (1/H) Σ_{j<H} [(e*e)(n+jd)/log(n+jd+2)]²
           = O(1/log(H+2)),    H→∞.                                      (1)

The constants are independent of the progression. The registered [H2 hypothesis](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos66.erdos_66.R1.lean) asks for pointwise sublogarithmic quadratic error as well as bounded prefix discrepancy. This theorem gives the prescribed prefix bound and uniform mean-square convergence for its quadratic error along every sequence of lengthening progressions. All bounds below concern ordinary integer sets. For n large, replacing log(n+2) by log n has no effect on convergence statements.

## One independent selection per unit of prescribed mass

Put P(m)=Σ_{i<m}p_i, h_0=0, and h_k=min{m:P(m)≥k}. Because 0<p_i≤1/2, the h_k strictly increase and the overshoot lies between zero and p_{h_k−1} (with zero overshoot at k=0). Make one random selection in each interval C_k=[h_k,h_{k+1}), independently between intervals, with marginal q_i=p_i/s_k, where s_k=Σ_{i∈C_k}p_i. At the endpoints, the number already selected is k and P(h_k)=k+O(1/2). Inside an interval, P(m) ranges between k and k+3/2 and the selection count is k or k+1. In particular the discrepancy from P everywhere is at most two. The discrepancy between a selection pattern and q has absolute value at most one on every prefix, since each completed interval has q-mass one.

For h_k=x large the length to the next threshold is O(sqrt(x/log x)): p_i is comparable to p_x for the first C/p_x successive indices, which are o(x), and a sufficiently large C crosses the next threshold. Therefore all the probabilities in one interval at x, including its preceding boundary value, are comparable, and s_k=1+O(p_x) by the two endpoint overshoots. In particular q_i≤C p_i and |q_i−p_i|≤C p_i² uniformly, with a constant absorbing finitely many initial intervals.

Write a_i=1_A(i), X_i=a_i−q_i, b_i=q_i−p_i. For all deterministic choices of the selected integers, finite summation by parts against the nonincreasing p gives (a*p)(t)=(p*p)(t)+O(1) from the prefix bound. The same argument works against p². The elementary convolution bound (p*p)(t)=O(log(t+2)) follows by arcsine integral comparison; (p*p²)(t)=O(1) follows by splitting at t/2, using Σ_{i≤t}p_i²=O(log²(t+2)) and Σ p_i=O(sqrt((t+1)log(t+2))). Hence the convolution of |X| with |b|, and that of |b| with itself, are uniformly O(1). Since e=X+b, it suffices to prove the local quadratic estimate for X*X.

## A finite family of local quadratic forms

Take dyadic N, B=ceil(log(8N)), J=ceil(N^(1/10)), with N≤max(n,d)<2N. In the B targets t_j=n+jd ignore t_j<N temporarily; this loses at most j=0. The retained targets are ≤2N(B+1). Trim both indices i of X_i to i≥J. For each such t_j the discarded portion is O(1), deterministically. Indeed the high partners t_j−i for i<J belong to an interval of length J+1 with total p-mass O(J sqrt(log N/N))=o(1) and total a-mass O(1) by prefix discrepancy. The terms in (a+q)*(a+q) on this strip containing a bounded low coefficient and a high selected point therefore cost O(1). Terms containing a high q cost O(J sqrt(log N/N)).

Remove also pairs of indices lying in the same physical selection interval C_k. If i+j=t and i,j belong to the same such interval, that interval contains t/2 in its closed real span. At most one qualifies. The absolute contribution is bounded by the total of (a_i+q_i)(a_j+q_j) over the interval squared, at most four. Thus these comparisons cost O(√B) in the Euclidean norm of the vector. We seek a bound O(log N) for its remaining centered vector, simultaneously for all n,d at this scale.

For a unit vector w on the retained target coordinates, denote its scalar product with that remaining vector by Z. Independently give each physical selection interval a fair binary label. Let Z_σ be the ordered cross contribution using i in label 0 and y in label 1. For every fixed realization of A, E_σ Z_σ=Z/4, since each ordered distinct-interval pair has probability 1/4 of meeting that orientation.

## Concentration after the random split

Fix the split. Conditional on the selections of label 0, write

    L_y = Σ_j w_j X_{t_j−y}    (only trimmed label-0 indices enter).

Set L_y=0 when y<J, and use only label-1 intervals for y. The independent centered summands comprising Z_σ are L_{Y_C}−Σ_{y∈C}q_y L_y, with Y_C the selection in C. Each such sum uses its full original q distribution, including when J cuts a physical interval.

Here is the good event used for this conditioning. Simultaneously for all d≤2N, partition each residue modulo d into consecutive cells of B indices in its progression. Require at most T=620 selected label-0 values ≥J in each such cell. Distinct specified positions have joint inclusion probability at most the product of q_i: in the same physical selection interval two distinct positions cannot both occur, while different intervals are independent. The probability of failure, uniformly in the split, is at most

    2N B^T Σ_{i≥J} q_i^(T+1)
      = O(N B^T J^(-(T−1)/2)(log J)^((T+1)/2)) = O(N^(-25))

for sufficiently large N by integral comparison. This is a bound for the label-0 selections alone and does not condition label 1.

Every translated run of at most B successive values in one residue meets at most two indexed cells. Consequently Σ_j |X_{t_j−y}|, restricted as above, is at most 2T+B sup_{i≥J}q_i=O(T) on the good event. Then |L_y|≤O(T) and |L_y|²≤O(T)Σ_j w_j² |X_{t_j−y}| by Cauchy–Schwarz. The sum of the conditional variances is bounded by O(T) times

    Σ_j w_j² Σ_y q_y (a_{t_j−y}+q_{t_j−y}) = O(log N),

where the inner sum may be taken over all indices of any completion of the label-0 selections. The deterministic convolution bound for a*p and q≤C p proves the estimate. This use of a completion only bounds nonnegative quantities and leaves the remaining selections independent. Bernstein's inequality at K log N, with a sufficiently large fixed K, makes the conditional two-sided failure probability O(N^(-18)). Including the probability of the bad label-0 event keeps the same asymptotic upper bound. It is uniform in the split and w.

The transfer back to the unsplit quadratic form is elementary. On the whole finite scale |Z_σ|≤N³ for sufficiently large N, since there are O(B) targets of size O(NB), with each coefficient bounded in modulus by one. If |Z|>8K log N then E_σ |Z_σ|≥|Z|/4>2K log N, so Pr_σ(|Z_σ|>K log N)≥K log N/N³. Averaging in A shows Pr(|Z|>8K log N)=O(N^(-15)). Union bound over O(N²) choices of n,d and the ≤5^B half-net of unit directions. These probabilities are summable on dyadic scales. Net duality now gives, almost surely for all late scales,

    Σ_{j<B, t_j≥N} [(e*e)(t_j)]² ≤ C log²(8N).

Applying this first with d=1 and starts in [N,2N) gives the pointwise envelope |(e*e)(t)|=O(log(t+2)), valid also at small t after enlarging the constant. This includes the possible omitted first coordinate for arbitrary d. A local block now satisfies the particularly useful normalized estimate Σ_{j<B} [(e*e)(t_j)/log(t_j+2)]²=O(1): all included terms have logarithm at least log N and any omitted initial term costs O(1).

## From logarithmic blocks to every progression

For a progression of H terms, its first ceil(√H) indices cost O(√H) by the pointwise envelope. From then on its starting terms are ≥√H, so the above local blocks have length at least a constant times log(H+2). Tile the remaining progression in its index j into complete such blocks and at most one partial last block. Each costs O(1) in the normalized sum of squares (by nonnegativity for the partial block). This proves (1).

Finally the registered finite mixed convolution estimate also follows here directly from the bounded prefix discrepancy. Thus r_A(t)=(p*p)(t)+(e*e)(t)+O(1), while (p*p)(t)∼(π/4)log t. The same A has uniform moving mean-square logarithmic asymptotics for the ordered counts as well. The pointwise o(log n) quadratic bound of H2 remains the unresolved step. This is a research proof; the theorem above has no kernel receipt here.
