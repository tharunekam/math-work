# Uniform cross-degree and exceptional-row bounds for the arbitrary-pin boundary

Disjoint continuation of BoundarySpectralStability.md (generation 6, w16-uniform-degree-20261205t1959z). The original Ramsey target and foreground branch are unchanged. This is a written theorem for the three arbitrary-pin caps defined in BoundaryPinSharpOrder.md; it is not a claim about the genuine Ramsey numbers.

Let A,B be the degree classes from MinorityPolarization.md, with M=|A|>=L=|B|, each vertex of A of red degree <=(N-1)/2 and each vertex of B of blue degree <=(N-1)/2. Write H for red adjacency in A, d_u for its row degrees, D=max d_u, and x_v for the blue degree into A of v in B. Write m_u for the blue degree of u into B, and X=max x_v (zero if B is empty). The mixed cap implies that no pair of vertices has simultaneously at least p common red and at least p common blue neighbors. As before, every distinct pair in A has total red codegree at most p.

## 1. Uniform quantile bound from actual sampling

Let U be any nonempty subset of A, |U|=h>2p+1, and choose an integer K with p<=K<=M. Then at most K-1 vertices u in A have red degree into U strictly below

    t(U) = h (K-p+1)/K [1-((2p+1)/h)^(1/p)].       (1)

Indeed, if at least K such vertices exist, take a set S of K of them and sample p distinct pins uniformly from S. At most 2p+1 vertices of U are nonadjacent in red to all pins (including the possible pins themselves). For w in U let a_w count its red neighbors in S. The probability w has no red neighbor among the sample is choose(K-a_w,p)/choose(K,p), at least max(0,1-a_w/(K-p+1))^p by the product formula (including zero when the numerator is zero). Convexity and Jensen imply that the mean of these probabilities over U is at least max(0,1-mean(a_w)/(K-p+1))^p. Since sum a_w equals the red incidence count from S to U, solving gives mean red degree from S to U at least t(U), contradicting the strict choice of S. No randomness assumption on the graph is involved.

Put t=t(A). If t>1, the internal ordered red codegree sum at each u is sum_{w in N_R(u) intersect A}(d_w-1). At most K-1 terms can come from vertices with d_w<t. Since all summands are nonnegative, this sum is at least (d_u-K)(t-1) even when d_u<K. The total ordered red codegree budget is p(M-1). Consequently

    D <= K + p(M-1)/(t-1).                            (2)

This yields a uniform maximum-degree bound, not merely a bound on the mean or variance.

## 2. A uniform cross-degree cap

Fix v in B, let Z be its blue neighbors in A, x=|Z| and U=A minus Z. Put q=number of u in A with fewer than p red neighbors in U. For each of the M-q other u, the red codegree of u and v is at least p, so their blue codegree is at most p-1. The blue common neighbors in Z are exactly x - 1_{u in Z} - deg_R(u,Z), so deg_R(u,Z)>=x-p. Summing over the M-q vertices and using symmetry of H gives

    (M-q)(x-p) <= sum_{u in A} deg_R(u,Z)
                = sum_{w in Z} d_w <= x D.           (3)

The inequality remains true when x<p. If t(U)>=p, (1) gives q<K. Hence if M-K-D>0,

    x <= p(M-K)/(M-K-D).                             (4)

For (4), when x<=p it holds immediately; otherwise (3) implies (M-K)(x-p)<=x D. The cap is uniform over minority vertices.

## 3. Pointwise consumption of the codegree budget

For u in A, each of its L-m_u red neighbors v in B has at least M-1-X other red neighbors in A. Add those ordered pair incidences to the internal lower bound of Section 1:

    (d_u-K)(t-1)+(L-m_u)(M-1-X)<=p(M-1).

Equivalently for t>1,

    d_u <= K + [p(M-1)-(L-m_u)(M-1-X)]/(t-1).        (5)

In particular a typical row cannot spend the entire p-codegree budget on internal edges: the red cross-neighbors already use up nearly L units.

## 4. Consequences at positive order coefficient

Suppose p tends to infinity and N(log p)^2/p^3 tends to c>0. Use natural logs. The earlier polarization proof gives L<=4(p+1), M~N. Set K=ceil(p log p), so p<=K<=M eventually. For any U with |U| between M/3 and M, (1) gives t(U)=(2+o(1))|U| log p/p uniformly: log(|U|/(2p+1))=(2+o(1))log p and 1-exp(-z)~z uniformly for the resulting z tending to zero. Thus t~2M log p/p, K=o(t), and (2) implies D=O(p^2/log p), D/M=O(log p/p).

For each v in B, x_v<= (N-1)/2, so |U|>= (M-L+1)/2>=M/3 eventually. In particular t(U)>>p uniformly, and (4) applies. Since K/M=o(log p/p), it yields the improved cross-degree bound

    max_{v in B} x_v <= p+O(log p),
    total blue cross-edge count <= L(p+O(log p))=O(p^2).       (6)

The constants in these asymptotic statements may depend on the positive limiting c. In contrast, the earlier cross-density argument only gave o(pM). Now at most O(p^2) majority vertices have even one blue edge to B, and at most O(p log p) have m_u>p/log p.

If additionally L/p tends to lambda and lambda+4c=1, then t^2/(Mp) tends to 4c. From (5), uniformly over all majority rows,

    d_u/t <= 1 + m_u/(4cp) + o(1).                    (7)

To see this, divide (5) by t, use K/t=o(1), M-1-X=M(1-o(1)), L=O(p), and t(t-1)/(Mp)→4c. The errors are uniform since m_u<=L. Together with (1) on U=A and the cross-miss bound (6), this shows that all but O(p log p) majority rows satisfy d_u/t=1+o(1), with uniform error over those rows. If lambda=0, (7) also gives the uniform upper bound for every majority row, since m_u<=L=o(p).

The result strengthens spectral stability by deriving a pointwise degree budget and a uniform cross-minority degree cap without assuming equality for (6). It does not imply the needed relative mixing for p-sized subsets or establish a strict upper coefficient. The proof uses arbitrary, not monochromatic, pin sets; it cannot be transferred to genuine extremal Ramsey graphs without a new hypothesis. No claim of convergence or value for Erdős 77 is made.

## Verification

The exact standalone JS replay checks the finite incidence inequalities (3) and (5) before division, together with the actual degree-quantile count on every labeled simple graph of orders 2–6, with the effective p chosen to satisfy the pair codegree conditions. It uses the actual degree quantile and actual q, not a claim that the small graphs all satisfy the three pin caps. Executed during this run: 33,866 graphs, 145,346 quantile cases, 56,666 cross cases, 374,430 row cases, 576,442 successful assertions. The elementary written sampling argument, not these finite tests, establishes the general conclusion. The three scalar Lean steps in UniformDegreeAlgebra.lean are a new draft for a separate pinned hosted check; no kernel acceptance is claimed yet. No local Lean or parallel subagent was available. The separate previous PolarizationAlgebra.lean passed its pinned hosted run 47545410271; the exact source blob and job evidence are recorded in polarization-receipt.json. This does not verify the new asymptotic theorem.
