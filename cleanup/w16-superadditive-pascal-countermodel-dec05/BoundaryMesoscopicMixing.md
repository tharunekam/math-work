# Mesoscopic one-sided mixing at the arbitrary-pin polarization boundary

Independent cleanup generation 7. This is a graph-specific consequence of the three arbitrary-pin caps in BoundaryPinSharpOrder.md, not a theorem about the diagonal Ramsey limit. It extends BoundarySpectralStability.md and BoundaryUniformDegrees.md by allowing a set of only p vertices on one side of the mixing estimate.

## Exact finite incidence variance

Let A,B be a partition of the vertex set of a red/blue complete graph, M=|A|>0, L=|B|<=p, with every distinct pair in A having total red codegree at most p. Put t=p-L. Let H denote red adjacency on A; d_i=sum_{w in A} H(i,w), m_i=number of blue edges from i to B. For every nonempty S subset A, s=|S|, set

    a_w = sum_{i in S} H(i,w),   D_S=sum_{i in S} d_i,
    U_S=sum_{i in S} m_i.

Then the exact estimate is

    sum_{w in A} (a_w-D_S/M)^2
       <= D_S+t*s*(s-1)+2*(s-1)*U_S - D_S^2/M.       (1)

Proof: the red codegree in A of distinct i,j is at most p-(L-m_i-m_j)=t+m_i+m_j. Expanding the square of the incidence count and summing over w gives sum_w a_w^2 = D_S + sum_{i,j in S, i!=j} codeg_A(i,j), which is bounded above by D_S+t*s*(s-1)+2*(s-1)*U_S. Also sum_w a_w=D_S by symmetry. Subtract D_S^2/M. This is finite and uses only pair codegree consistency, not random graph assumptions.

For any nonempty T subset A, Cauchy–Schwarz gives

    |sum_{i in S,w in T} H(i,w) - |T| D_S/M|
       <= sqrt(|T| * RHS(1)).                       (2)

Here S,T may overlap. Unlike the previous global spectral discrepancy, this bounds the variance separately for each S and exploits its own cross-miss count.

## Mesoscopic stability

Consider a sequence satisfying the three arbitrary-pin caps with N(log p)^2/p^3 -> c>0, L/p -> lambda and lambda+4c=1, p->infinity. Natural logarithms are used. The earlier written proofs give M~N, t~4cp and d~sqrt(tM), where d is the average internal red degree. By BoundaryUniformDegrees.md, there is a common good set G subset A with |A minus G|=O(p log p) such that d_i/d=1+o(1) uniformly on G and m_i<=p/log p on G: remove the lower-degree exceptions from its sampling bound and the high-cross-miss exceptions from its O(p^2) aggregate bound. Its pointwise upper bound supplies the remaining upper-degree estimate.

For every nonempty S subset G with s>=p, uniformly over such S,

    D_S=(1+o(1))*d*s,   U_S<=s*p/log p.

In (1), the first term divided by t*s^2 is O(d/(t*s))=O(1/log p), since d/t~sqrt(M/t) is asymptotic to p/(2 log p). The cross term divided by t*s^2 is O(1/log p). The positive t*s*(s-1) term divided by t*s^2 tends uniformly to 1; the negative D_S^2/M term divided by t*s^2 also tends uniformly to 1. Nonnegativity of the left side therefore proves

    sum_w (a_w-D_S/M)^2 = o(t*s^2)                 (3)

uniformly. The same argument works for all S subset G with s/(p/log p) tending uniformly to infinity. Since M(D_S/M)^2~t*s^2, for each fixed epsilon>0 the proportion of vertices w whose count a_w differs from D_S/M by more than epsilon D_S/M is o(1), uniformly over S. This follows directly by counting the squared deviations.

In particular for each fixed delta>0 and every such S and T subset A with |T|>=delta M,

    sum_{i in S,w in T} H(i,w)
       = (1+o(1))*(d/M)*|S|*|T|                  (4)

uniformly: (2) divided by (d/M)s|T| is o(sqrt(M/|T|))=o(1), and D_S/(ds)->1.

If lambda=0, m_i<=L=o(p) automatically for every row, and the previous uniform upper degree estimate holds even outside G. In that special case one may also take all S whose fraction of lower-degree exceptional rows tends uniformly to zero; their average degree is then asymptotic to d. No claim is made for arbitrary all-exceptional sets.

## Scope

This proves relative one-sided mixing for p-sized subsets of the common good set, rather than only for two linear-sized sets. It does NOT establish mixing when both sets have p vertices, exclude the last forbidden blue rectangle of p by p+2, prove a sharper asymptotic coefficient, or transfer arbitrary pins to genuine clique pins. The error in (3) only excludes a positive fraction of zero-neighbor vertices, not a set of size p+2, whose proportion tends to zero. Both exact parent obligations remain open.

## Evidence

The standalone JavaScript replay checks the exact incidence sum, second-moment bound, scaled variance identity and scaled variance bound for every nonempty S subset A in every labeled simple graph of orders 2–6, taking p at least L and the maximum actual total red codegree over A. It does not claim those small graphs satisfy the full pin constraints. Execution: 33,866 graphs; 782,754 subsets; 3,131,016 assertions; zero failures. The mathematical proof, not those tests, supplies (1)–(4). The accompanying Lean draft checks only the finite scaled-variance identity and scalar budget transfer; no compiler acceptance is claimed until its separate hosted check completes. No local Lean installation or parallel subagents were available.
