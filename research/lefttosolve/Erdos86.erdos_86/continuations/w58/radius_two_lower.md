# A square-free construction with high degree on every site of one radius-two ball

For every \(n\ge2\) and every specified cube vertex there is a square-free spanning subgraph of \(Q_n\) whose degrees throughout the closed geometric ball of radius two about that vertex are at least
\[
 \frac{13}{20}n-3-\sqrt{2n\log n}.
\]
The degree outside that ball is unconstrained. In particular the limiting extremal radius-two minimum degree fraction is at least \(13/20\). Here and below \(\log\) is natural.

Translate the specified vertex to the origin, identify sites with coordinate subsets, and retain edges only between levels zero and one, one and two, or two and three. Partition the axes into \(R,M\) with \(|R|=\lfloor13n/20\rfloor\). Retain exactly the root edges in \(R\). For each pair \(i,j\), an arc \(i\to j\) means retaining the edge \(\{i\}\)--\(\{i,j\}\). Choose the pair states independently. On a same-class pair take a uniformly random single orientation. On a mixed pair use these probabilities.

| Mixed state | Meaning | Probability |
|---|---|---:|
| 0 | Only \(R\to M\) | \(49/182\) |
| 1 | Only \(M\to R\) | \(13/182\) |
| 2 | Both arcs | \(120/182\) |

The two mixed arc marginals are \(13/14\) for \(R\to M\) and \(19/26\) for \(M\to R\). With \(r=13/20,\ m=7/20\), the limiting singleton degree fractions are \(r/2+m(13/14)=13/20\) and \(r(19/26)+m/2=13/20\).

## Edges into a triple

For each triple choose which of its three incident pair sites send edges to it. A choice is *legal* when, at any singleton with both arcs to the other two labels, at least one of the two corresponding pair-to-triple edges is omitted. Make the random choices for distinct triples conditionally independent given all pair states.

For a one-class triple, use a uniformly random largest legal set. In a cyclic tournament all three pair sites are allowed. In a transitive tournament choose which of the two edges from pair sites containing the top singleton to omit, uniformly. Conditional on any one given arc, its pair-to-triple retention probability is \(3/4\). Of the four orientations of the remaining two pairs, one is cyclic, one is transitive with its top outside the fixed pair, and two are transitive with the top in that pair. The four conditional probabilities are \(1,1,1/2,1/2\).

For a mixed triple name the two labels of the same class \(A,B\), ordered so that their arc goes \(A\to B\). The remaining label is \(C\). Index the row by the cross state of \(AC\) and the column by the cross state of \(BC\). A mask uses bit 1 for retaining the pair-to-triple edge from \(AB\), bit 2 for \(AC\), and bit 4 for \(BC\). One entry written as a distribution is resampled independently at each relevant triple.

| \(A,B\in R\) | State 0 | State 1 | State 2 |
|---|---:|---:|---:|
| State 0 | 6 | 4 with probability \(1/3\), otherwise 6 | 6 |
| State 1 | 2 | 2 | 5 |
| State 2 | 6 | Uniformly 2 or 4 | 5 |

| \(A,B\in M\) | State 0 | State 1 | State 2 |
|---|---:|---:|---:|
| State 0 | 2 | 4 | 5 |
| State 1 | 2 | 6 | 6 |
| State 2 | 2 | 6 | 5 |

Every mask in these tables passes the three singleton legality tests. A square based at the origin is broken by a missing root edge unless both directions are in \(R\), where their single orientation already breaks it. A square based at a singleton is broken by the triple legality rule. Every remaining geometric square uses an edge to level four or higher and is broken. These observations hold for every realization of the choices.

## Computing the five pair-site degree means

Let \(p=(49,13,120)/182\). For \(g\in\{R,M\}\), write \(K_g(a,b;j)\) for the probability that the table for class \(g\), row \(a\), column \(b\), retains edge \(j\) for \(j=AB,AC,BC\). Put \(w_R=r,w_M=m\). For a same-class pair in \(g\), condition on its orientation. With a uniformly sampled third label in the limiting proportions, its retention probability is
\[
 w_g\frac34+(1-w_g)\sum_{a,b}p_a p_b K_g(a,b;AB).
\]
For a mixed pair in state \(c\), it is
\[
 \frac12\sum_g w_g\sum_b p_b
       \bigl(K_g(c,b;AC)+K_g(b,c;BC)\bigr).
\]
Indeed the third label determines the majority class; the fair orientation within that class places the preselected mixed pair in the \(AC\) or \(BC\) position with equal probabilities. The remaining cross state is independent.

| Fixed pair type or state | Exact retention probability |
|---|---:|
| \(RR\) | \(8871/13520\) |
| \(MM\) | \(2589/3920\) |
| Only \(R\to M\) | \(14549/21840\) |
| Only \(M\to R\) | \(367/560\) |
| Both mixed arcs | \(9591/14560\) |

All five exceed \(13/20\). The finite replay uses integer cross-multiplication, checks all 20 positive-probability masks on the 18 mixed states, and enumerates both legal choices in each relevant transitive same-class state. The certificate consists of the two displayed tables and the probability calculation.

## Simultaneous degree concentration

For a singleton the outgoing indicators at distinct other labels are independent. For a fixed pair \(\{i,j\}\), condition on its entire pair state. For each third label \(k\), the indicator for the edge \(\{i,j\}\)--\(\{i,j,k\}\) uses only the two independently sampled pair states \(ik,jk\) and the triple's private coin. These inputs are disjoint for different \(k\). Thus the outgoing indicators are conditionally independent even though degrees at different sites may be correlated.

Passing from the limiting mixture to \(n\) times that mixture costs at most one in the mean from rounding \(|R|\), since both single-class conditional probabilities lie in \([0,1]\). Deleting the at most two already fixed labels costs at most two more. The expected outgoing degree is consequently at least \(13n/20-3\) in every singleton and pair state. The lower-level incident edges can only increase the degree. Hoeffding's inequality with deviation \(\sqrt{2n\log n}\) for at most \(n\) independent indicators bounds each site's lower-tail probability by \(n^{-4}\), including after averaging over the conditioned pair state. There are at most \(n^2\) singleton and pair sites for \(n\ge2\). The union bound gives total failure probability at most \(n^{-2}<1\), while the origin's degree \(\lfloor13n/20\rfloor\) meets the same bound deterministically.

The construction is local. The highest retained level is three, so the full graph has vanishing cube edge density as \(n\) increases. The concentration proof and finite tables have not been kernel-checked in Lean.
