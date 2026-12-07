# Positive integer parameters for all two-active ordinary graphs

The [complete two-active classification](Two-active-complete-classification.md) has an integral formulation. Its positive ordinary graphs are exactly the blowups of the explicit sixteen-site graph with **ten fibres of size \(k\)**, **four fibres of size \(i\)** and **two fibres of size \(k+i\)**, where \(k,i\) are arbitrary positive integers. Here \(k=nx/2\), \(i=n(t-x/2)\). The four isolated outer sites are nonempty because each contains its designated landmark. The two internal blocks of the passive phase are nonempty; hence so are the ten size-\(k\) sites.

For these graphs,
\[
 n=12k+6i,\qquad \delta=n/3=4k+2i,\qquad
 \alpha=\max(4k+2i,3k+3i),\qquad \chi=4 .
\]
The order is even. The exact minimum number of edges in a set of \(n/2\) vertices, with no rounding, is
\[
                    2k^2+3ki .
\]
The [quadratic endpoint proof](Two-active-passive-split-sixteen.md) gives the lower bound for every fractional half, and its attaining selection consists entirely of full fibres. The normalized optimum is at most \(1/64\); equivalently
\[
          (12k+6i)^2-64(2k^2+3ki)=4(2k-3i)^2.
\]
Equality holds precisely when \(k:i=3:2\). The smallest positive member \(k=i=1\) has order 18, degree 6, and minimum 5 edges in a nine-vertex set. The smallest maximizer \(k=3,i=2\) has order 48, degree 16, and minimum 36 edges in a 24-vertex set.

For the converse, the local sixteen-site adjacency definition gives a triangle-free maximal graph, and each site's neighbor total is \(4k+2i\). Choose one vertex from each of the four isolated outer fibres and each of the two undivided outer fibres. They induce precisely the six off-diagonal outer edges; each vertex sees exactly two of these landmarks. Hence these are actual tight six-landmark examples for every positive pair. The scale \(nh=k-i\) realizes each sign of \(h\).

The auxiliary checker below imports only the finite template. Exhausting its independent sets yields just the two maximal coefficient pairs \((4,2),(3,3)\) in \((k,i)\). It also rules out a three-coloring and exhibits a four-coloring. Once every site has positive weight, these facts lift immediately in both directions to the blowup. The template has sixteen distinct open neighborhoods, so the twin classes recover its sixteen fibres intrinsically. Both quotient vertices of quotient degree four have fibre size \(k\), making \(k\) and then \(i\) uniquely recoverable from the graph.

This family fails the second neighborhood property on the displayed six landmarks. It is distinct from the [third-but-not-fourth neighborhood family](Extremal-D3-separators.md), which also has a sixteen-site template and worst normalized half energy \(1/64\).
