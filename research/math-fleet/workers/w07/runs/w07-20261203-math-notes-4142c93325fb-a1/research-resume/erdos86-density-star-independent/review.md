# Independent audit of the 60-dimensional single-star example

**Verdict.** The specified graph is spanning and \(C_4\)-free in \(Q_{60}\), has mean degree \(483/16>30\), and has \(D=65\cdot2^{56}>0\). Every feasible nonidentity single-star replacement decreases the edge count or, at equal edge count, increases \(D\). This refutes the proposed implication from at-least-half density and single-star optimality to \(D\le0\). It leaves the original asymptotic Erdős problem open.

The construction reviewed is [the author's manuscript](../erdos86-density-star/counterexample.md), including its growing-dimension family. The [independent checker](verify.py) uses only Python's standard library. It validates the finite core and coordinate design, enumerates the signed face incidences in normalized coordinates, and independently aggregates the degrees over all \(2^{60}\) centers with exact multiplicities. The proof of star optimality below applies to every center and every possible replacement.

## Edge rules and square-freeness

Write vertices as \((x,z,y)\), where the three strings have lengths \(52,4,4\). The core's missing direction is \(M_t(z)\), \(t=\operatorname{parity}(y)\). Each table gives an undirected matching. In each of its 24 coordinate squares precisely one edge is missing. The missing directions of the two tables differ at each of the 16 core vertices. These finite checks give three retained core directions and a unique maximum feasible core star. Selecting the missing direction would conflict with each of the other three.

In the 15 dense \(y\)-fibers, the \(i\)-direction in \(x\) is present when the parity of \((x,z)\) excluding \(x_i\) is even. A change of any other horizontal bit reverses its status. Hence every \(xx\) or \(xz\) square has exactly one edge in at least one of its two directions. Squares touching an outer \(y\)-direction also have this property in every fiber, because that direction uses the parity of all bits except its own. A square with exactly one edge in one direction cannot be full, empty or opposite-only.

At \(y=0\), the old directions are partitioned into thirteen four-coordinate groups. The translates of \(\{0,1,3,9\}\) modulo 13 give each unordered group pair a unique block. Give these four offsets labels \(0,1,2,3\). At any fixed center normalize a direction's label by XOR with the active label in its group, which includes the shared shift \(\operatorname{parity}(z)\). Flipping a bit in group \(j\) translates the active label in group \(i\) by the label of \(i\) in their common block. It leaves the selection unchanged in its own group. Across a core-bit flip every active label is XOR-shifted by 1.

It follows that two differently grouped normalized directions conflict exactly when both are the two labels given by their common block. Two siblings never conflict. The blocks form thirteen disjoint four-cliques in the 52-direction conflict graph. The current zero-labelled directions have precisely one entry per block, so the current \(xx\) squares are all \(C_4\)-free and every feasible new old-direction set has size at most 13. Each \(xz\) square has at most one \(x\)-edge since the two active labels on opposite core levels differ. This covers every square of \(Q_{60}\), and any four-cycle in a cube is a coordinate square.

## Arbitrary replacements, including outer directions

At a center \(v\), call two directions conflicting when both opposite edges of their coordinate square are present. After deleting the current star, a proposed star is feasible exactly when it contains no conflicting pair. All squares that could become full contain \(v\).

In a dense fiber let \(A\) be the currently selected \(x\)-directions. The other \(x\)-directions conflict pairwise. Each of them also conflicts with all three currently retained core directions. Indeed its \(x\)-edge is present after a core-bit flip, and the core edge is present after the \(x\)-bit flip because core status is independent of \(x\). Introducing any omitted \(x\)-direction therefore allows at most \(|A|+2\) horizontal edges. Avoiding all omitted \(x\)-directions leaves a unique way to attain \(|A|+3\), namely the current horizontal star. In the sparse fiber the two independent upper bounds 13 and 3 give capacity 16, attained by the current star.

Now consider introducing any currently omitted outer direction \(j\). Distinct omitted outer directions conflict with one another because flipping a different outer bit reverses each one's status. Thus at most one omitted outer direction can be introduced. For each core direction selected at \(v^j\), the opposite core edge lies in the neighboring fiber and the opposite \(j\)-edge is present after the core-bit flip. Therefore \(j\) rules out all three core directions selected at \(v^j\). The sole potentially available core direction, \(M_{1-t}(z)\), is currently selected at \(v\).

- At a sparse center the horizontal capacity falls from 16 to at most \(13+1=14\).
- At a dense center, choosing that sole remaining core direction rules out every omitted \(x\)-direction. Omitting the core direction instead permits at most one originally omitted \(x\)-direction. Either way the horizontal capacity is at most \(|A|+1\), two below the original \(|A|+3\).

Even retaining every old outer edge, the single new outer edge cannot compensate. If no omitted outer direction enters, the horizontal upper bounds instead imply that total cardinality can tie only if every old outer edge is retained and horizontal cardinality also ties. In a dense fiber the tie forces the identical star.

In the sparse fiber every horizontal neighbor has horizontal degree 16. Its outer degree is the same for every horizontal neighbor of the given center, since any horizontal flip complements all four outer statuses and leaves \(y\) unchanged. Let their common total degree be \(s\). Exchanging \(t>0\) old horizontal edges for \(t\) new ones therefore changes \(\sum_w\binom{\deg(w)}2\) by \(t(s-(s-1))=t\). The center's degree and total edge count stay fixed. The face identity \(D=\binom{60}2 2^{58}-59|E|+\sum_w\binom{\deg(w)}2\) shows that \(D\) strictly increases. This proves the claim even when other incidences of an affected neighbor belong to a different fiber.

## Two independent normalizations

All empty and opposite-only squares lie in the sparse fiber. At any center in it, enumerate the two normalized labels in the \(xx\) plane. For groups \(i,j\), the two \(i\)-edge indicators are \([a=0],[a=A_{ij}]\), with \(A_{ii}=0\) for siblings, and the two \(j\) indicators are the corresponding pair for \(b\). Over the \(\binom{52}2\) direction pairs this gives 429 empty and 117 opposite-only incidences. In each \(xz\) plane, exactly two directions per four-label group are inactive at both core levels. For the missing core direction they contribute 26 empty incidences; for the three present ones they contribute 78 opposite-only incidences. All \(zz\) faces have three edges. Dividing by the four corners of each face gives

\[
\#\mathrm{empty}=455\,2^{54},\qquad
\#\mathrm{opposite}=195\,2^{54},\qquad
D=65\,2^{56},\qquad D/2^{60}=65/16.
\]

Independently, conditional on the parity of \((x,z)\), a uniform \(x\) is still uniform because the parity of \(z\) is balanced. The dense \(x\)-degree has the binomial law with parameters \(52,1/2\) (either the weight of \(x\) or its complement), independent of that parity. For \(y\) of weight \(c\) the outer degree is \(c\) or \(4-c\), each with probability \(1/2\). Thus the mean degrees of the sparse and dense fibers, including outer edges, are 18 and 31. The full mean is \(483/16\), giving \(483\cdot2^{55}\) edges against the half-cube threshold \(480\cdot2^{55}\).

For a further check the face identity says \(D/2^{60}=\tfrac12\mathbb E[(\deg-30)^2]-60/8\). The centered second moment in the sparse fiber is \(148\), and in a dense fiber it is \(14+(c-2)^2\). Summing \((c-2)^2\) over the 15 nonzero strings \(y\) gives 12. Thus the full centered second moment is \((148+15\cdot14+12)/16=370/16\), again giving \(65/16\).

## The growing-dimension family

Take \(g=2^m\ge16\) old groups with four coordinates each, the same four core bits and \(m\) outer bits. For offsets \(0,1,4,6\), the six positive differences are \(1,4,6,3,5,2\). Thus the twelve ordered nonzero differences are \(\pm1,\ldots,\pm6\); they stay distinct modulo \(g\) since any difference between two of them has absolute value at most 12. Each ordered pair of groups therefore lies in at most one translate. Every normalized group-label \((i,a)\) lies in exactly one translate, whose origin is \(i-\mathrm{offset}(a)\). The \(g\) translated four-cliques thus cover the \(4g\) directions without overlap. For group pairs lying in no common translate, setting both coefficients to 1 adds a conflict between normalized labels \((1,1)\). These extra edges preserve the clique upper bound \(g\) and introduce no conflict between current zero labels. Consequently the sparse old star is feasible, of exact degree \(g\), and maximum at every center.

The sparse horizontal degree is \(g+3\) and the dense mean horizontal degree is \(2g+3\), since the dense selection keeps half the \(4g\) old directions on average. The sparse horizontal dimension is \(4g+4\). Its regular-graph face identity gives

\[
\frac{D_{\rm sparse}}{2^{4g+4}}
=\frac{(4g+4-2(g+3))^2-(4g+4)}8=\frac{g(g-3)}2.
\]

All other faces contribute zero signed deficit as in the 60-dimensional example. For the star proof, admitting one omitted outer direction reduces the sparse horizontal capacity from \(g+3\) to at most \(g+1\); at a dense center the drop is from \(|A|+3\) to at most \(|A|+1\). All omitted outer directions still form a clique, so these drops cannot be recovered. If no omitted outer is admitted, a tie keeps all outer edges. The dense horizontal maximizer is unique, and all sparse horizontal neighbors have the same total degree even for \(m\) outer bits. A nontrivial tie therefore raises \(D\) in the sparse fiber by the number of exchanged edges.

Exactly one of the \(2^m=g\) outer fibers is sparse. For \(n=4g+4+m\), the mean degree and signed deficit per full-cube vertex are

\[
\frac{g+3+(g-1)(2g+3)}{g}+\frac m2=\frac n2,\qquad
\frac{D}{2^n}=\frac{g-3}{2}.
\]

Hence \(D/(n2^n)=(g-3)/(2(4g+4+\log_2 g))\longrightarrow1/8\). A uniform bound \(D\le Cn2^n\) on this class would therefore require \(C\ge1/8\). The construction gives a lower bound on such a constant, leaving its existence open.
