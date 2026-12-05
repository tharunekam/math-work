# The half-density bound for bounded-read Boolean rows

Let \(G\) be a square-free spanning subgraph of \(Q_n\). Its direction-\(i\) indicator \(f_i\) is a function of the other \(n-1\) bits. A read-\(k\) formula is a rooted binary tree with arbitrary two-input Boolean gates, unary gates or constants, in which each input bit labels at most \(k\) leaves. The formula, the gates and the ordering of the leaves may change with \(i\) and \(n\).

**Theorem.** For each fixed \(k\ge1\) and \(\varepsilon>0\), the number of rows that admit a read-\(k\) formula and have mean greater than \(1/2+\varepsilon\) is bounded by a constant depending only on \(k,\varepsilon\). In particular, if all but \(o(n)\) rows admit such formulas, the asymptotic upper density is one half. The depth of the formulas and the degrees of their exact polynomials over \(\mathbb F_2\) may be unbounded.

We use the finite theorem of *bounded_degree_rows.md*: for every fixed \(D\) and \(\delta>0\), at most \(K(D,\delta)\) rows of any square-free graph can simultaneously have degree at most \(D\) over \(\mathbb F_2\) and mean greater than \(1/2+\delta\). A polynomial approximation below will be a pointwise subfunction. This keeps square-freeness after changing every row.

## A common set of coordinates

Remove any occurrences of a row's own bit by setting that bit to zero. Fix a total order on the coordinates. In every selected high row, give each transverse bit exactly \(k\) occurrences by successively adjoining a dummy occurrence with a gate that returns its original input. Label the occurrences of each variable \(1,\ldots,k\) in any order. Constants and unary gates can be absorbed into adjacent gates. The tree on the selected occurrences has binary branching after suppressing unary vertices. A leaf from a triple is its *outgroup* if the other two have a lower common ancestor.

Color every increasing quadruple of high directions by \(4k\) entries in \(\{1,2,3\}\). For each choice of a distinguished direction \(i\) in the quadruple, look in the tree for \(f_i\). For slot \(a\), take the three slot-\(a\) leaves from the other directions, and record the position of the outgroup in their coordinate order. Finite Ramsey's theorem yields, from sufficiently many high directions, a set \(W\) of any prescribed size \(m\) on which this color is constant.

Fix \(i\in W\). Color the selected leaves in its row tree by their occurrence slot and by whether their coordinate is before or after \(i\). There are \(q=2k\) leaf colors. Within one color every triple has its outgroup in the same relative position, because the distinguished row is in a fixed position in the quadruple. Consequently no node of the induced tree has two children each containing at least two leaves of this color. Otherwise choose two such leaves in each child. Omit the partner of the least selected leaf to make it the singleton outgroup of one triple, and omit the partner of the greatest leaf to make it the singleton outgroup of another. Their outgroup positions differ. This argument includes color classes of size less than four automatically.

Now freeze all coordinates outside \(W\). Retain the binary tree on the selected occurrences by replacing paths with only one selected descendant by their unary Boolean functions and absorbing them into the remaining gates. A selected subtree is allowed to compute a constant. All slices have the same induced leaf topology, even though their Boolean functions may differ.

## A polynomial subfunction on every slice

Call a node rich when its subtree contains at least two leaves of one color. For each fixed color the nodes rich in that color lie on one chain of ancestors, by the four-leaf observation. The union of the rich nodes is an upward-closed tree with at most \(q\) terminal nodes. It has at most \(q-1\) binary branch nodes. Its nodes with just one rich child lie on at most \(2q-1\) path segments, including a possible segment above the highest branch. A nonrich side subtree has at most \(q\) leaves, and a terminal rich node has at most \(2q\) leaves in its two children. If there is no rich node, the entire function depends on at most \(q\) variables.

On any of the segments, evaluate the formula from its lower end toward its output. Each transition takes a Boolean state \(s\) and some side input \(u\) comprising at most \(q\) distinct original bits. Write its truth table as
\[
 T(s,u)=A(u)s+B(u)\quad\text{over }\mathbb F_2.
\]
A reset occurs when \(A(u)=0\). If a reset is possible on a consistent assignment to the actual inputs, it has probability at least \(2^{-q}\) under uniform independent input bits. A transition that never resets has \(A=1\).

Fix \(L\ge1\). If a segment has more than \(L\) reset-capable transitions, discard the part before the last \(L\), initialize the retained segment with state zero, and require at least one of those \(L\) transitions to reset. Leave shorter segments intact. On a segment satisfying this requirement the retained computation agrees with the original independently of its discarded input state. If every truncated segment satisfies its requirement, the modified output agrees with the original output by evaluation up the tree. Multiply the modified output by the indicators of all these requirements. This gives a Boolean function \(g_i\le f_i\) pointwise.

The side chunks are disjoint as sets of leaf occurrences. Since one original variable has at most \(k\) occurrences, a chunk using at most \(q\) variables shares a variable with at most \(q(k-1)\) other chunks. From the \(L\) reset-capable transitions choose at least \(\lceil L/(1+q(k-1))\rceil\) disjoint supports by greedy selection. Their reset events are independent under the uniform input. A union bound over segments gives
\[
 \mathbb E(f_i-g_i)\le
 E_{k,L}:=(2q-1)(1-2^{-q})^{\lceil L/(1+q(k-1))\rceil}.
\]
This uses no independence of the running state from its side inputs and no independence across segments.

To bound the polynomial degree, fix every bit in every retained reset-capable chunk, across all segments, and call this set \(T\). It has size at most \(q(2q-1)L\). On each assignment to \(T\), every retained transition either is a fixed affine state map or sends \(s\) to \(s+B(u)\) with \(\deg B\le q\). A segment thus changes an input degree \(d\) to at most \(\max(d,q)\). Each terminal function has degree at most \(2q\), and at a branch a binary gate on its two child outputs has degree at most the sum of their degree bounds. Induction gives a degree bound of \(2q\) times the number of terminal rich descendants, at most \(2q^2\). This also bounds a segment reinitialized with zero. On the fiber of \(T\) all required-reset indicators are constants. Finally expand \(g_i\) in the indicators of the assignments to \(T\), each of degree at most \(|T|\). The global degree is at most
\[
 D=q(2q-1)L+2q^2.
\]
Identifications between repeated occurrences cannot increase a Boolean polynomial's multilinear degree.

## Density

It suffices to consider \(0<\varepsilon<1/2\). Choose \(L\) so \(E_{k,L}\le\varepsilon/4\) and choose an integer \(m>2K(D,\varepsilon/2)/\varepsilon\), with \(m\ge4\). Starting with at least \(R_4(3^{4k},m)\) high read-\(k\) directions gives a homogeneous \(W\) of size \(m\). Averaging over the fixed outside bits gives a slice whose mean edge density on \(W\) exceeds \(1/2+\varepsilon\). On this slice replace every row by its subfunction \(g_i\). Each is a function of the transverse bits, hence specifies undirected edges. The result is a subgraph of the slice and is square-free. Its density exceeds \(1/2+3\varepsilon/4\).

In this new graph every row has degree at most \(D\). The bounded-degree theorem bounds its density by \(1/2+\varepsilon/2+K(D,\varepsilon/2)/(2m)<1/2+3\varepsilon/4\), a contradiction. This proves the row-count bound. If only \(o(n)\) rows fail the formula restriction, they contribute \(o(1)\) to total density. Then let \(\varepsilon\) decrease to zero.

For read-once formulas \(q=2\), the explicit approximation has degree at most \(6L+8\) and misses at most \(3(3/4)^L\) of the row. Multiple uses of a given variable are governed by the dependency bound above.

## Sparse exceptional occurrences and approximation

The proof uses the read bound only between directions selected in the initial Ramsey set. Let \(R\) be the bound of the theorem. In any collection of \(h\) rows of mean greater than \(1/2+\varepsilon\), draw an undirected edge between two rows if either formula uses the other row's bit more than \(k\) times. The independence number is less than \(R\). On an independent \(R\)-set, give the selected variables their \(k\) slots and take the same homogeneous subset; all other variables are frozen in the proof. Thus the original contradiction applies. By Turán's theorem the number of such exceptional pairs is at least \(h(h-R+1)/(2(R-1))\) when \(h\ge R\). In particular \(o(n^2)\) exceptional incidences for any fixed \(k\) suffice for the asymptotic half bound.

The theorem is stable under a fixed, sufficiently small approximation error depending on \(k,\varepsilon\). Apply the construction for surplus \(\varepsilon/2\), including its fixed terminal dimension \(m\). Suppose each of the high true rows is approximated by a transverse read-\(k\) row with error at most \(\varepsilon/(4m2^{m-1})\) on a uniform input. Choose the Ramsey set using the approximant trees. On a uniformly frozen \(m\)-face, the expected number of edges of disagreement is at most \(\varepsilon/4\): for each selected row the \(2^{m-1}\) lower endpoints on the face, averaged over outside choices, sample its true row error exactly. With probability at least \(1-\varepsilon/4\) there are no disagreements at all. As the mean true density on these faces is greater than \(1/2+\varepsilon\), some discrepancy-free face has density greater than \(1/2+\varepsilon/2\). On it the approximants give the *exact* true graph. The bounded-degree subrow argument again gives the contradiction. This also applies with the sparse exceptional incidences just described.

The finite replay runs with `node read_once_rows.js` and produces *read_once_rows.json*. It exhausts all planar binary tree shapes on two through six leaves and tests 222,414 orders and row positions. Among the passing orders it checks the chain and branch bounds. The Boolean part tests pointwise containment, missed input mass and multilinear degree on 1,877,396 assignments, including shared-variable transitions and examples attaining the single-path missed-mass bound.
