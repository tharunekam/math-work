# An independent finite SAT check of the 28-edge lower bound

Every finite simple $K_4$-free graph with at most 28 edges has a proper four-coloring. The following computer-assisted proof uses Brooks’ theorem and 52 unsatisfiable propositional formulas. CaDiCaL 2.1.2 produced LRAT certificates for the formulas, and the independent `lrat-check` C implementation accepted all 52. This check uses no critical-graph census. The translation from graphs to these formulas is justified below. Its full composition with LRAT verification remains outside Lean’s kernel. [Case manifest](critical-lower-sat.json)

## Reducing to 52 cases

Given a counterexample, choose a vertex-minimal induced subgraph $J$ that still has no proper four-coloring. It is connected, since proper colorings of components combine. Every vertex has degree at least four, since otherwise one could extend a four-coloring after deleting that vertex. The degree sum gives $4|V(J)|\le56$, so $J$ has at most 14 vertices. At order 14, $J$ would be 4-regular, and Brooks’ theorem four-colors a connected 4-regular graph unless it is $K_5$. At order at most ten, adding isolated vertices to reach ten leaves the counterexample properties intact. This gives one unrestricted ten-vertex SAT case.

For each remaining order $n\in\{11,12,13\}$, choose a vertex $v$ of minimum degree $d$. Take a proper four-coloring of $J-v$ by vertex minimality. Every color occurs among the neighbors of $v$, since a missing color could be assigned to $v$. Let $s_i$ be the size of color class $i$ and $b_i$ its number of neighbors of $v$. The four pairs $(s_i,b_i)$ can be sorted lexicographically by renaming the colors. They satisfy

$$1\le b_i\le s_i,\qquad \sum_i s_i=n-1,\qquad d=\sum_i b_i,\qquad nd\le56.$$

Conversely the program enumerates every quadruple of integer pairs satisfying those conditions, including quadruples that no graph realizes. This gives 25 cases of order 11, 11 of order 12, and 15 of order 13.

## An elementary replacement for Brooks’ theorem at order 14

Suppose a 4-regular graph on 14 vertices has no four-cycle. Fix a vertex $v$. There are 12 two-step walks starting at $v$ and ending away from $v$, since each of its four neighbors supplies three second edges. Walks with different first neighbors must have different last vertices, since otherwise their two paths form a four-cycle. Thus there are 12 distinct endpoints among the 13 vertices other than $v$. Only nine of those 13 lie outside the neighborhood of $v$, so at least three of the endpoints are themselves neighbors of $v$. An endpoint in the neighborhood shares a triangle with $v$. The graph on the four neighbors has maximum degree at most one, since a path on three neighbors would also produce a four-cycle through $v$. Its nonisolated vertices therefore come in pairs. At least three are nonisolated, so all four are, and there are exactly two edges among them. Each vertex of the graph consequently lies in exactly two triangles. Counting vertex-triangle incidences gives $3T=14\cdot2=28$, an impossibility. Every 4-regular graph on 14 vertices thus contains a four-cycle, which may have a chord.

In the putative critical graph take the four vertices $S$ of such a cycle, and properly four-color $J-S$. Each $x\in S$ retains a list of available colors of size at least its degree in $J[S]$; each of its $4-\deg_{J[S]}(x)$ outside neighbors forbids at most one color. There is at most one chord by four-clique-freeness.

For a chordless cycle each list has at least two colors. Equal lists allow alternating two colors. Otherwise an adjacent pair of vertices has unequal lists. Orient this pair as $x,y$ with a color of $x$ absent from $y$. Use that color at $x$ and proceed around the other side of the cycle, finishing at $y$. Each intermediate vertex avoids only its predecessor’s color. At $y$ the color of $x$ was absent already, so one available color remains after excluding its predecessor’s color.

With one chord, the two tips of the diamond have lists of size at least two, and its two adjacent hubs $p,q$ have lists of size at least three. If the tips share a color, give both that color and color the hubs distinctly from their remaining lists of size at least two. Otherwise the tip lists partition the four colors into two pairs. When $p$ has exactly three available colors, choose one tip to use the color missing at $p$; when $p$ has all four colors either choice works. Choose any allowed color for the other tip. Now $q$ has at least one color available and $p$ has at least two. Color $q$ first and then $p$ distinctly. Both cases extend the coloring, excluding the critical 14-vertex graph without invoking Brooks’ theorem.

## Formula for a case

There is one Boolean variable for each potential edge $ij$, indexed by increasing pairs $i<j$ in lexicographic order. In a partitioned case, label $v$ by zero, give each color class a consecutive interval, and put its $b_i$ neighbors first within its interval. The variables for intra-class edges are false and the edges from zero are fixed as prescribed. The constraints bound the total number of edges by 28, give each vertex degree at least $d$ in a partitioned case, and prohibit all six edges of every four-vertex clique. The count constraints use sequential counters after substituting fixed bits. The standalone generator reproduces the original PySAT 1.9.dev26 clauses byte for byte. For an at-most-$k$ bound on an ordered list of signed input literals, give auxiliary $S_{r,c}$ the truth value “at least $r$ of the first $r+c-1$ inputs are true.” A true input satisfies its first-level prefix clause. Prefix counts persist when the prefix grows, and a true next input increments the threshold. A prefix that already reaches $k$ and a further true input are prohibited by the bound. These are exactly the four forms of nontrivial counter clauses. A lower bound is an upper bound on the complemented input literals; the extreme bounds give units or one disjunction directly. The ten-vertex case has the edge budget and the clique exclusions with all edge bits initially free.

Within each color class, permutations among neighbors of $v$, or among nonneighbors of $v$, preserve all the preceding conditions. In the ten-vertex case all vertex permutations are allowed. Choose the labeling for which the full upper-triangle edge word is lexicographically greatest under these permutations. For swappable vertices $i<j$, the row for $i$ must therefore lexicographically dominate the row for $j$ when both omit columns $i,j$. To see this, at the first differing column $k$, the earlier of the two edges in the full upper-triangle word is the one incident with $i$. Their swap leaves everything before that pair unchanged. The encoder imposes this row comparison for every allowed transposition. Its auxiliary prefix variables can take the actual truth values of prefix agreement.

Finally, for each recorded map $c:V(J)\to\{0,1,2,3\}$, add the positive clause

$$\bigvee_{i<j,\ c(i)=c(j)} E_{ij}.$$

A non-four-colorable graph satisfies each such clause, since each map must have a monochromatic edge. Fixed-false edges may be omitted. How the maps were discovered is immaterial to their validity. They were found by taking proper colorings of models of the current formula and adding their clauses; bichromatic class swaps supplied some initial candidates. The stored 29,444 maps give a total of 89,773 clauses across the 52 cases, including all structural and auxiliary clauses. Each normalized hypothetical counterexample would satisfy its case formula, contradicting the corresponding LRAT refutation. [CNF generator](critical_lower_sat.py) · [Finite color maps](critical-lower-maps.json.gz)

## Reproduction

Use Python 3.11 or later and CaDiCaL 2.1.2, as distributed with Lean 4.33.1. Compile `lrat-check.c` from the DRAT-trim project. The source used here has SHA-256 `bf07c2ac96b9035da1ebcc578cb95e956a2b795629d613154cdb307f8a8f4a95`. The archived manifest records each DIMACS and uncompressed LRAT digest. The replayer handles an input-level unit contradiction with an explicit single-step LRAT refutation when needed. It keeps at most one raw proof at a time. Adding `--case n10-any` to either command selects a single case. [LRAT replayer](critical_lower_lrat.py) · [Checker source](https://github.com/marijnheule/drat-trim/blob/master/lrat-check.c)

```sh
python critical_lower_sat.py /path/to/working-directory
python critical_lower_lrat.py /path/to/working-directory --cadical /path/to/cadical --checker /path/to/lrat-check
```
