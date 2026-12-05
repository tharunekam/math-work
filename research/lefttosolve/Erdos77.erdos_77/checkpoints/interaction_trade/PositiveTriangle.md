# Exactly two positive interactions can be necessary in a triangle replacement

Take the satisfiable five-cycle replacement with two old and three new endpoints from `TriangleProfiles.md`. Exchange colors so the old edge is red. The new red path has vertices \(x,y,z\) in order. Write the old endpoints as \(a,b\). A good red hitter must select an outer matching and both middle pairs. By reflection suppose it selects \(ax,bz,ay,by\). The bad red hitters \(\{ax,az,by\}\) and \(\{bx,bz,ay\}\) force

\[
 w_{az}>w_{bz}+w_{ay},\qquad w_{bx}>w_{ax}+w_{by}
\]

whenever this good hitter is strictly cheaper than every bad one. The other good matching gives the same constraints after exchanging \(x,z\). If all global minima are good, choose any one of them. It must satisfy these strict comparisons with both bad hitters.

Suppose \(w_{ij}=u_i+v_j+f_i g_j\) with nonnegative endpoint offsets and nonnegative factors. If \(f_a\le f_b\), then \(w_{az}-w_{bz}\le u_a-u_b\le u_a\le w_{ay}\). If \(f_b\le f_a\), then \(w_{bx}-w_{ax}\le u_b-u_a\le u_b\le w_{by}\). Thus even a single designated orientation can require more than one nonnegative interaction. The signed one-interaction witness in `TriangleProfiles.md` still applies.

Two strictly positive interactions suffice on the same example. Take every endpoint offset equal to 1. Use row factors \((1,4),(4,1)\) and corresponding column factors \((4,1,1),(1,1,4)\). The resulting matrix is

\[
\begin{pmatrix}10&7&19\\19&7&10\end{pmatrix}.
\]

The selected good red hitter costs 34, and both three-pair bad competitors cost 36. The good blue outer matching costs 20. Enumeration of all 64 subsets in `PositiveTriangle.lean` verifies unique optimality in both orientations under that common profile.

For every finite positive two-row target matrix, two strictly positive interactions suffice for exact representation. Choose \(\epsilon>0\) with \(2\epsilon\) smaller than all entries, set each endpoint offset to \(\epsilon\), and call the two residual rows \(A_j,B_j>0\). Choose

\[
0<\delta<\min_j\{1,A_j/B_j,B_j/A_j\}.
\]

With row factors \((1,\delta)\) and \((\delta,1)\), use column factors \((A_j-\delta B_j)/(1-\delta^2)\) and \((B_j-\delta A_j)/(1-\delta^2)\). Both are strictly positive, and direct substitution recovers the two residual rows. Transposition covers two columns. A single row or column needs only two positive endpoint offsets per pair in its additive expression. Empty interfaces have no pair costs. Since a fully satisfiable triangle replacement has a side of size at most two, **the worst-case number for isolating a good hitter in a fixed orientation is exactly two with positive factors and exactly one with signed factors**. The lower-bound example is raw, and its peeled core has only the outer two-by-two matching obstruction; the two-positive-term lower bound is not claimed for that core.

The Lean module checks the two possible good red hitters, the two bad red competitors, the symbolic one-term inequality obstruction for real coefficients, and both unique optima under the explicit two-term positive profile. The universal two-row positive factorization above is a written algebraic proof.
