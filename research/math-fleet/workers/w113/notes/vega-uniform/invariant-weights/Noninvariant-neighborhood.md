# A full-dimensional neighborhood of the invariant extremizers

Let \(m(w)\) denote original minimum unordered half energy and \(R(w)\) the weighting obtained by averaging \(w\) over the eight original automorphisms. Its four per-vertex weights are \(a,b,c,d\) as in the invariant-weight theorem. Write \(\Delta=\tfrac12\|w-R(w)\|_1\).

Consider all automorphic images of the raw policies \((368,9)\) and \((428,10)\), where the entries are the full-set mask and residual pivot. There are twelve distinct pairs. Whenever these twelve policies are feasible at \(w\),
\[
 m(w)\ \leq\ \frac3{160}-\frac65(d-1/8)^2+\frac{\Delta^2}{2}.
\]
In particular, the bound is below \(1/50\) if \(\Delta<1/20\). It is valid without symmetry assumptions on the input.

For the proof use a fixed policy \((F,p)\). At each permuted weighting \(g w\) let \(s_g\) be its selector and put \(s_0\) equal to the selector at \(R(w)\). The selector depends affinely on the input, hence the average of \(s_g-s_0\) vanishes. The positive and negative parts of \(z_g=s_g-s_0\) have the same mass, at most \(\Delta\): on \(F\) the coordinates follow the changes in the weighting, and the change at \(p\) is the negative of their sum. Thus the positive mass is exactly the larger of the total increases and total decreases on \(F\), and both are bounded by \(\Delta\).

In a triangle-free graph, any nonnegative vector \(x\) of mass \(h\) has unordered energy at most \(h^2/4\). To see it, take an independent set of maximum mass \(\alpha\). Each neighborhood has weight at most \(\alpha\), so summing weighted degrees over the complement of the set gives \(E(x)\leq(h-\alpha)\alpha\leq h^2/4\). Dropping the negative cross term in \(E(z_g)\) now bounds it by \(\Delta^2/2\). After averaging \(E(s_g)\), the linear terms in \(z_g\) cancel. Apply this to both policy orbits with weights \(1/5\) and \(4/5\). The invariant central term is exactly \(3/160-(6/5)(d-1/8)^2\), as proved in the adjacent theorem.

An explicit closed neighborhood follows. Let \(u\) be any invariant probability weighting with orbit coordinates \(a,b,c,d\) such that
\[
 1/40\leq1/2-c-3d\leq d-1/40,\qquad
 1/40\leq1/2-a-2b-2d\leq b-1/40.
\]
Every original weighting with \(\tfrac12\|w-u\|_1\leq1/40\) satisfies
\[
 m(w)\leq249/12800=1/50-7/12800 .
\]
Indeed, the mass on each full mask and on its union with its pivot changes by at most \(1/40\). All twelve original policies therefore remain feasible. On any orbit of size \(k\), subtracting the orbit mean has induced \(\ell^1\) operator norm \(2(1-1/k)\), as seen by summing the absolute values in one column. The largest orbit has size four, so \(\Delta\leq(3/2)\operatorname{TV}(w,u)\leq3/80\). The displayed estimate follows.

The allowed centers include the entire rational segment \(c=1/10,\ d=1/8,\ a+b=1/10,\ 0\leq a\leq1/80\). It contains every invariant maximizer since \((\sqrt{29}-5)/40<1/80\). The adjacent integer checker also tests the twelve original policies and the orbit-average inequality on 500 rational inputs from this closed neighborhood.
