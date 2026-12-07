# A single boundary controls the whole cyclic interval profile

Consider the same ordered cyclic graph of full six-cycle columns and singletons as in the [density comparison](Cyclic-density-and-interval-halves.md), with equal capacities on each opposite pair in a full column. Normalize its mass to one, write \(\rho\) for its average degree, and let \(\mu\) be its largest full-column mass. There is an actual phase-atom boundary \(u\), computable by a single pass, such that **every** forward interval of mass \(q\) from \(u\) has physical unordered cost at most
\[
              \frac12\big(q-(1-\rho)/2\big)_+^2+\frac{\mu^2}{24}.
\]
Within a partially selected full phase, take the same proportion of its two sites. Only the terminal atom can give an error. If it is a singleton or the interval ends at an atom boundary the additive term is zero. When it ends inside a full phase of mass \(m\), whose predecessor phase in the same full has mass \(M\), the additive term can be replaced by \((2Mm-M^2)_+/8\). This direct physical bound improves the universal coefficient \(1/16\) of the comparison construction to \(1/24\).

**Explicit light-column theorem.** Every maximal triangle-free graph \(G\) mapping into some \(C_k\), with minimum degree at least \(n/3\), has a sparse floor half whenever
\[
                    \mu\le3/19 .
\]
There is no condition on the numbers, weights or lengths of the partial runs and no average-degree restriction. More generally let \(T\) be the total mass of vertices of degree exactly \(1/3\), including all the full columns. The following direct test suffices:
\[
                \mu^2\le \frac4{25}T-\frac1{75}T^2 .
\]
The test and the explicit cutoff include real-weight versions on the exact ordered support.

## Choice of the seam

Lay the atoms out on the unit mass circle, first by phase and then in the given column order. Atoms here are phase classes of individual columns. For \(x\) in a source atom of phase \(i\) in column \(r\), let \(R_-(x)\) and \(R_+(x)\) be the start and end of the corresponding phase \(i+1\) atom of column \(r\), in the forward lift of the circle. If there is no such atom the two locations coincide at the cut in that phase at column \(r\). Set \(R=(R_-+R_+)/2\). All three frontiers are nondecreasing, are constant within each atom, and increase by one after a circuit.

The mean of \(R(x)-x\) is \(b=(1-\rho)/2\). To check it, count ordered pairs with second point forward of the first and strictly before \(R\). For two distinct atoms at angular difference strictly smaller than one third in one order, that order is counted once and the other is not. These are precisely the ordinary ordered-model nonedges, apart from the aligned full phases. Ordinary edges of angular separation strictly between one and two thirds are counted in neither order. Within a single atom, each unordered pair contributes exactly once. A pair of consecutive phases of the same full column contributes precisely half its product mass in their short direction, by the midpoint rule. Its physical edge mass is also precisely half its product mass, by the matching and opposite symmetry. Thus the integral counts half the ordered nonedge mass as claimed. Equivalently the exact integral over an atom of mass \(A\) starting at \(s\) is \(A(R-s-A/2)\).

Choose \(u\) at a minimum of the periodic primitive of \(R(x)-x-b\). It can be chosen at an atom boundary since the primitive is concave within every atom. Translate \(u\) to mass coordinate zero. Put
\[
 H(h)=\int_0^h(R(x)-x-b)\,dx,\qquad
 J(h)=\int_0^h(q-R(x))\,dx=(q-b)h-h^2/2-H(h).
\]
We have \(H(h)\ge0\) and hence \(J(h)\le(q-b)_+^2/2\) at every prefix.

For an interval whose final point is \(q\), count its physical original edges in increasing mass order. A source atom can send nothing to points before \(R_-\), at most half the target density on \([R_-,R_+]\), and at most the full density afterwards. This uses proportional selection on opposite sites. For atoms with \(R_+\le q\), integration bounds their outgoing mass per source point by \(q-R\). Atoms with \(R_-\ge q\) send none. These sources occur in increasing frontier order. If no source atom straddles the terminal point, integrating the eligible prefix immediately gives the displayed bound with zero error.

Otherwise there is just one ambiguous source atom \(A\), the predecessor phase of the terminal full atom \(B\) in the same column. It lies wholly inside the selected interval since \(u\) is a boundary, or entirely outside, in which case there is no error. Write its interval as \([\ell,\ell+M]\). The terminal point is \(y\) units into the atom \(B\) of mass \(m\). The physical contribution from \(A\) is at most \(My/2\), and the earlier sources contribute at most \(J(\ell)\). On the source atom \(q-R=y-m/2\), hence
\[
       J(\ell)+My/2=J(\ell+M/2)+Mm/4 .
\]
The primitive has second derivative \(-1\) in this atom. Therefore
\[
       H(\ell+M/2)=\frac{H(\ell)+H(\ell+M)}2+\frac{M^2}{8}
                         \ge\frac{M^2}{8}.
\]
Substitution proves the single-terminal error bound. Since \(m+M\le p_r\le\mu\),
\[
          2Mm-M^2\le 2p_r M-3M^2\le p_r^2/3 .
\]
All prefix masses \(q\) use the same chosen seam. A zero-weight atom can be omitted without changing any of the integrals.

## Deriving the explicit cutoff at minimum degree one third

In a saturated cyclic image the [local support argument](One-full-column-and-saturation.md) gives the required exact singleton/full representation. Full-site degree is exactly \(1/3\) and opposite physical site capacities agree. Write \(\alpha\) for the independence ratio. For \(\alpha\ge2/5\) the sparse-half assertion follows directly from Razborov's large-independent-set theorem. Otherwise every degree is at most \(\alpha\le2/5\), so the average degree satisfies
\[
                      \rho\le T/3+(1-T)\,2/5=2/5-T/15 .
\]
The interval half thus has cost at most \((2/5-T/15)^2/8+\mu^2/24\). Expanding gives exactly the stated sufficient test. For a cutoff depending only on \(\mu\), note that \(T\ge\mu\) and the last bound is at most
\[
            1/50-\mu/150+(19/450)\mu^2\le1/50
                   \quad\text{when }\mu\le3/19 .
\]
The same construction has strict saving in the interval proof if \(0<\mu<3/19\) and \(\alpha\le2/5\). The usual two-vertex rounding supplies a discrete floor half.

The file `verify_cyclic_midpoint_seam.mjs` chooses the seam by its primitive and scores the original Cayley matching edges. Its 600 independent integer-weighted graphs give 9,309 interval profiles, including 3,898 endpoints inside a full phase and 235 terminal comparisons with \(M>2m\). The proof is uniform over all weights, cuts and indices.
