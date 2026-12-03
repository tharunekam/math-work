# Independent review of the generalized-circle incidence argument

**Verdict.** The fixed-affine-dimension, bounded-number-of-circles-or-lines result in `../construction/function-field-real-roots.md` passes in its stated scope. The dimension and number of circles must stay fixed as the tuple size grows. No upper bound on the polynomial degree is needed.

For a fixed sign chamber interval of the Wronskians, let the real polynomial span have dimension \(s\ge2\). The Wronskian identity for the first \(j-1\) differentiated quotients is \(W_j/H_1^j\). Dividing by a nowhere-zero function and applying Rolle's theorem with multiplicities gives at most \(s-1\) zeros for every nonzero member. Every pair of graph arcs therefore intersects at most \(s-1\) times. Two distinct graphs cannot contain the same \(s\) distinct points; points with repeated first coordinate cannot lie on one graph in the first place. These give the two incidence hypotheses with uniform parameters. The finite active columns in each open interval can be put inside a single compact subinterval if the formulation uses compact Jordan arcs.

For \(M\) active points of richness at least \(t\) on \(N\) graphs, Pach–Sharir gives

\[
 tM\le C_s\bigl(M^{s/(2s-1)}N^{(2s-2)/(2s-1)}+M+N\bigr).
\]

For \(t\ge 2C_s+1\), absorb the linear \(M\) term. One of the other terms must control the remainder. This gives \(M\ll_s N^2t^{-(2s-1)/(s-1)}+N/t\). Multiplying by \(O(t^2)\) in each dyadic block from \(B\) up to \(2L\) yields \(O_s(N^2B^{-1/(s-1)}+NL)\). The two summations are respectively decreasing and increasing geometric series, without a logarithmic loss. The total after division by \(Dn^2\) is \(O_s(B^{-1/(s-1)}+L/n)+o_B(1)\). Send \(n\) to infinity first and then \(B\) to infinity.

A complex Möbius parametrization whose value at infinity avoids the finite active set sends each active finite root to an ordinary real chart parameter. Multiplication by the common inverse denominator preserves root orders there. The real projection \(p\mapsto\operatorname{Re}(\lambda p)\) avoids any new equality among finitely many unequal complex values at active columns, by excluding one real line of \(\lambda\) for each such difference. One nonzero coefficient of each distinct signed polynomial difference similarly prevents graph identities. Projection can only increase an original root order. The original evaluation fibers have size at most \(L\), giving size at most \(2L\) after taking both signs. Adjoining 1 or the coordinate to a one-dimensional span retains the uniform degree and dimension bounds.

At all real columns, root-order excess beyond \(s-1\) of any nonzero member is bounded by \(\operatorname{ord}_x W_s\), by expanding a basis Wronskian along that member. At most \(nL\) original pairs vanish at one active column, so this excess contributes at most \(nL\deg W_s=O_s(DnL)\). The \(O_s(D)\) cut columns each also contribute at most \((s-1)nL\) after removing excess. All other original edges with low-occupancy coincidences cost \(O_s(BnkD)\), from at most \(kD\) distinct roots. The inductive removal of dense affine flats supplies \(L=o(n)\), while the contradiction assumption gives \(k=o(n)\).

Primary incidence theorem: J. Pach and M. Sharir, *On the Number of Incidences Between Points and Curves*, Combin. Probab. Comput. 7 (1998), 121–127, [publisher](https://doi.org/10.1017/S0963548397003192).
