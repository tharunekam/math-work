# Rows defined by finite-group polynomials and symmetry blocks

Let \(A\) be a fixed finite abelian group, \(d,L\) fixed nonnegative integers, and \(\varepsilon>0\). A row in direction \(i\) takes the form
\[
 f_i(x)=F_i\bigl(P_i(x),c_{i,1}(x),\ldots,c_{i,L}(x)\bigr),\qquad
 P_i(x)=\sum_{|S|\le d} a_{i,S}\prod_{j\in S}x_j ,
\]
where \(a_{i,S}\in A\), and the product of bits selects whether the coefficient enters the group sum. The variables exclude \(i\). Each \(c_{i,l}\) counts ones in one of at most \(L\) classes of the other coordinates. Empty classes are allowed, and \(L=0\) means no counts. The classes, coefficients and Boolean-valued decision function \(F_i\) are arbitrary and may depend on \(i\) and \(n\).

**Theorem.** In a square-free subgraph of \(Q_n\), the number of such rows of density greater than \(1/2+\varepsilon\) is bounded in terms of \(A,d,L,\varepsilon\) alone. In particular the limiting upper density is at most one half if all rows have such representations. Taking a product group covers any fixed number of simultaneous polynomial tests over finite fields or rings via their additive groups. Signed symmetry coordinates can be split into two classes according to their sign.

## Finite reduction

Use the finite bound for arbitrary ordered weight profiles from *ordered_weight_profiles.md*. It implies the existence of \(m(\eta)\) such that no square-free graph with more than \(m(\eta)\) directions, all having ordered weight profiles, has mean density greater than \(1/2+\eta\). The same assertion bounds the number of individually high ordered-profile rows in a graph containing other rows: freeze all directions outside any chosen collection of high rows, then average the resulting slice densities. Retained ordered-weight rows still have that form after adding the fixed prefix and suffix offsets.

First color each pair of high rows by their two mutual class labels, as in the symmetry-block corollary of that note. When there are no classes skip this step. Finite Ramsey's theorem extracts arbitrarily many directions on which every row assigns its earlier axes to one class and its later axes to one class. On any slice obtained by freezing the other coordinates, the original decision rule now depends on its remaining symmetric inputs only through the raw prefix and suffix counts. All frozen coordinates shift those inputs by row-specific constants. Thus the model throughout the next reduction is
\[
                      f_i(x)=G_i(P_i(x),a,b),
\]
with \(a,b\) the two raw ordered counts and \(\deg P_i\le k\).

Color an increasing \((k+1)\)-tuple by the \(k+1\) group elements given by each distinguished row's coefficient on all the other axes of that tuple. There are at most \(|A|^{k+1}\) colors. On a homogeneous set \(W\) each row's degree-\(k\) contribution supported wholly on \(W\) is
\[
        \sum_{t=0}^k \binom{a}{t}\binom{b}{k-t}\,s_t \quad\text{in }A ,
\]
where \(s_t\in A\) is the common coefficient for position \(t+1\). Multiplication of a group element here means integer repetition. Every other monomial of degree \(k\) loses at least one variable on freezing the complement of \(W\). The displayed contribution is determined entirely by \(a,b\), so it can be absorbed into the decision rule \(G_i\). Each slice therefore has the same model with residual degree at most \(k-1\). This uses only the binary input coordinates and the finiteness of the coefficient group.

For clarity, the density loss at each extraction can be controlled as follows. If arbitrarily many rows are high at tolerance \(\eta\), choose a homogeneous set of any prescribed size \(M\) from those rows. Some outside assignment preserves mean density greater than \(1/2+\eta\), by uniform averaging over all freezes. More than \(\eta M\) retained rows on this slice must have density greater than \(1/2+\eta/2\), since each individual density is at most one. Repeating the argument for a fixed finite number of stages produces arbitrarily many high ordered profiles at the last tolerance. This contradicts the finite ordered-profile bound. Equivalently one can choose the required sizes backwards with the finite Ramsey numbers in *bounded_degree_rows.md*.

The generality in the decision rule matters. For instance a row may depend on a polynomial modulo three and a separate parity polynomial, and may combine their values differently at every pair of symmetry-block counts. The theorem requires bounds on the group, degree and number of symmetry classes which are uniform over the high rows in question.
