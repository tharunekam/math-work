# Density-dependent upper tails at private rank two

Write \(p=n^{-1}\sum_i\mathbb E f_i\), \(s=d(x)/n\), and suppose
that each row depends on at most two private binary parities.
The [general degree-tail theorem](private_rank_degree_tails.md)
gives a uniform upper bound \(\exp[-\Omega_t(n^{1/4})]\) for
\(\Pr(s\ge t)\) at each fixed \(1/2<t\le1\).
Prescribing a limiting density yields two distinct sharp rates.

For \(1/4\le p_0\le1/2\) put \(t_c=3/2-2p_0\). For every
sequence with \(p\to p_0\) the upper-tail exponent is at least
\(1/4\) for \(t\le t_c\) and at least \(1/2\) for \(t>t_c\).
Each exponent is attained in order of magnitude along a sequence
of dimensions with the indicated density limit. For
\(0\le p_0<1/4\), the tail vanishes eventually if \(t>4p_0\);
if \(t\le4p_0\) its sharp exponent along sequences is \(1/4\).
Only thresholds \(t>1/2\) appear in these statements.

Let \(z,q,h\) be the proportions of zero, quarter and half rows.
There are \(O(1)\) rows of mean greater than \(1/2\), by the exact
positive surplus bound for private rank two. The only other
possible means are the three just listed. Therefore
\[
 z+q+h=1+O(1/n),\qquad q+2z=2-4p+O(1/n).
\]
Any balanced two-bit Boolean table is a single affine parity:
its two occupied states are a coset of a line in \(\mathbb F_2^2\).
The half rows thus satisfy the rank-one concentration estimate
about their own mean, including on any selected set of axes.
In detail, their centered sum has log moment generating function
bounded by \(6 n^{3/2}u^2/8\) from the independent-set proof:
every subcollection still has the same mutual square exclusions.
Outside a set of probability \(\exp[-\Omega_\eta(\sqrt n)]\), for
every fixed \(\eta>0\), we consequently have
\[
 s \le q+h/2+\eta+O(1/n)
     \le 3/2-2p+\eta+O(1/n).
\]
This proves the faster bound for \(t>t_c\). Furthermore every
nonzero row has mean at least \(1/4\), so \(s(x)\le4p\) at
every vertex, in every dimension.

For the slow regime \(1/4\le p_0<1/2\), set \(b=2-4p_0>0\).
Take the rank-two tensor in the degree-tail theorem on \(a\) axes.
It has density \(1/4\), and all its directions are present on a
linear fiber of measure \(\exp[-O(a^{1/4})]\). Adjoin
\(\lfloor a(1-b)/b\rfloor\) new axes, in an arbitrary fixed order.
Retain each new direction exactly when the combined parity of all
tensor bits and all earlier new bits is zero. Every mixed square
is broken by its new direction, and every new-new square by
its later direction. The new rows all have mean \(1/2\), giving
\(p\to p_0\). Conditional on any tensor vertex, all but the first
new row are independent fair bits, since successive prefix sums
have independent linear characters in the new variables.
On the tensor's full-degree fiber the total degree fraction has
conditional mean \(b+(1-b)/2+O(1/n)\). For \(b<1\) it reaches
this limiting threshold with probability bounded below by a
positive constant. This follows also at exact equality from the
binomial median and the \(O(1)\) rounding error in the number of
edges. For \(b=1\) the tensor alone reaches full degree.
This proves the slow lower bound, including \(t=t_c\).
For \(0<p_0<1/4\), add zero rows to the tensor until
\(n=\lfloor a/(4p_0)\rfloor\). Its density tends to \(p_0\)
and on the same fiber \(s=a/n\ge4p_0\).

For the fast lower bound, take the rank-one fooling-set graph on
\(a=R(R-1)+1\) directions and add one gate bit. Thin
\(\lfloor(2-4p_0)a\rfloor\) old rows by additionally requiring the
gate to be zero. Give the gate direction the parity row which is
one when the old coordinates have even sum. Each mixed square is
broken by the parity change in the gate row. Thinning preserves
old square-freeness. The resulting graph has private rank at most
two and density tending to \(p_0\).
The old full-degree kernel, gate bit zero, and even old parity
jointly have codimension at most \(R+3=O(\sqrt n)\), and every row
is present there. This proves the fast lower bound even at \(t=1\).

More generally, for fixed \(r\ge2\), any square-free exact private
rank-\(r\) sequence with \(p\to1/2\) satisfies the improved bound
\[
 \Pr(s\ge1/2+\epsilon)\le
   \exp[-\Omega_{r,\epsilon}(n^{1/[2(r-1)]})].
\]
The total proportion of unbalanced rows tends to zero: every
nonzero surplus or deficit has size at least \(2^{-r}\), the total
positive surplus is bounded by \(C_r\), and the signed total is
\(o(n)\). For the remaining balanced rows extend each Boolean table
to \(r\) input bits. Its top multilinear coefficient over
\(\mathbb F_2\) equals the parity of the number of ones, hence
vanishes. Its algebraic degree is therefore at most \(r-1\).
Use the notation \(W,D,V_i,U_i,s_i\) of the degree-tail theorem.
On any fiber, the high balanced rows with \(s_i>0\) satisfy
\(\dim U_i\le r-1\), so the random-slice argument uses
\(L_{r-1}(D)^2\) in place of \(L_r(D)^2\).
For the high rows with \(s_i=0\), all relevant probes lie in \(W\)
and these rows equal one on the fiber. At its origin \(x_0\) set
\(A_{ij}=f_i(x_0+e_j)\). Each row evaluates a polynomial of degree
at most \(r-1\) in the \(D\) common coordinate evaluations, so
\(\mathrm{rank}_{\mathbb F_2} A\le L_{r-1}(D)\).
The diagonal is one and mutual ones would give a full square through
\(x_0\); hence there are at most \(L_{r-1}(D)^2\) such rows.
The resulting conditional mean bound on the balanced part, followed
by marked moments and the pointwise \(o(1)\) contribution of the
unbalanced part, proves the claim. Optimality at this limiting
density for \(r\ge3\) is open.
