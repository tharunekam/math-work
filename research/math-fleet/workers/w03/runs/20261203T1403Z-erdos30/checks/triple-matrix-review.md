# Independent ordinary review of triple-incidence matrix identities

Let `A={a_1<...<a_k}` be a finite Sidon set of integers. For positive `u,v`, let `T(u,v)` be one when `a,a+u,a+u+v` belong to `A` for some `a`, and zero otherwise. Unique positive differences imply uniqueness of this start. All matrices below have finite support; only nonzero singular values are listed.

## Associativity

For positive `u,v,w`, both

\[
T(u,v)T(u+v,w),\qquad T(u,v+w)T(v,w)
\]

indicate the existence of `a,a+u,a+u+v,a+u+v+w` in `A`. On the left, align the two unique edges of length `u+v`; on the right, align the two unique edges of length `v+w`. The products are therefore equal. This is an ordinary proof, independent of the finite tests.

## Disjoint rectangles and rectangular restrictions

For a middle mark `a_j`, define

\[
P_j=\{a_j-a_i:i<j\},\qquad
Q_j=\{a_\ell-a_j:\ell>j\}.
\]

Each positive difference has a unique ending mark and a unique starting mark. Therefore the sets `P_j` are pairwise disjoint, as are the sets `Q_j`. The support of `T` is the disjoint union of complete rectangles `P_j x Q_j`. Independent row and column permutations put `T` into rectangular all-ones blocks.

For possibly unequal cutoffs `H,K`, intersect rows with `u<=H` and columns with `v<=K`. The blocks remain complete rectangles of sizes

\[
L_j(H)=|P_j\cap[1,H]|,\qquad R_j(K)=|Q_j\cap[1,K]|.
\]

The nonzero squared singular values are precisely the positive products `L_j(H)R_j(K)`, counted with multiplicity. In particular,

\[
\operatorname{tr}[(T_{H,K}T_{H,K}^{\mathsf T})^2]
=\sum_j L_j(H)^2R_j(K)^2.
\]

No diameter or asymptotic improvement follows from this identity alone.

## A concrete distinction: span cutoff is not rectangular

The Sidon set

\[
A=\{0,1,4,10,18\}
\]

has distinct positive differences `{1,3,4,6,8,9,10,14,17,18}`. Restricting instead by `u+v<=17`, the block with middle mark `4`, row gaps `{3,4}`, and column gaps `{6,14}` is

\[
\begin{pmatrix}1&1\\1&0\end{pmatrix}.
\]

It has rank two and squared singular values `(3+sqrt(5))/2` and `(3-sqrt(5))/2`. Thus the rank-one rectangular formula cannot be transferred unchanged to a total-span cutoff or to a sliding-window weight `(H-u-v)_+`.

The full span-cutoff matrix in this example has rank four, exceeding `k-2=3`. Its squared Frobenius norm is `7` and its Gram-square trace is `15`. Consequently the tempting inequality `F_3(H)^2 <= (k-2) tr[(M_H M_H^T)^2]` is false: here it would read `49<=45`.

This is a counterexample to that transfer, not a counterexample to the correctly stated rectangular identity.

## Exact trace identity preserving the span cutoff

Let

\[
M_H(u,v)=T(u,v)\,1_{u+v\le H},
\]

and let `F_r(H)` count the `r`-element subsets of `A` of diameter at most `H`. Then

\[
\operatorname{tr}[(M_HM_H^{\mathsf T})^2]
=F_3(H)+4F_4(H)+4F_5(H).
\]

To prove this, expand the trace as the sum of

\[
M_H(u,v)M_H(u',v)M_H(u',v')M_H(u,v').
\]

Every nonzero product lies within a single middle-mark block: the common row and column differences align its endpoints. Its four span conditions are equivalent to the distance between its outermost selected left and right marks being at most `H`.

- If both rows and both columns repeat, there are three marks and one ordering, contributing `F_3(H)`.
- If only the rows differ, there are four marks with the third mark as middle, and two row orderings. If only the columns differ, there are four marks with the second mark as middle and two column orderings. Each four-mark subset therefore contributes four in total.
- If both rows and columns differ, there are five marks with the third mark as middle and four orderings. Each five-mark subset contributes four.

These cases are disjoint and exhaustive, proving the identity.

For the concrete five-mark set above and `H=17`, one has `F_3=7`, `F_4=2`, `F_5=0`, and the trace is `15`. At `H=18`, the values are `10,5,1`, and the trace is `34`.

This identity retains the boundary exactly. It is still a finite incidence identity, not a new size bound or an exponent improvement.
