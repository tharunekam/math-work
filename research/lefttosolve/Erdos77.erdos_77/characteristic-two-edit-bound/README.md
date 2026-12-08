# Editing bounds in every characteristic-two extension field

Let $G$ be any $N$-vertex $(k,k)$-avoider, $k\ge4$. Let $M$ be an arbitrary directed matrix over a field of characteristic two, of rank at most $r$. The diagonal is free. If $e$ unordered distinct pairs disagree with adjacency in one or both orientations, then
$$N^2\le U(k,r)(N+2e).$$
Here $U$ is the actual **binary** profile cap of [research PR 484](https://github.com/tharunekam/math-work/pull/484), with no loss for extending the field. More sharply if $N=hU+a$, $0\le a<U$, then $e\ge(U-a)\binom h2+a\binom{h+1}2$. This is the exact extremal consequence of a cap on the error graph's independence number; it need not be attainable by a given fitting problem.

For every actual critical graph $N=R(k,k)-1$, the Erdős first-moment alteration bound $N\ge(1-o(1))(k/e_{\rm Euler})2^{k/2}$ gives
$$2e+N\ge(1/(4e_{\rm Euler})-o(1))N2^{(k-r)/2}.$$
If $r\to\infty$ the coefficient improves to $1/(2e_{\rm Euler})-o(1)$. This strengthens the characteristic-two specialization of the $k/2-r$ exponent in [the previous all-field edit estimate](https://github.com/tharunekam/math-work/pull/477). The registered Erdős 77 limit remains open.

## Results on the true Ramsey thresholds and on every precision

* [Critical modulus budget](critical-modulus-budget.md) gives one rank-budget master modulus and near-quadratic disagreement bounds on actual maximum-order graphs. At the smallest possible critical rank, [the gcd certificate](critical-gcd-certificate.md) computes that modulus exactly from any saturated clique.
* [The full-order precision transition](ramsey-precision-transition.md) constructs one Ramsey family with subpolynomial lift rank below sublinear precision and near-full lift rank above linear precision. [The sharp finite lift law](sharp-modular-lift.md) gives the exact dual invariant for a prescribed symmetric residue matrix. [The simultaneous two-adic lift](symmetric-two-adic-lift.md) gives global modular and typical integral agreement in one symmetric matrix.
* [The critical Paley-17 precision theorem](paley17-precision.md) gives ranks 8,8,9,… at successive powers of two using two explicit determinant pencils. [The radical pairing and exhaustive classification](bockstein-graph-obstructions.md) find the three smallest graph obstructions.

## Fixed entries and ranks

For linear maps $f,g:X\to Y$ with finite-dimensional target, and $p:Y\to P$, $q:Q\to X$ such that $pf=pg$ and $fq=gq$, one has
$$\mathrm{rank}(f-g)+\mathrm{rank}(pf)+\mathrm{rank}(fq)\le\mathrm{rank}f+\mathrm{rank}g.$$
Let $S=\mathrm{im}f+\mathrm{im}g$. The image of $f-g$ lies in the kernel of $p|_S$. The image of $pf$ lies in its range. Add the dimension of $\mathrm{im}(fq)$ which lies in $\mathrm{im}f\cap\mathrm{im}g$ and apply the subspace dimension formula.

On an exact clean principal submatrix $A$, let $J$ be the indices of diagonals in $\mathbb F_2$ and let $d$ count the other indices. The square $B=A_{J,J}$ is prime-valued, so its rank $s$ is the same over the two fields by the minor criterion. Apply the preceding lemma to $A$ and its entrywise Frobenius image, projecting onto the row coordinates in $J$ and including column coordinates from $J$. Every off-diagonal fixes under Frobenius. Its diagonal difference has rank $d$ since $x^2=x$ in a field exactly for $x=0,1$. Frobenius preserves rank by its action on determinants. Thus
$$d+\mathrm{rank} A_{J,:}+\mathrm{rank} A_{:,J}\le2\,\mathrm{rank}A,\qquad d+2s\le2r.$$
This works for any (possibly nonsymmetric) off-diagonal-prime-valued matrix in characteristic two, or for $\mathbb F_q$ entries and the $q$-power map in any extension of $\mathbb F_q$. The displacement factor two is sharp: the matrix with rows $(z,1),(1,z^{-1})$ for $z\notin\mathbb F_q$ has two non-prime diagonals and rank one.

Equivalently pivot any nonsingular $s$-by-$s$ minor in $B$, then take the Schur complement on the $d$ exceptional indices. All its corrections are prime-valued; its Frobenius difference has rank $d$, while it and its own Frobenius image each have rank at most $r-s$. These arguments allow arbitrary extension fields, including imperfect ones.

## The cap and the error graph

Write $s(0)=1$ and $s(m)=2^m+1$ for $m>0$. The original paper's cap is $U(k,0)=k-1$, $U(k,2m+1)=(2k-3)s(m)$, and $U(k,2m)=\max((k-1)s(m),(3k-5)s(m-1))$ for $m\ge1$. This prior binary result uses the symplectic spread underlying Godsil and Royle, *Chromatic Number and the 2-Rank of a Graph* (2001), [DOI](https://doi.org/10.1006/jctb.2000.2003), and the mixed clique and independent profile counts in [#484](https://github.com/tharunekam/math-work/pull/484).

For $k\ge4$, the cap increases by at least two per rank. Its first four values are $k-1,2k-3,3k-3,3(2k-3)$. For $2m\ge4$ the larger even bound is $(3k-5)(2^{m-1}+1)$. Its difference from the preceding odd cap is $(k-2)(2^{m-1}+1)$, and the next odd cap exceeds it by $(k-1)2^{m-1}-k+2\ge k$. A clean induced set therefore has order at most $U(k,s)+2(r-s)\le U(k,r)$. This path through the prime block also covers diagonal entries transcendental over the prime field.

In the graph of wrong unordered pairs, every independent set gives such a clean induced subgraph. For its independent-set bound, choose a uniform vertex order and take vertices preceding all their neighbors. This produces an independent set of expected size $\sum_v(1+\deg v)^{-1}\ge N^2/(N+2e)$. Equivalently one can use the earlier kernel-verified [independence-mass theorem](https://github.com/tharunekam/math-work/pull/477). Applying Turán's theorem to the complement gives the stated exact rounded count. Finally the cap is at most $2(k-1)(2^{r/2}+1)\le4(k-1)2^{r/2}$, or $(2+o(1))k2^{r/2}$ if $r\to\infty$. This proves the critical asymptotic bound. There is also a purely integral version: if $N\ge k2^t$ and $\lfloor r/2\rfloor+h+2\le t$, then $N2^h<N+2e$; indeed the odd cap obtained by padding to dimension $2\lfloor r/2\rfloor+1$ is strictly below $4k2^{\lfloor r/2\rfloor}$.

## Exact distance for the critical Paley graph on 17 vertices

The Paley graph $P(17)$ has 68 edges and clique and independence numbers three; the established $R(4,4)=18$ makes it a true maximum-order avoider. The previously verified [research PR 467](https://github.com/tharunekam/math-work/pull/467) gives the minimum errors at rank at most one as **60**, over every field; at rank zero the answer is 68. The additional finite result here classifies all optimal clique supports. In rank one a directed fit $uv^\top$ can be replaced by the clique on $\mathrm{supp}(u)\cap\mathrm{supp}(v)$ while preserving every previously correct pair. Thus the sparse-split correspondence from [#494](https://github.com/tharunekam/math-work/pull/494) identifies the saving over zero with $\max_S(2e(S)-\binom{|S|}2)$.

For the signed adjacency $C$ (zero diagonal, $+1$ on edges and $-1$ elsewhere), $C\mathbf1=0$ and $C^2=17I-J$. The gain is $w^\top Cw/2$ where $w=\mathbf1_S-(s/17)\mathbf1$, $s=|S|$. It is at most $\sqrt{17}s(1-s/17)/2\le17\sqrt{17}/8<9$. Its integral value is at most eight. The mask 1879 has size eight and 18 edges and achieves eight. Exhaustion of all 131,072 subsets finds exactly 68 maximizing masks, in two orbits of size 34 under square multiplication and translation, with representatives 1879 and 1911 (the latter has size nine and 22 edges). This classifies the optimal clique masks; distinct asymmetric fits can yield the same optimal error count.

The companion [affine plane and conference graph proof](square-paley-editing.md) gives the exact rank-one error for every square Paley order and the full induced-edge and sparse cluster profiles. Numerical scripts have been actually executed. The asymptotics, field-extension argument and affine geometry are paper proofs; the focused Lean modules have their own exact-head compiler gate.

## Exact diagonal counts above F₃

The original [W16 fixed-diagonal packet](https://github.com/tharunekam/math-work/tree/13ff375d26709ba8ee92c6c9354f9c6a834b3829/research/lefttosolve/Erdos77.erdos_77/checkpoints/binary_local/induced-rank-edits) previously established the integral unimodular cross-minor, characteristic-zero and odd-field lower bound nine, explicit quadratic-root construction, unique binary optimum, and exhaustive ternary minimum 13. The contributions here are the two determinant pencils, exact dyadic transition and its modular sharpness, and the higher ternary lifting and enumeration in [the separate proof](paley17-ternary-precision.md). For each h≥2, exactly 4,148·3^{7(h−1)} labelled diagonals at modulus 3^h attain the minimum rank 13. Among the 36 earlier optimum base-field orbits, 35 lift with seven free ternary digits per stage, and one orbit of size 68 is obstructed modulo 9. Both the finite enumeration and a direct Schur check through 3^128 are reproducible from the labelled graph.
