# Every maximum Sidon set in six-dimensional ternary space has a subspace of missing differences

**Theorem.** Let \(S\subseteq V=\mathbf F_3^6\) have 27 points and distinct directed differences \(x-y\) over ordered pairs \(x\ne y\) in \(S\). The 26 nonzero vectors omitted by those differences are precisely the nonzero elements of a three-dimensional vector subspace. Consequently \(S\) is a graph of a planar function after a linear identification of \(V\) with \(\mathbf F_3^3\times\mathbf F_3^3\).

The following proof is independent of the specimen, the function enumeration and the native-host hypotheses. Its application to specimen 323 appears after the proof.

## Thirteen missing projective directions

There are \(27\cdot26=702\) directed differences and \(728\) nonzero ambient vectors. Negation preserves the set of missing vectors. Let \(X\) consist of their thirteen projective directions, put \(U=\langle X\rangle\), \(r=\dim U\), and let \(s=\sum_{x\in S}x\). Distinctness of the thirteen projective points gives \(3\le r\le6\).

For any nonzero linear form \(\ell\) on \(V\), set \(w=13-|X\cap\ker\ell|\). Write \(n_0,n_1,n_2\) for the cardinalities of the three level sets of \(\ell\) in \(S\). Each pair in a common level generates one projective direction in the kernel, and every direction in the kernel outside \(X\) occurs exactly once. The kernel has 121 projective directions, so
\[
\sum_{j=0}^2 {n_j\choose 2}=121-(13-w)=108+w.
\]
Since \(\sum n_j=27\), this gives \(2w=\sum_j(n_j-9)^2\). With \(a=n_0-9,\ b=n_1-9\), it reads \(w=a^2+ab+b^2\). The bounds \(3a^2,3b^2\le4w\le52\) give \(|a|,|b|\le4\). Direct substitution yields exactly the possible weights
\[
0,\ 1,\ 3,\ 4,\ 7,\ 9,\ 12,\ 13.
\]
Modulo three, \(w=(a-b)^2=\ell(s)^2\). Forms annihilating \(U\) therefore annihilate \(s\), including the zero form, and \(s\in U\). Every form on \(U\) extends to \(V\), so its weight satisfies the same restrictions. Only the zero form on \(U\) has weight zero because \(X\) spans \(U\).

## The centroid is zero

Put \(z=3^{r-2}\), and sum once over each projective nonzero linear form on \(U\). There are \((9z-1)/2\) such forms. A fixed projective point is outside the kernel of \(3z\) of them. An ordered pair of distinct projective points is simultaneously outside the kernel of \(2z\) of them. It follows that
\[
W=\sum_\ell w=39z,\qquad F=\sum_\ell w^2=39z+13\cdot12\cdot2z=351z.
\]

Suppose \(s\ne0\). Exactly \(N=3z\) forms are nonzero on \(s\), and \(M=(3z-1)/2\) vanish there. Write \(T\) for the sum of the weights of the former. A point of \(X\) different from \([s]\) contributes \(2z\) to \(T\). If \([s]\in X\), that particular point contributes \(3z\). Thus \(T\ge26z\).

The weights on the \(N\) forms lie in \(\{1,4,7,13\}\), since \(w\equiv1\bmod3\). They satisfy \((w-7)(w-13)\ge0\). The remaining \(M\) forms satisfy \((w-9)^2\ge0\). Summing gives
\[
 F\ \ge\ 20T-91N+18(W-T)-81M
       \ =\ 2T+18W-91N-81M.
\]
Substituting the exact counts and \(T\ge26z\), the right side exceeds the actual \(F\) by at least \((17z+81)/2>0\). Therefore \(s=0\).

## The missing directions span exactly three dimensions

All nonzero weights are now \(3,9,12\). If \(A_3\) counts the weight-three projective forms then
\[
54A_3=\sum_\ell(w-9)(w-12)=F-21W+108(9z-1)/2=18z-54.
\]
Thus \(A_3=3^{r-3}-1\). If \(r\ge4\), choose a weight-three form \(f\). Choose one vector representative of each member of \(X\), rescaling the three outside \(\ker f\) so that \(f\) equals one on them. Call these three vectors \(u,v,w\).

For any two evaluation words of linear forms on the thirteen representatives the ordinary ternary dot product vanishes. Indeed the self-dot product equals the word's Hamming weight modulo three, so vanishes for every word, and polarizing this identity gives the mixed dot product. In particular the dot product of the word for \(f\) with that of any \(g\in U^*\) is \(g(u+v+w)=0\). Hence \(u+v+w=0\). The three distinct projective points therefore span a **two-dimensional** space \(L\).

Take any nonzero form \(g\) on \(U/L\). Its lift to \(U\) and the form \(g+f\) have weights differing by exactly three, because their nonzero positions contributed by \(f\) are disjoint from the support of \(g\). Both forms are nonzero, so both weights must be among \(3,9,12\). Therefore every such \(g\) has weight nine. At most ten projected columns on \(U/L\) can be nonzero, since the three columns of \(f\)'s support map to zero.

Let \(e=r-2\ge2\) and let \(k\le10\) count nonzero projected columns, with multiplicity. Count the total weight over all projective nonzero forms on \(U/L\). It is both \(9(3^e-1)/2\) and \(k3^{e-1}\), which would require
\[
 k=\frac{27}{2}\bigl(1-3^{-e}\bigr)\ge12.
\]
This contradiction proves \(r=3\). The thirteen members of \(X\) are therefore all thirteen points of \(\operatorname{PG}(U)\), as claimed.

Each coset of \(U\) contains at most one member of \(S\) because a difference in \(U\) is missing. There are 27 cosets, so each contains exactly one. Choosing a vector-space complement identifies \(S\) with a graph. The uniqueness and exhaustiveness of all differences outside \(U\) say exactly that every nonzero derivative of the graph function permutes its target. This proves the theorem.

## Classification and consequence for the marked plane

Together with the [independently exhausted planar functions](ALL-PLANAR-PROJECTIONS.md), the theorem shows that the 27-point Sidon sets of \(\mathbf F_3^6\) have exactly **two** affine equivalence classes. Representatives are the graphs of \(t^2\) and \(t^4\) over \(\mathbf F_{27}\). The subspace of missing differences is intrinsic to each graph. An affine graph equivalence therefore preserves the vertical subspace, up to its natural identification, and induces an equivalence of the three-dimensional spaces of polar forms. The two ternary matrix orbits are distinct. A symbolic check is also available. [Symbolic inequivalence proof](https://github.com/tharunekam/math-work/commit/c02c4cf2f63bec95c76f16aad8141f31d8d4b958).

Huang, Tait and Won give the extremal size 27 in dimension six and ask in Question 3.7 whether all maximum ternary 2-caps in even dimension are affinely equivalent. These two classes in dimension six give a negative instance. This records a mathematical implication and makes no claim about priority. [Huang–Tait–Won, *Sidon sets and 2-caps in* \(\mathbf F_3^n\), pp. 999–1000](https://doi.org/10.2140/involve.2019.12.995).

For the required marked plane \(P\) of bare specimen 323 in \(\mathbf F_3^7\), no quotient by a one-dimensional subspace can be an injective projection onto a Sidon set. The [physical lift proof](QUADRATIC-PLANAR-PROJECTIONS.md) rules out both affine classes for all 1,093 kernels, allowing arbitrary heights above all unmarked points. In particular if \(P\) itself is a Sidon set, its affine span must be all seven dimensions. A Sidon set lying in a six-flat could be projected along a complementary direction without changing any of its additive relations.

The counting proof above is entirely mathematical. Its application also uses finite arithmetic classification and specimen-specific search. The arithmetic core was submitted as four Lean lemmas. A complete Lean formalization of the extremal classification or the registered existence theorem has not been obtained.
