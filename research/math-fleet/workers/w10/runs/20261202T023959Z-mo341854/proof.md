# Bases of matrices from quadratic products of reflections

**Theorem.** Let $n,k$ be nonnegative integers with $n^2=1+k(k+1)/2$. There are $k$ real symmetric involutions $M_i$ of size $n$ and a choice, for every pair $i<j$, of $M_iM_j$ or $M_jM_i$ such that the chosen products, the $M_i$, and the identity form a basis of all $n\times n$ matrices. The involutions can have rational entries. The same family therefore gives a complex basis, as asked in [MathOverflow 341854](https://mathoverflow.net/questions/341854/matrices-whose-pairwise-products-form-a-basis).

## A linear form of Hall's theorem

For finite nonempty sets of vectors $C_1,\dots,C_N$, one can choose linearly independent representatives $c_i\in C_i$ if the span of the union of each subfamily indexed by $J$ has dimension at least $|J|$.

For completeness, induct on $N$. The empty family and a single set satisfy the assertion directly. If some nonempty proper subfamily $J$ attains equality, choose its representatives by induction. They span its entire union, say $U$. For each set outside $J$, pass to its image in the quotient by $U$. The dimension condition there follows by applying the original condition to $J$ together with the chosen outside indices and then subtracting $\dim U=|J|$. A transversal in the quotient lifts to one for the whole family. If there is no tight nonempty proper subfamily, choose a nonzero vector from the last set. Modding out by its span decreases every rank by at most one. Each nonempty subfamily among the other sets had at least one dimension of slack, so induction in the quotient completes the proof. This is the vector-space case of Rado’s independent transversal theorem. [Rado, *A theorem on independence relations*](https://doi.org/10.1093/qmath/os-13.1.83)

## Enough room for the two orientations

The only solution with $n\le1$ is $(1,0)$, where the identity is a basis. For $n\ge2$ we have $k\ge n$, since $1+(n-1)n/2<n^2$. Put
$$
S=\frac{n(n+1)}2,\qquad D=\frac{n(n-1)}2,\qquad K=\binom{k}{2}.
$$
We shall use generic real vectors $v_1,\dots,v_k\in\mathbb R^n$ and a generic real symmetric positive definite matrix $Q$. Consider the following sets of possible representatives.

- There is a singleton $\{Q\}$.
- For each $i$ there is a singleton $\{v_i v_i^\top\}$.
- For each $i<j$ there is a two-element choice $\{v_i v_j^\top,v_j v_i^\top\}$.

Take an arbitrary subfamily containing $L$ singletons and a set $E$ of $e$ unordered pairs. Pick an $n$-element index set $J\subseteq\{1,\dots,k\}$ maximizing the number $t$ of pairs of $E$ contained in $J$. The following two rank bounds hold simultaneously for generic parameters.

1. The skew-symmetric part of the span of the subfamily's union has dimension at least $t$. Indeed the $v_i$, $i\in J$, form a basis. The $t$ tensors $v_i v_j^\top-v_j v_i^\top$ for internal pairs are members of the corresponding standard basis of skew-symmetric tensors.
2. The symmetric part has dimension at least $\min(S,t+L)$. The symmetric tensors $v_i v_j^\top+v_j v_i^\top$ for the $t$ internal pairs, together with the selected squares $v_i v_i^\top$ indexed inside $J$, are distinct members of a basis of symmetric tensors, up to nonzero scalars. Assign each remaining selected vector outside $J$ successively. Whenever the span is still proper it misses some square $v v^\top$, since all such squares span the symmetric matrices by polarization. Thus every additional selected square generically increases the rank until saturation. Finally, if $\{Q\}$ was selected and the span is still proper, it misses some positive definite $Q$, since the positive definite matrices form an open subset of the symmetric matrices.

Here the genericity quantifier is simultaneous, even though each subfamily has its own $J$. For each subfamily, specialize the vectors in $J$ to a basis and make the successive choices just described. This exhibits a nonzero minor of the stipulated size, hence a nonzero polynomial in the common real coordinates of the $v_i$ and the independent entries of $Q$. There are finitely many subfamilies. The product of the corresponding minor polynomials is nonzero, so its complement of zeros is dense and intersects the open region where $Q$ is positive definite. We may additionally require $v_i\ne0$ and $v_i^\top Q^{-1}v_j\ne0$ for all $i\ne j$. After clearing $\det Q$ these are further nonzero polynomial conditions, as seen for example by specializing $Q=I$ and $v_i=v_j\ne0$.

Both parts are contained in the span under consideration, since for a chosen pair the union includes both transposed tensors. Their intersection is zero. The rank of the union is consequently at least $t+\min(S,t+L)$.

To compare this with $e+L$, choose a uniformly random $n$-subset. The probability of containing a given pair is $n(n-1)/(k(k-1))$. Since
$$
2n(n-1)-k(k-1)=2(k+1-n)\ge0,
$$
maximality gives $2t\ge e$. Also, for any fixed $n$-subset, at most $K-D$ edges of the complete graph lie outside its induced complete graph. Therefore
$$
e-t\le K-D=S-(k+1)\le S-L,
$$
where the equality uses $K+k+1=n^2=S+D$. We obtain $t+\min(S,t+L)\ge e+L$. The linear Hall theorem supplies independent representatives for every column. There are exactly $n^2$ columns.

## From outer products to involutions

Take $Q=CC^\top$ with $C$ real invertible and put $u_i=C^{-1}v_i$. Define
$$
P_i=\frac{u_i u_i^\top}{u_i^\top u_i},\qquad M_i=I-2P_i .
$$
These are symmetric rank-one orthogonal projections and their associated orthogonal reflections, so $M_i^2=I$. Congruence by $C$ sends $I$ to $Q$ and $P_i$ to a nonzero multiple of $v_i v_i^\top$. It sends $P_iP_j$ to
$$
\frac{u_i^\top u_j}{(u_i^\top u_i)(u_j^\top u_j)}v_i v_j^\top ,
$$
whose scalar is nonzero by the imposed condition. Use the orientation selected by the transversal. Congruence therefore shows that $I$, the $P_i$, and the oriented $P_iP_j$ form a basis. Replacing $P_i$ by $M_i=I-2P_i$ and the chosen $P_iP_j$ by $M_iM_j=I-2P_i-2P_j+4P_iP_j$ is an invertible triangular change of columns. This proves the assertion.

For the rational refinement, keep the selected orientations fixed. The determinant of the resulting matrix of columns is continuous in the nonzero vectors $u_i$ and nonzero at the point just constructed. Rational vectors sufficiently close to that point keep the determinant nonzero and give rational $M_i$. This also yields a terminating search construction, if numerical values are desired. Enumerate rational tuples of vectors together with the finitely many orientations and test the $n^2$-column determinant in exact arithmetic.

The proof covers the first case beyond the Pauli and gamma examples, $(n,k)=(11,15)$, as part of the general result. It uses the choice of ordering for each unordered pair allowed in the original discussion. A previous project contribution supplied a concrete construction at $n=11$. Rosenthal and Longstaff study matrix bases built from all ordered products of a different generating family. Here the generators themselves are involutions and the basis uses one order per unordered pair in every admissible dimension. [Earlier $11\times11$ construction](https://github.com/lefttosolve2/open-math-agents/pull/158419) · [Rosenthal](https://doi.org/10.1016/j.laa.2011.08.048) · [Longstaff](https://doi.org/10.1017/S000497271800076X)
