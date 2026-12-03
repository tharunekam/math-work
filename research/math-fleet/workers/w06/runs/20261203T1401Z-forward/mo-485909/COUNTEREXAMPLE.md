# A counterexample for every finite exponent in MO 485909

The question concerns an arbitrary sequence in the noncommutative \(L_p\) space of a von Neumann algebra equipped with a normal semifinite faithful trace. If the sequence converges to \(x\) in \(L_p\)-norm and bilaterally almost uniformly, must it converge almost uniformly when \(p\ge2\)? The answer is negative for every finite \(p\ge2\) and affirmative at \(p=\infty\). [Original question](https://mathoverflow.net/q/485909)

## The algebra and sequence

For \(j\ge1\) put \(d_j=2^j\), and let \(H=\bigoplus_{j\ge1}\mathbb C^{d_j}\). On \(H\) take the algebra \(M=\prod_{j\ge1}^{\ell^\infty}M_{d_j}(\mathbb C)\) acting blockwise. This is a von Neumann algebra because it is the commutant of the coordinate block projections. For \(a\in M_+\), put

\[
\tau(a)=\sum_{j\ge1}\frac{\operatorname{Tr}(a_j)}{d_j}.
\]

This trace is faithful because a positive matrix with trace zero vanishes. For an increasing bounded net of positive elements, normality follows by taking the suprema over the net and over finite sets of coordinates in either order, using normality of each finite-dimensional trace. The finite-coordinate central truncations of any \(a\in M_+\) increase to \(a\), have finite trace, and lie below \(a\), which gives semifiniteness.

List all pairs \((j,k)\), \(1\le k\le d_j\), in increasing order of \(j\) and then \(k\). Let \(x_{j,k}\) be the matrix unit \(E_{1k}\) in block \(j\) and zero elsewhere. This gives a sequence because every block is finite. The block index tends to infinity along this enumeration.

## Norm and bilateral convergence

The positive operator \(\lvert x_{j,k}\rvert\) is \(E_{kk}\) in block \(j\). Every positive power of this projection equals itself. Thus each term belongs to \(L_p(M,\tau)\), and for every finite \(p\ge1\)

\[
\lVert x_{j,k}\rVert_p^p=\tau(E_{kk}^{(j)})=d_j^{-1}\longrightarrow0 .
\]

Given \(\varepsilon>0\), take \(J\) large enough that \(\sum_{j\ge J}2^{-j}<\varepsilon\). Define a projection \(e\) by \(e_j=I\) for \(j<J\) and \(e_j=I-E_{11}\) for \(j\ge J\). The trace of \(1-e\) is exactly that geometric tail. For every term in a block \(j\ge J\), \(ex_{j,k}=0\). Hence the bilateral compressions \(ex_{j,k}e\) vanish throughout a tail, which proves bilateral almost uniform convergence to zero.

## Failure of almost uniform convergence

Take any projection \(e\in M\) satisfying \(\tau(1-e)<1/2\). Its coordinates are arbitrary orthogonal projections. Since every term of the trace sum is nonnegative, \(\operatorname{Tr}(I-e_j)/d_j<1/2\) separately for each \(j\). Thus \(\operatorname{rank}(e_j)>d_j/2\). With \(u_1,\dots,u_{d_j}\) the standard unit vectors in the block,

\[
\sum_{k=1}^{d_j}\lVert e_j u_k\rVert_2^2
=\operatorname{Tr}(e_j)>d_j/2.
\]

For each \(j\) choose \(k\) with \(\lVert e_j u_k\rVert_2>1/\sqrt2\). The operator \(E_{1k}e_j\) takes \(v\) to \(u_1\langle e_j u_k,v\rangle\), up to the convention for the inner product. Its operator norm is exactly \(\lVert e_j u_k\rVert_2\). There is therefore a term \(x_{j,k}\) with \(\lVert x_{j,k}e\rVert_\infty>1/\sqrt2\) in every block. The right compressions fail to converge to zero. This holds for every \(e\) with the specified trace deficit, as required to disprove almost uniform convergence.

At \(p=\infty\), the assumed norm convergence is operator-norm convergence and \(e=1\) witnesses almost uniform convergence. The counterexample has infinite total trace and uses nonselfadjoint elements. The question permits both.

## Formal statement fidelity

A formal disproof at \(p=2\) suffices to refute the universal claim on \(p\ge2\). The sum of normalized traces supplies the cut-projection trace deficit. The finite-coordinate Hilbert norm supplies the operator norm of the displayed rank-one maps. The quantifier that refutes almost uniform convergence includes all orthogonal matrix projections in all blocks. The source does not assume a martingale, a finite tracial state, or self-adjoint terms.
