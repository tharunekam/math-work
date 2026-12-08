# Secondary term for the fixed offset 19

Let \(N(X)\) count \(1\le n\le X\) with row \(n\bmod 19\in\{1,2,7,8,10,11,12\}\) for which \(p=20n-19\) has no solution to the divisor-pair test at \(x=4n\). This count ranges over all such integers. Put \(L=\log X\), \(Y=\log L\). For a nonempty collection \(A\) of units modulo 19 define
\[
 K_A=\frac{1}{\Gamma(|A|/18)}
 \lim_{s\downarrow1}(s-1)^{|A|/18}
 \prod_{q\bmod19\in A}(1-q^{-s})^{-1},
\]
where the product is over primes. Write \(K_C\) for \(A=\{1,7,11\}\) and \(K_1\) for \(A=\{1\}\). Both limits are positive. The local obstruction has the expansion
\[
 N(X)=K_C\,X L^{-5/6}+X L^{-17/18}P_6(Y)+O(X L^{-11/6}),
 \qquad [Y^6]P_6=\frac{K_1}{36\cdot18^6}
                =\frac{K_1}{1\,224\,440\,064}.
\]
In particular the noncubic part has a positive leading term of exact order \(X(\log\log X)^6/(\log X)^{17/18}\).

## Factor patterns

Integers whose prime factors all lie in \(C\) contribute the first term. Each remaining exceptional integer has one of 38 prime-residue multisets after all factors \(1\bmod19\) are removed. The prior 145-state proof gives the necessary 41 profiles or the cubic subgroup. The complete finite replay in `secondary-profile.mjs` computes all divisor residues from each profile by successive subset products and tests both literal divisor congruences. Exactly three of the 41 profiles admit a pair. In the other 38 cases the entire divisor-residue set depends only on that multiset. This proves sufficiency for every factorization with the given residues. Additional primes in residue 1 preserve that set. The possible nonidentity residues for these 38 multisets are \(R=\{2,4,5,8,10,12\}\). The numbers of profiles of total sizes one through six are \(4,9,12,8,4,1\).

The unique size-six multiset is \((2,2,2,10,10,10)\). Since \(10\equiv 2^{-1}\pmod{19}\), its possible divisor residues are exactly \(2^j\) for \(-3\le j\le3\). These are the seven residues in the second maximal palette in row 1. They are all realized by \(n=2^3 29^3\).

## Euler product and coefficient extraction

For complex variables \(z=(z_r)_{r\in R}\) use local weights \(w_1=1\), \(w_r=z_r\) on \(R\), and zero on all other prime residues, including the prime 19. The product
\[
 F(s,z)=\prod_{q\ne19}(1-w_{q\bmod19}q^{-s})^{-1}
\]
counts with multiplicity. Hence its partial-sum coefficient \([z^{\mathbf m}]\) counts precisely the integers whose nonidentity prime-factor residues form \(\mathbf m\). Put \(\alpha(z)=(1+\sum_{r\in R}z_r)/18\) and
\[
 H(z)=\frac{1}{\Gamma(\alpha(z))}
       \lim_{s\to1+}F(s,z)\zeta(s)^{-\alpha(z)}.
\]
For \(|z_r|\le1/10\), Dirichlet character orthogonality modulo 19 factors \(F\) into powers of the 18 Dirichlet \(L\)-functions times a holomorphic Euler product. Explicitly the exponent of \(L(s,\chi)\) is \(\tfrac1{18}\sum_{a\in(\mathbb Z/19)^\times} w_a\overline{\chi(a)}\). The remaining logarithm begins at \(q^{-2s}\) and converges absolutely, locally uniformly for \(\Re s>1/2\). The principal character contributes \(\zeta(s)^{\alpha(z)}(1-19^{-s})^{\alpha(z)}\). In a fixed zero-free region for this single modulus the remaining powers use the logarithms continued from \(\Re s>1\). Their polylogarithmic growth is uniform on this compact polydisc after narrowing the region by a fixed constant. The coefficientwise absolute majorant is the ordinary zeta function because every local weight has modulus at most one. These are the type-\(T\) hypotheses of Chang and Martin, Appendix A, with uniform constants.

Their Theorem A.13 with one leading term gives uniformly on the polydisc
\[
 \sum_{n\le X}[n^{-s}]F(s,z)
 =X L^{\alpha(z)-1}H(z)+O(X L^{\sup\Re\alpha-2}),
 \qquad \sup\Re\alpha=(1+6/10)/18.
\]
The notation inside the sum denotes the \(n\)-th Dirichlet coefficient. Cauchy's formula on the fixed torus extracts any of our finitely many monomials with the same order of error. Consequently the polynomial is given explicitly by the finite coefficient operation
\[
 P_6(Y)=\sum_{\mathbf m\in\mathcal M_{38}} [z^{\mathbf m}]\,
         H(z)\exp\!\left(\frac{Y}{18}\sum_{r\in R}z_r\right).
\]
Its largest-degree term can only come from the unique six-factor pattern and the constant coefficient \(H(0)=K_1\). The repeated multiplicities supply the denominator \(3!3!=36\). For the pure cubic subgroup, Chang and Martin's congruence-semigroup asymptotic with one term supplies the remainder \(O(X L^{-11/6})\). The coefficient-extraction remainder above is of smaller order since \((1+6/10)/18-2<-11/6\).

The classification sources and integer replays are included in this directory. The analytic estimate applies a published theorem in the accompanying argument. [Chang and Martin, Theorems 3.4 and A.13](https://arxiv.org/pdf/1908.00035).
