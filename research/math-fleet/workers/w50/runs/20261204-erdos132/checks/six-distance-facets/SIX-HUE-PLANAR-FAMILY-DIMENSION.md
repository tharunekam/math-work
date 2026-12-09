# Dimension of six-distance planar configurations

For every \(n\ge 7\), the real semialgebraic family of configurations of \(n\) distinct planar sites with at most six distances, modulo similarities, has dimension at most two. The proof applies to every specified assignment of distance labels to the unordered pairs. It is an ordinary mathematical proof. A separate finite Macaulay computation is investigating a stronger seven-site bound.

## Gram pencils and secants

Fix an assignment using exactly \(k\le6\) labels with squared distances \(s_1,\ldots,s_k\). Anchor the first point at the origin. The Gram matrix of the other \(m=n-1\) points has entries
\[
 G_{ij}=(d_{0i}^2+d_{0j}^2-d_{ij}^2)/2 .
\]
This linear pencil is injective because the squared distances can be recovered from the Gram matrix and all \(k\) labels occur. At \(s=(1,\ldots,1)\) it is positive definite with rank \(m\). Every planar realization supplies a positive semidefinite matrix of rank at most two. Scaling acts by positive scalar multiplication. Fixed labeled squared lengths determine at most finitely many realizations up to congruence, since after placing two distinct labeled sites each further site lies in the intersection of two fixed circles centered at those sites.

Suppose a normalized physical component has dimension at least three. Take an irreducible projective component \(X\) of its Zariski closure, with a Zariski-dense set of real physical representatives and dimension \(d\ge3\). One can choose a maximal-dimensional semialgebraic smooth piece before taking this closure. All matrices in \(X\) have rank at most two. Every secant line lies in the rank-at-most-four locus, which is closed.

For an irreducible projective variety \(Y\) of dimension \(d\), its secant variety has dimension at least \(\min(\dim\langle Y\rangle,d+2)\). To see the stated bound, suppose \(Y\) is nonlinear. The join of a general point \(p\in Y\) with \(Y\) has dimension \(d+1\), since general \(p\) is not a vertex of \(Y\). If the whole secant variety has that same dimension, this join is the entire secant variety by irreducibility. Thus every general \(p\) is a vertex of the secant variety. The projective vertex is linear and closed, so it contains the span of \(Y\), and the secant variety equals that span. The linear case is immediate.

If \(k=6\) and \(X\) spans the whole projective pencil \(\mathbb P^5\), this lemma fills the pencil with secants. This contradicts the positive definite member of rank \(m\ge6\). For \(k\le5\) the ambient projective dimension is already at most four. Consequently in every case the real linear span \(H\) of physical representatives of \(X\) has dimension at most five.

If \(X\) is linear, all matrices in \(H\) have rank at most two. A finite spanning collection of physical matrices has a positive semidefinite sum whose image is the span of their images, so these images all belong to one space of dimension at most two. Its space of symmetric quadratic forms has dimension at most three. This contradicts \(\dim H=d+1\ge4\). Thus \(X\) must be a projective hypersurface of dimension three in a five-dimensional linear space \(H\). Its secants fill \(\mathbb P(H)\), so every matrix of \(H\) has rank at most four.

A positive sum of a physical spanning collection has support of dimension \(r\le4\), common to all matrices in \(H\). On this support \(H\) contains a positive definite form. Its dimension five implies \(r\ge3\).

## Four-dimensional common support

The determinant on \(H\) is a nonzero homogeneous quartic and every cofactor vanishes on \(X\). If \(F\) defines this irreducible hypersurface, \(F^2\) divides that quartic. Indeed every first derivative vanishes on \(X\), which rules out a simple factor in characteristic zero. A linear \(F\) would make \(X\) linear. Thus the determinant is a nonzero scalar multiple of \(F^2\) with \(F\) quadratic.

Choose coordinates in which a positive definite member of \(H\) is the identity. For each \(A\in H\), the characteristic polynomial \(\det(tI-A)\) is a square up to its constant factor. Eigenvalue multiplicities are even. Every traceless \(A\in H\) therefore satisfies \(A^2=\operatorname{tr}(A^2)I/4\). Polarizing gives \(AB+BA=\operatorname{tr}(AB)I/2\) on the four-dimensional traceless subspace. An orthonormal basis for \(\operatorname{tr}(AB)/4\) would give four real symmetric pairwise anticommuting involutions.

Diagonalize the first as \(\operatorname{diag}(I_2,-I_2)\). The second has orthogonal off-diagonal block, which can be made \(I_2\) by a block orthogonal change of coordinates. Each of the other two then has off-diagonal block \(B\) with \(B+B^\mathsf T=0\). The space of real skew \(2\times2\) matrices is one-dimensional. The last two involutions cannot be linearly independent.

## Three-dimensional common support

Here \(H\) is a hyperplane in \(\operatorname{Sym}_3\) and the sites are fixed, distinct template vectors affinely spanning \(\mathbb R^3\). In detail, choose a matrix \(V\) whose columns form a basis of the common support in \(\mathbb R^{n-1}\). The template consists of zero and the rows of \(V\). Its squared lengths vary as \(v^\mathsf T Q v\) for the difference vectors \(v\) and \(Q\in H\). Distinctness follows from any physical realization.

Let the trace annihilator of \(H\) be generated by a symmetric matrix \(C\). It is indefinite because \(H\) contains a positive definite matrix. Equal-colored differences \(v,u\) satisfy \(vv^\mathsf T-uu^\mathsf T\in\mathbb R C\). If \(C\) has rank three, this difference must vanish, since it has rank at most two. Thus two differences have the same hue only when they agree up to sign.

There are more than \(n-1\) distinct unoriented differences among any noncollinear \(n\)-point set. For completeness, take a linear functional injective on its finite directed difference set and apply it to order the points. The \(n-1\) positive differences from the least point already occur. If there are exactly \(n-1\) positive differences, the translated scalar point set contains every positive difference of two of its members. Repeatedly subtracting its smallest positive member shows it is an arithmetic progression. Injectivity on the original difference vectors then makes the vector-valued point sequence an arithmetic progression as well. This excludes the rank-three \(C\) case.

If \(C\) has rank two, put \(U=\operatorname{im} C\). A nonzero multiple \(vv^\mathsf T-uu^\mathsf T\) of \(C\) has image \(\operatorname{span}(v,u)=U\). Hence a difference outside \(U\) is alone in its hue up to sign, and it cannot share a hue with any difference in \(U\).

Project the template into \(\mathbb R^3/U\) and order its occupied levels. There are at least two levels. Let the extreme levels contain \(a,b\) points. From a fixed point in the lowest level each intermediate level contributes at least its cardinality in distinct cross-level difference vectors, at its own height. At the extreme height, the difference set of the extreme levels has at least \(a+b-1\) members. This last estimate follows by ordering the points by a generic linear functional and forming a strictly increasing chain of \(a+b-1\) differences. All representatives have positive height. This gives at least \(n-1\) cross-level hues. If any level contains two points, an additional within-level hue occurs. If all levels are singletons, all differences are cross-level and the arithmetic-progression argument again gives strictly more than \(n-1\) hues. Either option exceeds six when \(n\ge7\).

Both possible common-support dimensions have been excluded. The normalized real dimension is therefore at most two.
