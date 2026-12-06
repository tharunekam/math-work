# Intrinsic graph degree and an improved cubic obstruction

Follow-up to ../general-graph-degree/GENERAL_GRAPH_DEGREE.md. The preceding bound depends on graph degree after a vertex switch. This note removes arbitrary high-degree Cayley terms without changing *any* compatible split, and gives a sharper obstruction in the cubic case. It is analytic research, not a solution of the prize root or a claim of adjudicated originality. The cohomological fact used below is the elementary splitting of extensions of binary vector spaces by F₂.

## 1. Exact gauge invariance of mixed compatibility

For any f:V→F₂ with f(0)=0, replace the old direction sign t(L) by t'(L)=t(L)+δ_line f(L), where δ_line f(span(u,v))=f(u)+f(v)+f(u+v). Replace graph g(x,y) by g'(x,y)=g(x,y)+f(x+y).

Old compatibility is unchanged because the added line sign is the triangle coboundary of the old pair labels f(x+y); its four-face sum is zero on every tetrahedron. The same holds for every mixed split A,B: in the exact collision-grid law, replace α(a,c) by α(a,c)+f(a+c), and β(b,d) by β(b,d)+f(b+d). Each image edge has exactly that difference, so its g label changes by the same bit. All grid equations remain true with the original potential p, and the transformation is involutive. Thus the entire compatible-split collection is preserved, not just diagonal 3+3 suppression. Graph vertex switches also preserve mixed compatibility by changing p(a,b) by the vertex-switch value at a+b.

Normalize g to q(x,y)=g(x,y)+g(0,x)+g(0,y), so q symmetric and q(x,0)=q(x,x)=0. Adding f(x+y) followed by renormalizing changes q to q+∂f, with ∂f(x,y)=f(x)+f(y)+f(x+y). These transformations are called gauge transformations here.

## 2. Exact computable intrinsic degree

Define the associativity defect
```
C(x,y,z)=q(x,y)+q(x+y,z)+q(y,z)+q(x,y+z).
```
It is invariant under q↦q+∂f because the defect of ∂f is zero by cancellation. It vanishes whenever any argument is zero.

**Theorem.** Either C=0 and q is gauge-equivalent to zero, or the minimum total squarefree Boolean degree among all normalized gauge-equivalent q is exactly the degree of C. In particular a graph with an arbitrary high-degree Cayley summand can have small intrinsic degree.

Proof. If C=0, the product V×F₂ with operation
```
(x,a)+(y,b)=(x+y,a+b+q(x,y))
```
is associative by C=0, commutative by symmetry, has identity (0,0) by normalization, and has exponent two by q(x,x)=0. It is a binary vector space, and projection to V is a surjective linear map. Choose a linear section x↦(x,f(x)). The homomorphism equation gives q=∂f. Conversely every such boundary has defect zero.

For the degree assertion, in a fixed basis write q as a sum of homogeneous squarefree components q_d in two endpoint blocks. Each is symmetric, has no monomials with an empty endpoint block, and has zero diagonal: off-diagonal monomial pairs cancel on the diagonal, and a diagonal coefficient of x_I y_I would survive as x_I, so every such coefficient is zero. The operator q↦C preserves total homogeneous degree exactly, allowing cancellation to zero: in q(x+y,z), each squarefree first-block monomial expands to terms selecting distinct coordinates from the x and y blocks, and the second block is separate; similarly for q(x,y+z). There is no degree reduction by Boolean idempotence in these substitutions. Likewise ∂ on one-variable normalized polynomials preserves homogeneous degree: the degree-d monomial x_S has boundary Σ_{∅≠I⊊S} x_I y_(S\I). Thus for every d>deg C, q_d has zero defect and is a boundary by the preceding splitting proof. Subtract these boundaries to obtain a representative of degree at most deg C. No representative can have smaller degree, since the defect operator does not increase it. QED.

A canonical representative is even simpler to compute. Write c_{I,J} for the coefficient of x_I y_J. For each S of size ≥2, set I={min S}, J=S\I, and take f's coefficient on x_S to be c_{I,J}. Then q*=q+∂f has zero coefficients at these distinguished disjoint splits. Any boundary with this normalization vanishes, because the distinguished split coefficient of ∂f is exactly the coefficient of x_S in f. This also holds separately in each homogeneous degree. Hence the canonical q* has degree exactly deg C if C≠0, and is zero otherwise. The algorithm is independent of how the original graph was presented, up to the chosen basis/order, and supplies a checkable decomposition.

Since C vanishes when any argument is zero, every nonzero monomial of C involves all three argument blocks. Therefore intrinsic degree is either absent (C=0) or at least three. The general graph degree barrier from the previous note now applies with D=deg C, not raw graph degree. The gauge transformation preserves the full set of successful old and mixed splits.

## 3. Sharper cubic bound via the associator itself

If deg C≤3, it is trilinear (each nonzero monomial has one variable from each of three blocks). Independently of degree, symmetry and normalization of q imply
```
C(x,y,z)=C(z,y,x),
C(x,y,x)=0,
C(x,y,z)+C(y,z,x)+C(z,x,y)=0.
```
For the last identity, let A(x,y,z)=q(x,y)+q(x+y,z). Then C(x,y,z)=A(x,y,z)+A(y,z,x), by symmetry of q. Summing cyclically cancels. The reversal and outer-repeat identities follow by symmetry and commutativity of addition.

Call H associative if C vanishes on H³. By Section 2 on H, q|H²=∂f_H. Then for an affine plane x+L⊆H the graph triangle parity is δ_line f_H(L), constant on the four triangles; the two vertex-switch terms in q and the f_H endpoints cancel in each triangle. Under all-anchor suppression the old t(L) must be 1+δ_line f_H(L) for every L≤H. This is internally compatible throughout H (a constant-one coloring plus a pair coboundary).

Suppose H associative, dimension h, with basis e_1,...,e_h and complement Z. To extend H by z∈Z it suffices to enforce only
```
C(z,e_i,e_j)=0    for all ordered i,j (h² linear equations),
C(z,z,e_i)=0     for all i (h quadratic equations).
```
Indeed all one-z terms vanish by trilinearity and reversal/cyclic identities. All two-z terms vanish by reversal, the outer-repeat identity, and the second family. The three-z term vanishes by the outer-repeat identity. Expanding C on triples in H+⟨z⟩ leaves only these terms and old H³ terms, hence zero. Conversely these equations are necessary for an associative extension.

The indicator of the simultaneous zero set on Z is a Boolean polynomial of degree at most h²+2h and has value 1 at 0. The elementary parity proof in the preceding note gives a nonzero extension whenever m−h>h²+2h. More quantitatively, at least 2^(m−h−h²−2h) complement choices (including zero) work when that exponent is nonnegative.

If the old template has no internally compatible k-set and complete diagonal suppression holds, every associative H has 2^h≤k−1. Take maximal H and write L=floor(log₂(k−1)). Then
```
m ≤ h²+3h ≤ L²+3L.
```
This improves the preceding cubic zero-square bound and is invariant under arbitrary high-degree Cayley terms. If C=0 the whole old template is compatible under complete suppression, so that case is even more restrictive.

The cubic method can be extended by counting coefficients of higher-degree associator restrictions, but the meaningful open route remains high intrinsic degree or partial suppression. None of these obstructions alone proves the Ramsey asymptotic endpoint.

## 4. Reproducibility

The independent audit recovers the full ANF of arbitrary normalized graph truth tables with high-degree Cayley additions, constructs the canonical gauge, evaluates associators on all triples, and recovers their ANF to check the exact intrinsic degree equality (including pure Cayley graphs). It checks grid gauge invariance and cubic trilinearity/identities, plus extension criteria and parity. For 11-dimensional cubic cases the complete basis test is used for every complement, with full triple expansion on a deterministic sample. All other cubic cases test every triple of every proposed extension.

Audit output: {"graphs":86,"tripleDefects":2321664,"highDegreeReduced":50,"pureCayley":36,"cubicGraphs":36,"cubicExtensions":2160,"cubicDirectTriples":619864,"cubicStrictBudget":15,"gridEdgeGaugeChecks":20640}.

Lean companion candidates formalize the associator cancellation, symmetry identities, twisted product associativity and mixed edge gauge identity. The complete degree decomposition and geometric arguments remain analytic. Local Lean unavailable; pinned hosted check pending. No official root checker, independent novelty review or submission.
