# A reflection-symmetric ternary value fixes a field of constant trace

Let $C$ be a continuously differentiable ternary cubic field satisfying JD Jones's fourth-order midpoint jet equation on a connected open subset of Euclidean three-space. Suppose its trace vector is constant. If even one value has full essential support and is invariant under an orthogonal reflection across a plane, then $C$ is constant on the whole domain. Neither a choice of varying reflection planes nor global reflection symmetry of the field is part of the hypothesis.

## Pointwise proof

Consider one reflection-symmetric value with full support. Let $y$ be a normal to the reflection plane. Its restriction to the plane is a nonzero cubic. Indeed, an invariant cubic whose restriction vanishes has the form $y^2\ell(x,z)$ and depends on at most two linear coordinates. Choose a unit maximizer $e_z$ of the plane restriction and a unit tangent $e_x$ in the plane. By oddness, $c=C_{zzz}>0$. The derivative on the circle gives $C_{xzz}=0$. Reflection rules out all terms with an odd number of $y$ indices. Thus the cubic is
\[
 c z^3+3a x^2 z+3b y^2 z+u x^3+3w x y^2.
\]
The second derivative on the circle at $e_z$ is $6a-3c$, so $a\le c/2$. This estimate uses only the restriction to the plane; the maximizing vector need not be a three-dimensional maximum.

Use the 21 trace-free jet coordinates and 45 fourth-order equations of HarmonicTernary.md. The rational polynomial row module of this matrix contains the following rows for each of its 21 coordinate rows $e_j^t$:
\[
 c^2w(a-c)e_j^t,\qquad c a b(a-c)e_j^t,\qquad c b u(a-c)e_j^t.
\]
The packaged verifier reconstructs all 63 integer combinations after clearing their positive denominators. It multiplies each combination back in all 1,470 degree-four coordinates. Its selected square submatrix has rank 1,444, split into blocks of sizes 377, 345, 381, and 341. The conclusion follows from those checked integer identities, without a real-root inference from finite-field samples.

If a nonzero trace-free jet belonged to the pointwise kernel, $a\ne c$ and $c>0$ would give $w=0$, $ab=0$, and $bu=0$. If $b=0$ the form then depends only on $x,z$. If $b\ne0$ then $a=u=0$ and the form depends only on $y,z$. Both cases contradict full support. The trace-free jet symbol is therefore injective at the given Euclidean value.

## From one value to the connected domain

The trace-free jet space is fixed. Its dimension is 21, and the entries of the quartic matrix depend continuously on the value. An injective value has a nonzero 21-row minor, so its neighborhood in the space of all cubic tensors consists of injective values as well. Constant trace makes each tensor derivative trace-free. Consequently $DC=0$ on the preimage of this value neighborhood. The fiber of the original value is closed by continuity and open by local constancy on balls in that preimage. Connectedness gives the result.

The identical argument applies to each injective value certified in AlignedTrace.md, independently of alignment of the other field values. If a smooth field of constant trace is pointwise reflection-symmetric, either a full-rank value yields this conclusion or the separate moving-rank-at-most-two theorem applies under its regularity hypotheses. The computation here is an exact characteristic-zero certificate. Its Lean port is pending.
