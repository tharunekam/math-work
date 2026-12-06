# Constant trace in a critical direction

Let $C$ be a continuously differentiable field of symmetric cubic tensors on a connected open subset of Euclidean three-space. Assume the fourth-order midpoint equation of JD Jones and suppose the trace vector $\tau$ is constant. If $C(\tau,\tau)$ belongs to the span of $\tau$ at every point, then $C$ is constant. The condition allows $C(\tau,\tau)=0$. When $\tau=0$ this specializes to the trace-free theorem in the accompanying paper.

## An algebraic assertion at one point

Take $\tau\ne0$ and choose $e_3$ along it. Criticality says $C_{133}=C_{233}=0$. Diagonalize $C(e_3,\cdot,\cdot)$ on its orthogonal plane. The zero horizontal trace components then give the ten coefficients
\[
(u,v,a,-u,0,0,-v,b,0,c).
\]
The coefficient order, 21 trace-free derivative coordinates, and 45 quartic equations are specified in HarmonicTernary.md. The vertical trace is $a+b+c$. The algebra below requires only that the particular jet has trace-free slices.

Write $A(c,a,b,u,v)$ for the matrix of fourth-order equations on those 21 coordinates. Its rational polynomial row module contains, for every $j=1,\ldots,21$, the following rows:
\[
c^2a(a+c)e_j^t,\qquad c^2b(b+c)e_j^t,\qquad c^2ab\,e_j^t.
\]
The verifier computes these 63 identities and multiplies them back in all 1,470 degree-four coordinates. At $c=0$, write $t=a+b$ and substitute $b=t-a$. The specialized row module contains $t^3e_j^t$ for all 21 indices. Each of these identities is checked in all 420 degree-three coordinates. Thus at $c=0$ and nonzero trace, the symbol on trace-free jets is injective.

If $c\ne0$ and the kernel is nontrivial, then $a,b\in\{0,-c\}$ and $ab=0$. If either coefficient is $-c$, the trace is zero, already treated in the trace-free theorem. Otherwise $a=b=0$ and the cubic is
\[
c z^3+u(x^3-3xy^2)+v(3x^2y-y^3).
\]
For $(u,v)\ne(0,0)$, rotate the $x,y$ plane to write its binary summand as a nonzero multiple of $x^3-3xy^2$. The unrestricted symbol of $z^3+x^3-3xy^2$ has rank 30. A specified 30-row minor with arbitrary symmetric derivative slices has determinant 139 modulo 1009.

Independent nonzero scalings of the two orthogonal summands preserve this unrestricted rank. Write $C=\sum_i C_i$ on mutually orthogonal blocks with each $C_i$ supported on its own block. Let $S$ act by a nonzero scalar $s_i$ on block $i$ and set $C'=\sum_i s_i C_i$. Pull a four-covariant jet $J$ back in all its slots by $S$. Each summand of the lowered fourth-order symbol uses one contraction between $C_i$ and $J$. Its contracted index lies in block $i$. The factor $s_i$ in $C'$ and the factor $s_i$ on the contracted jet slot thus replace exactly the two factors on the free $C_i$ slots of the pulled-back output. The other three free slots belong to $J$. Consequently
\[
\mathcal Q_{C'}(S^*J)^\flat=S^*(\mathcal Q_C(J)^\flat)
\]
as covariant five-tensors with four symmetrized inputs. Both pullbacks are invertible. This proves the rank assertion for every pair of nonzero real coefficients of the orthogonal summands.

We conclude that at any nonzero-trace value aligned as above, a nonzero trace-free jet in the kernel requires a rank-one value.

## The field

Differentiating the constant trace gives trace-free jet slices. The pointwise result forces $DC=0$ at all points of rank at least two. A rank-one cubic with fixed nonzero trace $\tau$ is unique. With indices lowered it equals $(\tau^\flat)^{\otimes3}/\|\tau\|^2$. Its derivative vanishes on the interior of the set where it occurs and on the relative boundary by continuity from the complement. Constant nonzero trace excludes rank zero. This gives $DC=0$ everywhere and hence constancy.

The Node.js verifier verify-aligned-trace.mjs imports the same integer row operations used by the trace-free verifier. Its receipt adds 84 rational row identities and the unrestricted 30-row minor. The original trace-free calculation retains its exact prior output. The analytic proof and these certificates await formalization in Lean.
