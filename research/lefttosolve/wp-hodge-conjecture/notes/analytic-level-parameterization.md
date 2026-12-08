# Analytic regular-level parametrization (conditional; staged)

The ambient analytic normal chart e has e(z₀)=0, L(e(z))=s(z), and a local analytic inverse at 0. Assume continuous complex-linear maps B:K→E and P:E→K with L B=0, P B=id, and image(B)=ker(L).

Take V=B⁻¹(e.target), U=e.source, φ=e⁻¹∘B, ψ=P∘e. Both V and U are open and contain their respective base points. The two compositions are analytic germs at 0 and z₀, respectively. On V, ψφ=PB=id. For z∈U with s(z)=0, e(z) belongs to ker L, so e(z)=Bk for some k, hence BPe(z)=Bk=e(z); consequently φψ(z)=z. The same argument gives the exact image φ(V)=U∩s⁻¹(0). No chartwise injectivity or extra topological comparison hypothesis is needed.

Finite-dimensional realization: for E=C^d, choose a pivot j with L(e_j)≠0, take w=e_j/L(e_j), and let K be the coordinate subspace with jth coordinate zero. For k∈K set Bk=k−L(k)w and let P delete the pivot coordinate (or zero it in E). Then L B=0, P B=id, and B P y=y whenever L y=0. This is a d−1 dimensional model; its dimension and continuous-linear maps still need the explicit finite-coordinate Lean adapter. The current theorem assumes B and P instead of asserting this adapter.

The staged theorem proves analytic germs at the two base points, not global analyticity on U and V. To obtain a fully analytic atlas, shrink to neighborhoods where both ambient chart directions are analytic. The global very-ample graph-chart instantiation, algebraic smoothness, support realization and period comparison are still open. Neither this file nor its staged analytic-normal-chart dependencies have a native verdict.

Pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474: Analytic/Linear.lean df061f57a0de58779050ebdcb0b8b8fba45791a0; Analytic/Composition.lean d4c0139b0ff4c1b61df8e4e32ad0cca8036b19bc; OpenPartialHomeomorph/Defs.lean c9563195b3dc36d26b54d38151040f7cec1bd5a4.
