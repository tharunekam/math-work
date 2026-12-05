# A two-omission test for a 2q-site empty arc

Let q>3 be a prime power, Q=q+1, M=q²−1, and x primitive in the quadratic extension. Set w=x^(q−1), X_j=x^(−j), a=w^(−2), b=w^(−1), A=X_(Q−2), B=X_(Q−1), and D=1/(a−b). For 0≤j≤Q−3 put U_j=1/(w^j−a), V_j=1/(w^j−b). Writing L=2q, the finite-field average over z≠0 of P(z)=∏_{i<L}(1−Tr(x^i z)) is 1+x^(L(L−1)/2) H, with

    H = 2 A B D² + Σ_j [X_(2j+Q) U_j V_j
                         + (1+X_Q) X_j D (B V_j − A U_j)].

A nonzero average certifies an empty arc of 2q sites, and hence h((q−1)²−2)≥q.

Expand ∏(1−x^i Z−x^(qi) Z^q). The only possible positive multiple of M among its exponents is M. Indeed the least number of terms j+k solving j+qk=2M is 3q−3>2q and the degree is less than 3M. Exponent M requires q−1 terms of each positive degree. This leaves two omitted indices i,j, with prefactor x^(L(L−1)/2) X_(i+j).

The remaining coefficient is h_(Q−2)(a,b,w^i,w^j), with h the complete homogeneous symmetric polynomial. The original direction factors comprise two full cycles missing the final factors of directions a and b. Each full cycle contributes only its constant term below degree Q. Expanding the inverse of the four omitted factors gives h, since (−1)^(Q−2)=1. This symmetric polynomial is the third divided difference of f(T)=T^(Q+1)−T at the four indicated nodes. Removing the linear term leaves the third divided difference unchanged. Each node is a root of f, with f'=1 there because Q=1 in the field. No node has multiplicity greater than two.

Four distinct nodes contribute zero. A single repeated node r with other nodes s,t contributes 1/((r−s)(r−t)), the leading coefficient of the cubic Hermite interpolant (T−r)(T−s)(T−t)/((r−s)(r−t)). Two double nodes a,b contribute 2/(a−b)² by adding the two cubic derivative basis polynomials. These formulas also hold in characteristic two.

Omitting j,j+Q from one doubled direction gives the first summand. Pairing one of them with the singleton a or b gives the second. Omitting both singletons yields 2AB D². These exhaust the nonzero contributions.

The attached verifier directly multiplies the trace factors at every phase for every primitive generator of 15 finite fields from q=4 to q=31. At q=5 all eight moments vanish but four generators admit ten empty sites. At q=7 precisely twelve of sixteen moments are nonzero, and the remaining four generators cover every phase. Thus vanishing of this scalar moment alone cannot characterize coverage. The quartic construction in bose-primitive-quartic.md provides a separate geometric argument for sufficiently large q.
