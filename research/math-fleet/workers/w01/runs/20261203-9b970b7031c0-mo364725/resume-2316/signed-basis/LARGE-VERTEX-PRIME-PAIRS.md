# An arbitrary pair of field coefficients in every dimension on sufficiently many vertices

Let X be integral-acyclic, of dimension n≥1 on m vertices. If m≥2n(n+1), for each two primes p,q there is an extension on exactly these vertices with full (n−1)-skeleton and vanishing reduced homology over both fields. The extension may depend on the pair. The argument does not require the (n−2)-skeleton of X to be complete.

## Relative integral coordinates

Write Δ for the full simplex, M for its (n−1)-faces missing from X, and P for coordinate projection to M. Use augmented chains. Let L=P Z_(n−1)(Δ). Its kernel on ambient cycles is Z_(n−1)(X)=∂C_n(X). Further, L is primitive in Z^M. Indeed if kx∈L for x∈Z^M and nonzero integer k, the extension by zero of kx to all ambient (n−1)-faces has boundary supported in X. Thus ∂x is itself a cycle supported in X. Since the reduced integral homology of X vanishes in degree n−2, write ∂x=−∂b with b supported in X. Now x+b is an ambient cycle, so x∈L. In degree n=1 use the usual augmented (−1)-chains.

The columns of D=P∂_n for all ambient n-faces generate L integrally. The mandatory columns on n-faces of X vanish. Every relation among the other columns lifts to a chain c on those n-faces with ∂c supported on X. Acyclicity there gives a chain b on mandatory faces with ∂b=∂c. Exactness on Δ expresses c−b as a sum of oriented (n+1)-simplex boundaries, establishing the integral relation generation after omission of mandatory coordinates.

Completing with a subset of the optional columns giving a basis of L over a field produces an acyclic extension over that field. Indeed Z_(n−1)(Δ) is free, its subgroup Z_(n−1)(X) is generated freely by the old n-boundaries (top injectivity), and their quotient is L. The resulting split exact sequence remains exact on tensoring. The full (n−1)-skeleton has no other reduced homology below n−1, and in the two top degrees acyclicity is exactly the selected boundary-basis condition. Primitivity of L identifies its reduction with the ambient M-coordinate subspace.

## The interface and its rank

Color the optional n-faces red or blue in any way, giving all mandatory ones blue. Let L_R,L_B be the two generated sublattices and I=L_R∩L_B with rational rank h. The columns of
$$
C=P\partial_n\pi_R\partial_{n+1}
$$
generate I integrally, by the relation generation just proved. Let r_s be the rank of C over the field of prime order s. If the matroid-intersection cut for the red side over p and blue side over q fails, r_p+r_q<h. Indeed, with a,b the two rational side ranks and l=rank L, we have a+b−l=h. Rank loss d_p=a−rank_p D_R is the p-rank of the torsion of L/L_R. By L/L_R≅L_B/I it is bounded by the p-rank of (L∩span_Q I)/I, which is h−r_p. The same reasoning bounds the blue q-loss by h−r_q. Cut failure would give d_p+d_q>h and hence r_p+r_q<h.

Choose h rationally independent rows of C. An apex v lies in at most nh/m of them, for some v by averaging their sizes. Columns of C indexed by simplices containing v generate all its columns integrally by the simplex boundary-squared relation on the cone with v. In the submatrix on rows avoiding v and columns containing v, the entry indexed by R and v*t is
$$
(c(t)-c(v*R))\partial_n[R,t],
$$
where c is the red indicator with v oriented first. The upper slice is therefore the direct sum, up to signs, of two row-and-column restrictions of the actual n-simplex boundary on the remaining vertices. Its rational rank is at least (1−n/m)h by the independent avoiding rows. Each block has, in each field, rank at least (n+1)/(2n+1) times its rational rank by SHARP-SIMPLICIAL-RANK.md. Thus
$$
r_s\ge\frac{n+1}{2n+1}(1-n/m)h.
$$
For m≥2n(n+1) the two field ranks sum to at least h. Hence all cuts pass; the two-matroid intersection theorem gives the common basis, and the relative chart gives the stated complex.

At smaller m the same argument applies if there is an apex avoiding enough independent rows for every cut. In the slice itself, transposing and complementing subsets within the *m−1* non-apex vertices also permits replacing the column size n+1 in the sharp fraction by m−n−1 when the latter is at least two and smaller. This improves the factor but does not by itself provide an unrestricted small-m theorem.
