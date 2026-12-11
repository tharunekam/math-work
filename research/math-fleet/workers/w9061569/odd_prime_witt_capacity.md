# Complete odd-prime symmetric square-root criterion via adjacent Witt capacity

W9061569 G23. Continues the inherited odd-prime Jordan parity and previous primitive-gap work. The following is a mathematical characterization, not a Lean formalization of all the graph and module theory, and not a Ramsey root proof. The ordinary finite-field form classification and self-adjoint Jordan decomposition are classical; no claim of external novelty is made.

## 1. Actual graph applicability

For any simple C4-free graph, even with irregular degrees g, its adjacency A satisfies P=A^2=diag(g-1)+J-L, where L is the symmetric zero-codegree leave with zero diagonal. Reduce modulo any odd prime (or extend to any finite field of odd characteristic). Since A is symmetric, P must admit a self-adjoint square root for the standard dot product. No regularity, minimum-degree or spectral-gap assumption is needed. The condition below completely decides this relaxation; it does not decide binary or hollow square-root existence.

## 2. Exact zero-primary criterion

Let B be self-adjoint on a finite-dimensional nondegenerate symmetric space over F_q, q odd. Restrict to the zero-primary space. It is nondegenerate: primary summands for distinct irreducible polynomials are orthogonal by Bezout and self-adjointness. Write b_j for the dimension of the primitive form beta_j on ker B^j/(ker B^(j-1)+B ker B^(j+1)), with pairing <u,B^(j-1)v>. Let [beta_j] be its Witt class. For each j>=1 define the tail class

    W_j = [beta_j] - [beta_(j+1)] + [beta_(j+2)] - ...

and let a_j be the dimension of its anisotropic representative (zero for the zero class); eventually all are zero. Then there is a self-adjoint square root on the zero-primary space if and only if

    b_j >= a_j + a_(j+1)    for every j>=1.                 (*)

Proof: a self-adjoint nilpotent operator T admits an orthogonal cyclic-chain decomposition with a size-m chain carrying Gram c times the reversal matrix. Indeed choose maximal m and v with <v,T^(m-1)v> nonzero (polarization), split off its nondegenerate cyclic span, and repeat. The lower moments can be killed by replacing v by a unit polynomial in T applied to v: first solve successively for a unit polynomial h with constant 1 so that <v,h(T)T^i v>=0 for i<m-1, then take its truncated polynomial square root by recursion (2 is invertible). This makes the Gram antidiagonal with top moment c. The primitive forms record exactly the orthogonal sums of the c's at each size, and determine the operator up to isometry: diagonalize those forms, then use their change-of-basis on the equal-length chains. In particular the quotients are nondegenerate.

If T^2=B, a size-2j chain of T splits into two size-j chains of B, whose joint primitive form is the hyperbolic plane with cross coefficient c. A size-(2j-1) chain splits into size-j and size-(j-1) chains with equal primitive coefficient c (size zero is omitted). This follows by grouping even and odd powers of the cyclic generator and evaluating the primitive pairings. Let e_j count even chains of length 2j and let O_j be the form consisting of coefficients of the odd chains of length 2j-1. Put o_j=dim O_j. Thus

    beta_j is isometric to H^(e_j) orthogonal-sum O_j orthogonal-sum O_(j+1),
    b_j=2e_j+o_j+o_(j+1),
    [beta_j]=[O_j]+[O_(j+1)].

Solving the last recurrence backwards gives [O_j]=W_j. Since o_j>=a_j, (*) follows.

Conversely, choose O_j to be the anisotropic representative of W_j, so o_j=a_j. The parity of Witt classes gives b_j congruent to a_j+a_(j+1) modulo 2. By (*) the number e_j=(b_j-a_j-a_(j+1))/2 is nonnegative integral. Build an orthogonal sum of odd chains of length 2j-1 with the diagonal coefficients of O_j, and e_j even chains of length 2j with any nonzero coefficient. Its square has primitive forms of the same dimensions and Witt classes as beta_j. Witt cancellation (or finite-field dimension/discriminant classification) gives isometry of those primitive forms. The chain decomposition above then identifies its square with B by an isometry. Transport T along that isometry. This proves sufficiency.

## 3. Explicit F5 form and strict internal competition

Over F5, -1 is square and a hyperbolic plane has square determinant. Define p_j=sum_{i>=j} b_i mod 2 and d_j as the nonsquare bit of the product of the primitive determinants from j onwards (empty determinant 1). The exact a_j is 1 if p_j=1, 2 if p_j=0 and d_j=1, and 0 otherwise. Thus (*) is a cheap linear pass over the primitive data, stronger than the prior gap and tail-parity obstruction.

Take b_1=b_2=b_3=2, primitive determinant square classes nonsquare, square, nonsquare respectively. Then a_1=0,a_2=2,a_3=2,a_4=0. At j=2, b_2=2<4. All former adjacent-gap tests pass (all multiplicities are two); unrestricted nilpotent square roots exist by pairing each equal size. This is a genuine standard-symmetric F5 matrix, not only abstract forms: take chains (size, coefficient) (1,1),(1,2),(2,1),(2,1),(3,1),(3,2). Their dimension is 12, determinant square, so their orthogonal sum is isometric to I_12. The explicit audit constructs that isometry, computes the actual primitive forms and checks the contradiction. It is not claimed to be a graph-shaped P or a Ramsey-order separation.

## 4. Nonzero primary factors: no additional Witt obstruction

Let f be a nonzero irreducible factor other than X of the minimal polynomial of B. On its primary space, let K=F_q[lambda], lambda a root of f. A coefficient-field action is canonical: for sufficiently large m divisible by deg f, S=B^(q^m) has minimal polynomial f and residue lambda, since Frobenius kills the nilpotent part and fixes the residue field. Write B=S+N with N nilpotent. The K-action is self-adjoint. The original F_q form is the trace of a unique nondegenerate symmetric K-bilinear form, defined via trace duality by requiring Tr_K/Fq(k beta(u,v))=<ku,v> for all k. N is self-adjoint for beta. All roots commute with B, hence with S and N.

If lambda is a square in K, a square root exists by polynomial recursion: take mu^2=lambda and set T=mu h(N/lambda), where h(0)=1 and h(X)^2=1+X modulo the nilpotency index. Coefficients are solved successively using 2 inverse; no factorial denominators are needed.

If lambda is a nonsquare, a root forces each K-dimension of ker N^j even by the determinant of T^2 there, and hence each Jordan multiplicity of N even. Conversely, with these multiplicities even, split each primitive form into nonsingular diagonal planes. On every plane choose a self-adjoint square root of lambda I: let K'=K(sqrt(lambda)), and use the trace form Tr_K'/K(cuv). Multiplication by sqrt(lambda) is self-adjoint. The determinant square class can be made either value by changing c, since the determinant changes by Norm_K'/K(c), a surjective map. Thus one such trace form is isometric to the desired plane. Extend the plane root along its equal-length N-chains. The resulting self-adjoint U commutes with N and satisfies U^2=lambda I; set T=U h(N/lambda). This constructs a self-adjoint square root. Consequently for all nonzero factors, ordinary unrestricted square-root existence is already sufficient for the symmetric relaxation.

Together sections 2 and 4 give a complete finite-field criterion (general odd q), not just necessary conditions. This closes the proposed search for an additional unmarked nonzero-primary Witt obstruction: any such obstruction must use further information such as hollowness, marked degree vectors, or simultaneous integral lifting.

## 5. Hollow trace restriction

The same decomposition gives a finite necessary trace test for actual adjacency matrices. At a square nonzero primary factor f, choose mu in K with mu^2=lambda. Any root splits the K-space orthogonally into the two generalized eigenvalues +mu and -mu (the factors are coprime); let t_j be the number of size-j N-chains assigned to +mu, between 0 and b_j. Its F_q trace on this factor is

    Tr_K/Fq(mu) * sum_j j(2t_j-b_j).

Conversely every such choice is realizable by assigning signs to the orthogonal cyclic chains and using the polynomial recursion. A nonsquare nonzero factor contributes zero trace (over the quadratic extension the two conjugates have equal multiplicities), and the zero-primary factor contributes zero. Therefore the set of possible traces of self-adjoint roots, when the existence criterion holds, is exactly the sumset of these finite sign budgets. A hollow adjacency root requires 0 in this set. For a regular graph of degree k with k and the order nonzero in F_q, the constant line is nondegenerate and has root +k; remove that line from the corresponding primary data and require the residual trace to be -k. This is a necessary test, not an adjacency realization theorem. For irregular graphs, additional marked-vector constraints A1=g are still needed.

## 6. Exact controls and limitations

The exact local Python audit enumerates 6561 dimension/discriminant profiles (four sizes, up to four blocks per size); the minimal-budget formula agrees with independent root-chain enumeration throughout. There are 486 profiles passing unrestricted and previous gap tests but failing adjacent capacity (these are form profiles, not all standard-dot matrices or graph leaves). The explicit 12-dimensional example is standard-symmetric. It also checks 194 actual C4-free atlas graphs, 179 irregular, 148 nonzero-size primitive form checks, 972 explicit symmetric nilpotent roots, and 32 nonsquare-scalar plane cases. No full Ramsey-order graph family is excluded by the new capacity test in this run. Prior scalable separation and W103 rounded cut attribution are unchanged. The six Lean auxiliaries cover scalar adjacent capacity and the exact F5 plane existence, not the full classification above.
