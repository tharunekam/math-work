# Signed spectral energy: a linear-density unmatched-sector obstruction

G25, W9061569. Independent checkpoint based on a20d12cf00c9fa2a12e14d13415c50fd69cfadf0. The preceding signed-fifth-moment result forces order n negative net trace weight; this note instead couples a centered odd trace to a positive sixth-order energy, obtaining a linear-in-n unmatched multiplicity lower bound. W103's regular-factor reduction and rounded-cut attribution are unchanged. This is a necessary graph theorem, not a root solution or a novelty claim.

## Definitions and exact support inequality

Let A be the adjacency matrix of a simple C4-free graph on n vertices of minimum degree d and maximum degree D. Let g=A1, r=g-d1, and L have zero diagonal and off-diagonal entry one precisely when the two vertices have no common neighbor. Put ell=L1, K=max ell, k=n-1-d(d-1), tau=tr A^3, H=tr(AL^2), Z=tr L^3. Thus

    A^2=diag(g-1)+J-L,
    tr(A L)=sum g-tau,
    sum ell=nk-(2d-1)sum r-sum r^2,
    tr(A^2 L)=0.

The last two trace identities use the actual binary codegree condition; A L counts original edges in no triangle, as each original edge is in at most one triangle.

Let lambda be the largest adjacency eigenvalue, choose a unit eigenvector u, and put P=I-uu^T. Define U=(A^2+A-dI)P and B=(2A+I)P. On P, write b_i=2lambda_i+1 and u_i=lambda_i^2+lambda_i-d. Then b_i^2=4d+1+4u_i. Cancel opposite eigenvalues b and -b with equal squared value in pairs, counting multiplicity, and let S be the number left (ignore zero). All nonsplit rational sectors of B^2 cancel by Galois conjugacy: if q is a nonzero squared eigenvalue and q is not a square in Q(q), adjoining sqrt(q) exchanges the signs. Thus S is at most the split-sector dimension. Define

    T=tr(BU),
    E=tr((BU)^2)=(4d+1)tr(U^2)+4tr(U^3).

As u_i depends only on b_i^2, the canceled pairs contribute zero to T. Cauchy-Schwarz on the unmatched list, followed by adding nonnegative omitted summands, gives the exact necessary condition

    T^2 <= S E.

This is not a bound on the number of distinct eigenvalues. It concerns multiplicity after exact sign cancellation.

## Mixed trace and asymptotic theorem, including irregular original graphs

Assume n=d^2+O(d) and d tends to infinity, with fixed implicit constants. Write beta_d=k/d, alpha_d=(sum r)/n, rho_d=tau/(nd), kappa_d=Z/(nd^2).

The row codegree identity implies g_v(d-1)<=n-1, so D=d+O(1); also 0<=ell_v<=k=O(d). On 1-perp, A^2 has Rayleigh quotient at most D-1+K. By min-max, all but at most one adjacency squared eigenvalue are O(d). Since d<=lambda<=D, for large d the principal squared eigenvalue is unique. Consequently ||U||=O(d), and ||B||=O(sqrt(d)).

Put F=A-L and R=diag(r-1). Let V=F+R. The exact adjacency-square relation gives

    U-V=J-(lambda^2+lambda-d)uu^T.

This difference has rank at most two, and ||U||,||V||=O(d), hence ||U-V||=O(d). Telescoping U^m-V^m into m rank-at-most-two products shows |tr(U^m)-tr(V^m)|=O(d^m) for m=2,3. The bound follows from |tr M|<=rank(M)||M|| for each product. No approximation of the Perron eigenvector is necessary.

The following exact uncentered identities hold:

    tr F^2 = sum ell-sum g+2 tau,
    tr F^3 = tau+3H-Z,
    tr V^2 = tr F^2+tr R^2,
    tr V^3 = tr F^3+3tr(F^2 R)+tr R^3.

They use tr(A^2 L)=0 and diag F=0. Since ||R||=O(1) and each row of F has O(d) nonzero entries, the corrections involving R are O(nd).

For each leave neighborhood of size s, let m be its induced original degree sum. Its original induced graph is C4-free, so m^2<=s m+s^2(s-1) by counting ordered common-neighbor pairs and Cauchy-Schwarz. Therefore m<=s(1+sqrt(s)), including s=0. Since H is the sum of these m, 0<=H<=nK(1+sqrt(K))=O(nd^(3/2)). Z>=0.

The exact principal-subtracted centered odd trace is

    T=2 tau+3 sum g-dn-(2lambda+1)(lambda^2+lambda-d).

Because lambda=d+O(1) and n=d^2+O(d), this is 2 tau+O(d^2). Substituting the preceding identities yields, uniformly in such graphs,

    T/(nd) = 2 rho_d+O(1/d),
    tr U^2/(nd) = beta_d-2alpha_d-1+2rho_d+O(1/d),
    tr U^3/(nd^2) = -kappa_d+O(d^(-1/2)),
    E/(4nd^2) = beta_d-2alpha_d-1+2rho_d-kappa_d+O(d^(-1/2)).

In particular the exact support inequality implies

    rho_d^2 <= (S/n)(beta_d-2alpha_d-1+2rho_d-kappa_d)+O(d^(-1/2)).

This form requires no convergence hypotheses. Along a sequence on which alpha_d, rho_d, kappa_d converge to alpha, rho, kappa, and beta_d converges to beta, if rho>0 then C=beta-2alpha-1+2rho-kappa is at least rho^2, and

    liminf S/n >= rho^2/C.

Also kappa <= beta-2alpha-1+2rho-rho^2 (even without a positive rho limit, by E>=0 when rho=0).

For fixed-offset orders n=(d+j)^2+floor((d+j)/2)+eta, beta=2j+3/2. The denominator is at most beta-1+2rho, because alpha,kappa>=0. In particular, at the nearest-square band liminf S/n>=rho^2/(1/2+2rho): for rho=1/2 this is 1/6, and for rho=1 it is 2/5. A positive triangle-edge fraction therefore excludes o(n) unmatched multiplicity or o(n) split-sector dimension.

The sign balance is also quantitative. For every nonprincipal eigenvalue,

    (|b_i|-2 sqrt(d))^2 <= (b_i^2-4d)^2/(4d).

The sum on the right is O(n), since b_i^2-4d=4u_i+1 and tr U^2=O(nd). Thus on the unmatched list the sum of deviations in absolute value from 2 sqrt(d) is O(n). Its signed sum is tr B=n-(2lambda+1)=O(n), so if S_+,S_- are positive and negative unmatched multiplicities,

    S_+-S_-=O(n/sqrt(d)),
    S_-/n=S/(2n)+O(d^(-1/2)),
    W_-/(n sqrt(d))=S/n+O(d^(-1/2)),

where W_- is the magnitude of the negative net trace weight (after exact sign cancellation). The lower bound is thus of order n sqrt(d), strengthening the previous order-n fifth-moment result. No claim is made that every near-square witness is triangle-rich or has sublinear split dimension.

## Exact finite theorem: regular even lower nearest band

Suppose regular degree d>0 and n=d^2+h. Then k=d+h-1, V=F-I has constant row sum -h, and U=VP; principal deletion gives

    T = 2 tau+d(2h-d),
    tr U^2 = h d^2+2 tau,
    tr U^3 = 3H-Z-5tau-3nh+2n+h^3.

Together with the exact E ledger these give a fully explicit rational lower bound S>=T^2/E when E>0. They also hold for disconnected regular graphs by deleting one principal eigenvalue; near the asymptotic band the principal is unique.

For even d>=10000, h=d/2, and tau>=nd/2, k<=3d/2, sqrt(k)<=d/80. Hence H<=n(3d/2)(1+d/80). With 0<=tau<=nd and Z>=0,

    E <= (4d+1)(nd/2+2tau)+12H+d^3/2+8n
      <= 2nd^2+8d tau+(9/40)nd^2+22nd
      <= (56/25)nd^2+8d tau.

The last inequality follows from 22 <= (3/200)d. As T=2tau, writing z=tau-nd/2>=0 gives the exact certificate

    (2tau)^2-(4n/25)((56/25)nd^2+8d tau)
      =4z^2+(68/25)nd z+(nd)^2/625 >=0.

Since the energy cap is positive, T^2<=SE forces S>=4n/25. This is a linear-in-order lower bound on unmatched eigenvalue multiplicity for actual regular triangle-rich graphs, not a prescribed-spectrum test.

## Verification scope

The associated Lean module checks the finite support Cauchy inequality, finite-sum energy ledger, regular trace algebra, and the explicit finite bound. The full spectral decomposition, asymptotic graph extraction, and sign balance are mathematical arguments, not claimed as Lean-verified. The local exact audit uses genuine atlas, Petersen, Hoffman-Singleton, polarity and edge-deleted polarity graphs, integer matrix arithmetic and rational polynomial factoring for small regular support checks. The d>=10000 checks are scalar arithmetic, not realizations. The root remains open; no new prize filing or dependency-credit change.
