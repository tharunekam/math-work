# Fixed-shift spectral energy: triangle-poor complement and unconditional multiplicity bounds

W9061569 G25. Extends the signed spectral energy theorem in signed_spectral_energy.md, not the open root. W103 rounded-cut/reduction attribution unchanged.

Let t be any fixed rational number (the analytic estimates also work for fixed real t). With P removing the principal adjacency eigenvector, define

    B_t=(A+tI)P, U_t=(A^2+2tA-dI)P.
    T_t=tr(B_t U_t), E_t=tr((B_t U_t)^2).

Let S_t count the nonprincipal eigenvalues of A+tI remaining after canceling exact opposite pairs, with multiplicity. Since U_t=B_t^2-(d+t^2)P, cancellation removes zero net contribution to T_t, and Cauchy-Schwarz gives

    T_t^2 <= S_t E_t,
    E_t=(d+t^2)tr U_t^2+tr U_t^3.

For rational t, nonsplit rational sectors of (A+tI)^2 contribute no unmatched eigenvalues (conjugate square-root signs). Principal deletion does not disrupt this for all sufficiently large d: its squared eigenvalue is separated by the codegree min-max estimate.

Use beta=k/d, alpha=mean(g-d), rho=tau/(nd), kappa=tr L^3/(nd^2), as in the preceding note. In the regime n=d^2+O(d), define V_t=2tA-L+diag(g-d-1). U_t-V_t has rank at most two; U_t,V_t both have norm O(d) for fixed t. Telescoping traces as before introduces O(d^2),O(d^3) errors respectively. With F_t=2tA-L, the exact uncentered identities are

    tr F_t^2=4t^2 sum g+sum ell-4t(sum g-tau),
    tr F_t^3=8t^3 tau+6t H-Z,
    tr(B_t U_t)=tau+3t sum g-tdn-(lambda+t)(lambda^2+2t lambda-d).

Here the last line already subtracts the principal eigenvalue and Z=tr L^3. The mixed term tr(A^2 L) vanishes exactly, and H=tr(AL^2)=O(nd^(3/2)) by the leave-neighborhood C4-free incidence bound. The diagonal correction has O(nd) trace-cube cost, O(n) trace-square cost. Consequently, uniformly for these actual graphs,

    T_t/(nd)=rho-1+2t+O(1/d),
    E_t/(nd^2)=beta-2alpha+4t^2-4t(1-rho)-kappa+O(d^(-1/2)).

Write m_t=rho-1+2t and c=beta-2alpha-kappa-(1-rho)^2. The latter denominator is m_t^2+c. Thus

    m_t^2 <= (S_t/n)(m_t^2+c)+O(d^(-1/2)).

In particular c>=-O(d^(-1/2)) by choosing, e.g., t=1 (m_t asymptotically bounded away from zero); equivalently, kappa<=beta-2alpha-(1-rho)^2+O(d^(-1/2)). If the parameters converge and m_t is nonzero, liminf S_t/n>=m_t^2/(m_t^2+c).

## Triangle-poor complement and uniform bounds

At fixed-offset Ramsey bands beta tends to b=2j+3/2. The t=0 formula concerns A itself and hence the ordinary leave Gram relation; the t=1/2 formula concerns 2A+I. These give respectively

    (1-rho)^2 <= (S_0/n)(beta-2alpha-kappa)+O(d^(-1/2)),
    rho^2 <= (S_(1/2)/n)(beta-2alpha-1+2rho-kappa)+O(d^(-1/2)).

A triangle-free nearest-band sequence therefore requires liminf S_0/n>=2/3, even though the earlier t=1/2 estimate vanishes. More generally at every fixed offset, max(S_0,S_(1/2))/n >= 1/(4b)-o(1), without any convergence assumption on rho or the other parameters. For rho<=1/2 use the first inequality and alpha,kappa>=0; for rho>=1/2 use the second and (2rho-1)(2b rho+b-1)>=0, equivalent to 4b rho^2>=b-1+2rho. The negligible possibility rho>1 from irregular degree surplus is absorbed by the uniform errors. At j=0 this is 1/6-o(1).

The t=1 shift is also useful: the unmatched multiplicity of A+I has asymptotic lower bound (1+rho)^2/(b+4rho). Its minimum over [0,1] is 1-b/4 for 1<=b<=2, attained at rho=1-b/2, and 1/b for b>=2, attained at rho=0. Hence at the nearest band S_1/n>=5/8-o(1) for ALL minimum-degree witnesses, regular or irregular, with no triangle-density restriction. This condition uses a shifted matrix depending on original adjacency, not merely L.

## Exact regular identities and finite bounds

For regular degree d and n=d^2+h, put k=d+h-1 and a=2td-k-1. The unprojected correction V_t=2tA-L-I has constant row sum a. Removing the principal component gives the exact formulas

    T_t=tau+2tnd-(d+t)(d^2+(2t-1)d),
    X_t=tr U_t^2=4t^2 nd+nk-4t(nd-tau)+n-a^2,
    Y_t=tr U_t^3=8t^3 tau+6tH-Z-3(4t^2 nd+nk-4t(nd-tau))-n-a^3,
    E_t=(d+t^2)X_t+Y_t.

These formulas hold for small/disconnected regular controls too, deleting one principal eigenvalue; the asymptotic uniqueness assertion is needed only for the stated large-order interpretation.

For even d>=10000 and h=d/2, if tau<=nd/2, t=0 gives

    T_0=tau-d^3+d^2 <= -(99/200)nd,
    E_0=d*((3d/2)(d^2-d))-Z-3n(3d/2-1)-n+(3d/2)^3
       <= (151/100)nd^2.

Indeed (599/400)d^2<=d^3/200 proves the trace cap. For the energy cap discard nonpositive terms and use (27/8)d^3<=(1/100)d^4, d^4<=nd^2. Since (99/200)^2>(4/25)(151/100), the support inequality gives S_0>=4n/25. Combined with the earlier t=1/2 finite theorem (tau>=nd/2), this proves max(S_0,S_(1/2))>=4n/25 for every such regular graph, with no triangle-density assumption.

For even d>=40000 and h=d/2, t=1 gives

    T_1=tau+d^3-d^2-d >= tau+(999/1000)nd,
    X_1=3nd/2+4tau-d^2/4,
    Y_1=6H-Z-4tau-3nk-n-(d/2)^3.

Because k<=3d/2 and sqrt(k)<=d/160, H<=n(3d/2)(1+d/160). Thus E_1<=(39/25)nd^2+4d tau: use 0<=tau<=nd, discard nonpositive terms, and bound the excess terms by (9/160)nd^2+15nd, with 15nd<=(3/800)nd^2. The trace lower bound follows from 2d^2<=d^3/1000 and d<=d^2/2. Finally, the exact arithmetic certificate

    (tau+(999/1000)nd)^2-(3n/5)((39/25)nd^2+4d tau)
      =(tau-(201/1000)nd)^2+(27/1250)(nd)^2 >=0

forces S_1>=3n/5. Again this is independent of triangle density.

The finite inequalities and algebraic supporting identities are checked in the accompanying Lean module; full graph-level spectral and asymptotic arguments are mathematical. These restrictions do not establish forbidden orders for all witnesses or settle the root. The shifted signed-square constraints are not claimed to exclude generic spectra. No duplicate submission or external novelty claim.
