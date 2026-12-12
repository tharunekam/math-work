# Localized leave eigenspaces and twin-neighborhood capacity

Continuation of the G23 Perron transport result; not a solution of the root.

Let G be simple and C4-free, A its adjacency, g its degree vector, L the leave (two distinct vertices are adjacent iff they have no common original neighbor). Then A²=diag(g)-I+J-L and (AL-LA)ij=(gi-gj)(1-Aij). Select a union S of whole leave components on which all original degrees equal d (in applications d is the minimum degree). E=V\S, e=|E|. A_SS commutes with L_SS. No regularity of L_SS is assumed.

## Spectral localization and incidence

For a real eigenvalue lambda of L_SS let T be the union of the selected components carrying lambda, t=|T|, U=T union E, u=t+e. Let W=ker(L_TT-lambda I) intersect 1-perp, m=dim W. Extend W by zero. For x in W, A_SS x is a lambda eigenvector of L_SS and vanishes on S\T, so Ax is supported on U. From the original square identity, ||Ax||²=(d-1-lambda)||x||². Set z=(d-1-lambda)m, assumed nonnegative. Sum over an orthonormal basis of W and apply Bessel to each row of A_UT: z <= H=sum_{v in T}|N_G(v) intersect U|. For each w in U put h_w=|N_G(w) intersect T|. The C4-free condition gives sum h_w(h_w-1)<=t(t-1); Cauchy gives H²<=u(t(t-1)+H). Since H>=z>=0, multiplying out
H²(t(t-1)+z)-z²(t(t-1)+H)=(H-z)(t(t-1)(H+z)+Hz)>=0.
If denominator is zero then z=0 and the conclusion is trivial. Otherwise z²<=u(t(t-1)+z). Thus a large eigenspace, confined to a small collection of leave components, consumes a large original incidence domain even if other components have equal Perron radius. This is not a new assertion of universal forbidden orders.

## Twin strengthening, applicable to arbitrary irregular G

For false twins i,j in S (identical open L-neighborhoods), x=e_i-e_j has L eigenvalue 0. For true twins (adjacent in L, identical neighborhoods apart from each other), x has eigenvalue -1. In either case their original degrees equal d, and A_SS x is supported on selected components carrying the corresponding eigenvalue. Thus, outside U_lambda, their original neighborhoods are identical. C4-freeness implies this common exterior neighborhood has at most one vertex.

Take T' to be any nonempty collection of vertices with such a same-type twin in S. Let t'=|T'|, U_lambda the exceptional vertices plus all selected components whose spectra contain lambda (0 or -1). Then every vertex of T' has >=d-1 original neighbors in U_lambda. With H now the incidence total from T' to U_lambda, the preceding codegree and Cauchy inequalities apply. Substitute z=t'(d-1), cancel t'>0, to get

    t'(d-1)^2 <= |U_lambda|(t'+d-2).

This strengthening avoids spectral multiplicity losses. If T'=U_lambda (regular case E empty with every vertex of the singular components having a false twin), G[T'] has minimum degree >=d-1, so t'>=(d-1)(d-2)+1 (count two-walk endpoints from any vertex). This is stronger than simply knowing the components' Perron radii agree.

## Actual fixed-offset Ramsey scale

Take d minimum, j>=0 fixed, eta in {0,1}, N=(d+j)^2+floor((d+j)/2)+eta, d>=max(16,4(j+2)^2). From the distinct two-walk bound at a maximum-degree vertex, D(d-1)<=N-1, hence D<=d+2j+1 (expand (d-1)(d+2j+2)>N-1 using d>=4(j+2)^2). Every min-degree vertex has leave degree N-1-sum_{w~v}(g_w-1)>=N-1-d(D-1)>=floor(d/2)-1.

If one selected component is K_{a,b}, both a,b>=floor(d/2)-1>=2. Every vertex in it has a false twin. Set z0=number of vertices in selected singular leave components. Apply twin capacity with t'=a+b>=d-3:
    z0+e >= t'(d-1)^2/(t'+d-2)
           >= (d-3)(d-1)^2/(2d-5) >= d²/3.
The last inequality follows from d³-10d²+21d-9>=0 at d>=16. As d tends to infinity with j fixed, the lower bound is (1/2-o(1))d². Thus when e=o(d²), a single complete bipartite homogeneous min-degree leave component forces a positive fraction of all vertices into singular components. Under previous e²<=d³/4 and d>=256, z0>=d²/3-e>d²/4. This is a new conditional exclusion of the equal-radius nonsingular-majority case; no implication that arbitrary witnesses contain K_{a,b}.

## Explicit infinite separator below the square

For odd r>=7, let d=2r, N=4r²-r+1. Prescribe an r-regular leave consisting of (r-5)/2 copies of K_{r,r} and 3r+1 copies of K_{r+1}. Orders sum to N, and r=N-1-d(d-1). All components have equal Perron radius r. Q=(d-1)I+J-L is positive definite: Q1=d²1, on 1-perp its eigenvalues >=d-1-r=r-1>0. All W103 rounded indicator cuts hold: for subset size s<=N/2, let q=floor(ds/N), b=ds-Nq. For q=0, the desired sum of squares lower bound ds follows from e_L(S)<=s(s-1)/2. Otherwise s>=N/d, and the centered quadratic form is at least (d-1-r)s(1-s/N)>= (d-1-r)(N/d)(1-1/d)>=N/4>=b(N-b)/N. Here 4(d-1-r)(d-1)>=d² for r>=7. Complements preserve centered energy and rounded residual. This proves all cuts, not a numerical sample. W103 retains credit for the original rounded-cut condition.

Yet T' (union of complete bipartite components) has t'=r(r-5), and the other components are nonsingular (clique eigenvalues r,-1). If G existed, E empty and U_0=T', so induced minimum degree d-1 would force t'>=(d-1)(d-2)+1, impossible. Thus this prescribed family passes PSD, every rounded indicator cut and equal-Perron transport but fails spectral localization. It is below the square, not a separating family at the actual midband orders. No assertion that it passes other historical tests or is a graph realization.

## Scope and verification

Full graph derivation is mathematical. Five Lean auxiliary declarations are submitted to pinned checker in TwinSpectralLocalization.lean; do not claim acceptance until actual receipt. Local exact Python audit includes integer-eigenvalue Gram identities, twin transport, midband inequalities and all size cut bounds for finitely many parameters. Initial search did not find genuine mixed singular/nonsingular twin controls; true-twin extension follows the same eigenvector argument but is not separately enumerated by the current audit. No canonical root proof or submission.
