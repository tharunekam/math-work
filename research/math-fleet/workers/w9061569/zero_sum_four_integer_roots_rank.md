# G26: zero-sum four integer roots, without reflection symmetry

Companion to pronic_two_square_rank.md. Mathematical proof only at graph-to-asymptotic level; the auxiliary checker is a separate record.

Fix j>=0 integral and eta in {0,1}, and let N=(d+j)^2+floor((d+j)/2)+eta. Take a sequence of actual C4-free graphs with minimum degree at least d. Suppose four distinct integer nonprincipal eigenvalues x1,x2,x3,x4 have sum zero (unweighted sum), and r counts all other nonprincipal eigenvalues with multiplicities.

* If d=h^2+theta*h+o(h) for any fixed rational theta in (0,2) other than 1, with reduced denominator q0, then liminf r/d >= 1/[36*q0^4*(2*j+3/2)^3].
* If d=h(h+1) exactly and r=o(d), the only remaining submacroscopic possibility has a macroscopic pair h,-h-1 and a smaller pair z,w with z+w=1. At the nearest bands, the latter pair must satisfy zw/d -> -1/2, alpha->0 and triangle-edge fraction rho->0. This is a necessary profile, not an exclusion.
* At theta=1 and d=h(h+1)+o(h), the quantitative half-integer bound 9/[64*(2*j+3/2)^3] also holds along sequences where all four multiplicities are bounded below by a fixed positive fraction of N. No claim for the remaining submacroscopic fixed-shift case.

The four roots need not come in opposite pairs. This is an extension of the two-square-magnitude result, not an exclusion of all four-singleton factor patterns.

## 1. At least one macroscopic positive and one macroscopic negative root

Use the notation t,beta,u,alpha,H,Q of the companion. As there, degrees have bounded nonnegative surpluses, N~d^2, and every nonprincipal eigenvalue has magnitude O(sqrt(d)). The exact trace identities for a C4-free graph are

    tr A^2=sum deg(v),
    tr A^4=2 sum deg(v)^2-sum deg(v).

The second follows by summing squares of the entries of A^2, since its off-diagonal entries are binary. Thus sum over the entire spectrum of (lambda^2-d)^2 is Nd^2+O(Nd). The principal eigenvalue lambda_1>=d contributes at least (d^2-d)^2. As t=O(d), the nonprincipal residual energy is O(d^3).

Consequently sum over the nonprincipal spectrum of (|lambda|-sqrt(d))^2 is O(d^2), and its sum of absolute deviations is O(d^2) by Cauchy-Schwarz. Only O(d) roots counted with multiplicities can be zero. Trace A=0 and lambda_1=O(d) imply that the positive and negative nonprincipal eigenvalue counts are each (1/2+o(1))N. Indeed the trace differs from sqrt(d) times their count difference by O(d^2).

It suffices to consider a subsequence with r/d bounded (or r=o(d) for the qualitative contradiction). Hence the four distinguished roots include a positive root x and a negative root y, each of multiplicity at least a fixed positive fraction of N. Their energy contributions imply |x^2-d|,|y^2-d|=O(sqrt(d)). Write x=h+k, y=-h+l, where k,l are bounded integers; pass to a subsequence with k,l fixed. Let z,w be the other two distinguished roots. Put

    s=x+y=k+l, c1=xy, c2=zw, z+w=-s.

Then c1=-d+O(h), c2=O(d), s=O(1). The four-root polynomial is

    f(X)=(X^2-sX+c1)(X^2+sX+c2)=X^4+T X^2+V X+W,
    T=c1+c2-s^2, V=s*(c1-c2), W=c1*c2.

## 2. Rank and diagonal transfer, even with a nonzero linear term

Set

    C=-(2d+T), P=d^2+Td+W=(d+c1)(d+c2)-s^2*d,
    R=Q^2+C Q+P I+V A.

Because A^2=J+dI-Q, direct expansion gives

    f(A)-R=J*(J-Q+(2d+T)I)-QJ.

Hence rank R<=r+3, without any commutation between Q and A or J. The linear term V A has zero diagonal. Thus

    R_vv=q_v+u_v(u_v-1)+C*(1-u_v)+P.

Initially C,V=O(d), and ||R-PI||_F=O(sqrt(N*d^3)) since ||A||_F^2=sum deg=O(Nd) and the companion bound applies to Q^2+C Q. The diagonal absolute sum/nuclear norm argument proves P=O(d) whenever r=O(d). Therefore

    (d+c1)(d+c2)=O(d).

## 3. All nonintegral rational square-gap positions

For theta not integral,

    (d+c1)/h -> theta+l-k !=0.

Thus d+c2=O(h). Together with z+w=-s and zw=-d+O(h), this forces z,w to have opposite signs and absolute values h+O(1). Write z=h+a,w=-h+b with bounded integer a,b; pass to a subsequence where they are fixed.

Now C,V=O(h), and

    P/d -> P0=(theta+l-k)(theta+b-a)-s^2.

For rational theta of reduced denominator q0, the first product has reduced denominator q0^2 and subtraction of the integer s^2 preserves it. Hence K=beta+1+P0 is not an integer, and dist(K,Z)>=1/(2*q0^2). The actual integer surplus distribution and centered neighbor estimate give normalized diagonal absolute sum at least 1/(6*q0^2), exactly as in the companion. The new V A term is lower order in Frobenius norm, since |V|=O(h) and ||A||_F=O(sqrt(Nd)). Consequently the same linear lower bound follows.

If all four multiplicities are macroscopic, the energy bound already gives z,w of magnitude h+O(1), and z+w=-s forces opposite signs. The same computation works at theta=1 with P0 an integer, giving the stronger half-integer diagonal bound 3/8 and coefficient 9/[64*(beta+1)^3]. This does not require reflection symmetry.

## 4. Exact pronic degree, including a submacroscopic pair

Suppose d=h(h+1) exactly and r=o(d). Keep x=h+k,y=-h+l fixed shifts as above.

The normalized diagonal absolute sum must vanish: rank R=o(d), ||R||_F=O(sqrt(N*d^3)), so sum|R_vv|/(Nd)=o(1). If 1+l-k is nonzero, (d+c1)/h has nonzero integral limit, all four roots are again near +/-h, and P/d converges to an integer. This contradicts the companion half-integer diagonal bound. Thus l=k-1 and

    s=2k-1 is odd,
    d+c1=k(k-1).

If (d+c2)/d tends to zero, then C/d,V/d tend to zero and P/d tends to -s^2, again an integer; the same contradiction applies even though c2+d need not be O(h). Otherwise pass to a subsequence with (d+c2)/d tending to a nonzero real gamma. Then C/d -> -gamma and V/d -> -s*gamma.

A trace test rules out this latter possibility. Since rank R=o(d) and ||R||_F=O(sqrt(N*d^3)), its nuclear norm is o(d^3). The adjacency operator norm is at most the maximum degree d+O(1). Thus |tr(AR)|=o(d^4).

On the other hand,

    tr(AR)=tr(AQ^2)+C*tr(AQ)+V*tr(A^2),
    tr(AQ)=tr(A^2)-tr(A^3).

The second identity follows from Q=J+dI-A^2, tr A=0 and tr(AJ)=sum deg. Since neighborhoods induce matchings, 0<=rho=tr(A^3)/tr(A^2)<=1.

We also have tr(AQ^2)=O(d^(7/2)). In fact each column of Q has O(d) nonzero entries of bounded absolute value; its quadratic form with A is bounded in absolute value by a constant times the ordered original edge count induced on its support. For a C4-free graph on b vertices with ordered edge count M, sum deg*(deg-1)<=b(b-1) gives M^2<=b^2(b-1)+b M by Cauchy-Schwarz, hence M=O(b^(3/2)+b). Summing over the N=O(d^2) columns proves the estimate even when Q has negative diagonal entries.

Divide the trace identity by d*tr(A^2)~d^4 and pass to a further subsequence with rho convergent. We obtain

    0=-gamma*(s+1-rho).

Since gamma!=0, the integer s obeys rho=s+1 in [0,1]. Its odd parity leaves s=-1. Thus k=0 and d+c1=0 exactly. It follows that P/d=-1 for the entire subsequence. Moreover C/d may be nonzero, so the earlier diagonal approximation must retain C*(1-u_v)/d.

For this last case C/d -> -gamma, the normalized diagonal is asymptotic in mean absolute value to

    beta+1-alpha-u_v-gamma*(1-u_v)-1
    = beta-alpha-gamma-(1-gamma)u_v.

Here rho->0, but we have not yet used the near-regularity implications of this modified slope. The following argument eliminates it.

Since z+w=1 and z,w integers, c2=zw<=0. Hence gamma=(d+c2)/d<=1. The centered diagonal cost vanishes, so its average gives beta-2alpha-gamma*(1-alpha)=0. If gamma=1, the diagonal is the constant beta-alpha-1. On nearest bands beta=1/2 this is impossible because alpha>=0; for larger beta this alone does not contradict. If gamma!=1, vanishing diagonal forces concentration of u_v on a single integer a0 with alpha->a0, and beta-2a0=gamma*(1-a0). For the nearest bands a0=0 because alpha<=1/2, so gamma=1/2.

Therefore the trace argument by itself only narrows the exact pronic zero-sum submacroscopic case, rather than proving its exclusion. An initial candidate proof incorrectly dropped a nonzero C/d from the diagonal; the retained affine constraint above is the corrected result. In the nearest-band surviving case, the necessary profile is s=-1, x=h, y=-h-1, z+w=1, zw/d->-1/2, alpha->0, rho->0. At higher fixed offsets, the preceding affine constraints are necessary. This is a remaining branch, not a solved theorem.

## Scope and correction

The proven quantitative extension is for rational theta in (0,2) other than 1, and for four macroscopic roots at theta=1; the exact pronic submacroscopic case has only the stated narrowing. The main companion two-absolute-magnitude theorem (including all pronic shifts) is unaffected because it forces C=O(h) using both square gaps. No unrestricted forbidden-order or root proof is claimed.
