# Universal clipped spectral-square energy and mixed-trace obstruction (G26)

Partial research on Erdos552.erdos_552.parts.ii. Preserve W103's existing reduction and rounded-cut attribution. This does not claim the unrestricted Ramsey root or novelty relative to all external literature. The new ingredient is a commuting spectral clip and cross-block leakage, rather than the previous triangle-capacity signed trace or bounded-rank quartic arguments.

## Theorem

Fix j>=0 and eta in {0,1}, and let G be any simple C4-free graph of minimum degree >=d, of order N=(d+j)^2+floor((d+j)/2)+eta. Put sigma=2j+3/2. Remove exactly one principal adjacency eigenvalue lambda. For every nonprincipal eigenvalue mu, with multiplicity, let f_mu=(d-mu^2)^2/d and define
  E_gamma=(1/N) sum_nonprincipal max(0,f_mu-gamma).

For any growing sequence of such graphs:
  liminf E_1 >= 7/50.
For fixed 1<=gamma<=2,
  liminf E_gamma >= max(0, L(gamma), 7/50-(gamma-1)),
  L(gamma)=(12-8 gamma-gamma^2)/(8(4-gamma)).
L is positive for 1<=gamma<2sqrt(7)-4. The regular d-degree bound is max(0,sigma-gamma). These inequalities hold without spectral integrality or factor assumptions.

Let r_gamma count nonprincipal eigenvalues satisfying f_mu>gamma. Then
  liminf r_gamma/d >= max(0,L(gamma),7/50-(gamma-1))/sigma^2.
In particular r_1/d has liminf at least 7/(50 sigma^2), which is 14/225 at j=0. Any fixed finite list of real quadratic factors X^2-t_i X+B_i-d with t_i^2<=gamma obeys the same lower bound for the multiplicity outside their combined roots. In particular mixed-sign traces anywhere in [-1,1], including zero, require a linear exceptional multiplicity at every fixed offset. The factors may also have |t_i| up to sqrt(gamma) for gamma<2sqrt(7)-4. Neither a universal forbidden-order theorem nor an explicit finite degree threshold is claimed.

## 1. Degree-class and centered spectral preliminaries

Let A be the adjacency matrix, J the all-ones matrix, Q=J+dI-A^2, u=deg-d, alpha=mean(u), and S=N+d-d^2=sigma*d+O_j(1). Distinct codegrees are zero or one. With ell_i the number of other vertices having no common neighbor with i,
  ell_i=S-1-(d-1)u_i-(Au)_i >= 0,
  (Q^2)_ii=ell_i+(1-u_i)^2=S-(d+1)u_i+u_i^2-(Au)_i,
  tr(Q^2)=NS-(2d+1)N alpha.
In particular 0<=u_i<=2j+1 for sufficiently large d. The absolute row sum of Q is at most S, as is its operator norm. For z perpendicular to 1, ||Az||^2<= (d+S)||z||^2. Thus the nonprincipal adjacency eigenvalues satisfy mu^2<=(1+sigma+o(1))*d, by min-max for A^2; lambda>=d is the unique absolute maximum for large d and lambda<=d+2j+1.

The centered norm bound applied to u-alpha*1 gives mean-square (Au/d-alpha*1)=O_j(1/d). Hence outside an o(N) set, u_i+alpha<=sigma+o(1) from ell_i>=0. Passing to subsequential degree means proves alpha<=j+1/2+o(1): if alpha>j+1/2 by a positive limiting amount, a positive proportion have u>=j+1 (bounded degree surplus), which violates that inequality. Write x=lim(alpha-j)<=1/2, and H={u>=j+1}, L=V\H, p=lim |H|/N after passing to subsequences. If x>=0, only o(N) vertices can have u>=j+2, so p>=x. The exact centered degree identity implies the cross edge count C_HL/(Nd)->p(1-p), since A maps centered vectors with norm at most O_j(sqrt(d)) times their norm and degrees equal d+O_j(1). This is valid even when p=0 or 1.

Let E be the Perron orthogonal projector, P=I-E, M=(dI-A^2)P and F=M^2/d. Then F is positive semidefinite and commutes with A. Its eigenvalues are f_mu on the nonprincipal space and zero on the principal space. The rank-two difference Q-M=J+(d-lambda^2)E has operator norm O_j(d): indeed e=1/sqrt(N)*1 obeys ||(A-dI)e||<=2j+1, so ||(I-E)e||=O_j(1/d) from the nonprincipal spectral bound; also N+d-lambda^2=O_j(d). Hence Q^2-M^2 has trace norm O_j(d^2) (bounded rank and operator norm O_j(d^2)). This bounds its trace against every coordinate projection uniformly by O_j(d^2). With P_H,P_L coordinate projections, set
  tau=lim tr(F)/N=3/2-2x,
  b=lim tr(P_H F)/N <= p(1/2-x).
The latter follows directly from the row diagonal identity above, u>=j+1 on H, and L1 concentration of Au/d. The diagonal may be negative in Q itself at higher offsets, but Q^2 and F are positive semidefinite and their diagonal identities remain valid.

## 2. Clip adjacency at sqrt(d) BEFORE using a commutator

Define B on the same orthonormal adjacency eigenbasis: principal eigenvalue zero, all others clipped to [-sqrt(d),sqrt(d)]. In particular ||B||op<=sqrt(d) EXACTLY. For each nonprincipal root,
  (|mu|-sqrt(d))_+^2 <= (mu^2-d)^2/d,
so ||A-B||_F^2<=lambda^2+tr(F)=O_j(N). This is o(Nd). Using A directly, or even simply removing its principal root, would lose the crucial offset-independent constant. Put C=P_L B P_H. Its squared Frobenius norm divided by Nd tends to p(1-p), since A's cross block has exactly C_HL ones and the clipping perturbation is O_j(sqrt(N)) in Frobenius norm.

Let T=min(F,gamma I), defined spectrally, and let D=gamma I-T. Then 0<=T<=gamma I, T commutes with B, and tr(T)/N=tau-E_gamma+o(1). Also tr(P_H T)/N<=b+o(1). These identities apply to the principal zero mode as well.

The distance R=T-gamma P_L satisfies
  ||R||_F^2 <= gamma[gamma|L|-tr(T)+2tr(P_H T)]
by tr(T^2)<=gamma tr(T). Meanwhile [B,R]=-gamma[B,P_L] and
  ||[B,P_L]||_F^2=2||C||_F^2,
  ||[B,R]||_F^2<=4d||R||_F^2.
Combining and dividing by gamma N gives, in any convergent subsequence,
  E_gamma >= tau-gamma(1-p)-2b+(gamma/2)p(1-p).       (I)
If x<0 use simply E_gamma>=tau-gamma>=3/2-gamma. For x>=0 substitute the high-class budget and obtain
  F1(p,x,gamma)=3/2-2x-gamma(1-p)-2p(1/2-x)+(gamma/2)p(1-p).
For 1<=gamma<=2, p>=x>=0 and p<=1,
  F1(p,x,gamma)-F1(x,x,gamma)
    =(p-x)[gamma-1+2x+(gamma/2)(1-p-x)]>=0.
The factor in square brackets is at least gamma-1+(2-gamma/2)x>=0. Complete the square exactly:
  8(4-gamma)F1(x,x,gamma)-(12-8gamma-gamma^2)
    =[2(4-gamma)x+3(gamma-2)]^2.
Thus E_gamma>=L(gamma). The x<0 bound is also at least L(gamma), by the same square identity at x=0. At gamma=1 this gives 1/8+3/2*(x-1/2)^2 for x>=0.

## 3. Cross-block leakage strengthens gamma=1 to 7/50

Since T^{1/2} commutes with B and B^2<=d I,
  ||T^{1/2}B P_H||_F^2<=d tr(P_H T),
  ||T^{1/2}P_H B P_H||_F^2<=d tr(P_H T).
Subtract the two terms (P_L=I-P_H) and use the triangle inequality:
  tr(T C C^T)=||T^{1/2} C||_F^2<=4d tr(P_H T).
Also CC^T<=d P_L as positive semidefinite matrices. Since D=gamma I-T is positive semidefinite,
  d tr(P_L D)>=tr(D C C^T)=gamma||C||_F^2-tr(T C C^T).
Consequently tr(P_L D)/N >= gamma p(1-p)-4b+o(1). Adding the high-class upper trace bound for T gives the second inequality
  E_gamma >= tau-gamma(1-p)+gamma p(1-p)-5b.         (II)
For x>=0 define F2=3/2-2x-gamma(1-p)+gamma p(1-p)-5p(1/2-x).
For gamma=1, F2=1/2-2x+p(5x-1/2)-p^2.

If 0<=x<=2/5, (I) gives E_1>=1/8+3/2*(1/2-x)^2>=7/50.
If 2/5<=x<=1/2, note
  F2(p,x,1)-F2(x,x,1)=(p-x)(4x-1/2-p)>=0,
  F2(x,x,1)-7/50=(x-2/5)(4x-9/10)>=0.
Thus E_1>=7/50 in this case too. If x<0 E_1>=tau-1>=1/2. These estimates are uniform over all fixed offsets, all limiting degree distributions and all adjacency spectra. The scalar ledger is sharp at x=p=2/5, but this is not asserted to be an actual graph. Also E_gamma>=E_1-(gamma-1) for gamma>=1 by the elementary positive-part inequality.

At the high-mean saturation x=1/2, the high fraction has p>=1/2 and b=0. For j=0, or under the preceding trace-gap equality profile, p=1/2; at higher offsets mean saturation alone need not establish p=1/2 because the low class could contain surpluses below j. Then (II) gives E_gamma>=1/2-gamma*(1-p)^2>=1/2-gamma/4; in particular E_1>=1/4. This structural restriction does not exclude all equality witnesses. For d-regular graphs tau=sigma and tr(T)<=gamma N directly gives E_gamma>=sigma-gamma.

## 4. Residual multiplicity and mixed-sign factors

Every nonprincipal root obeys |d-mu^2|<=(sigma+o(1))*d (sigma>=3/2). Thus f_mu<= (sigma^2+o(1))*d. The E_gamma sum has at most r_gamma positive summands, and N/d^2->1. It follows that liminf r_gamma/d >= the stated positive-part energy bound divided by sigma^2. This argument applies to arbitrary real spectra, not only integral or algebraic-factor families.

For any fixed finite collection of factors X^2-t_i X+B_i-d, on a root mu we have d-mu^2=B_i-t_i mu and mu^2/d->1, uniformly over the factors. Therefore f_mu=t_i^2+O(d^(-1/2)). If every t_i^2<=gamma the combined roots contribute o(N) to the positive-part sum, regardless of multiplicity. All other roots individually contribute at most (sigma^2+o(1))*d. The same lower bound holds on their multiplicity outside the combined roots. This includes any mixture of traces -1,0,+1 at every fixed Ramsey offset, and also nonintegral traces with squared magnitude below 2sqrt(7)-4.

The result gives a necessary linear count of roots outside fixed windows, not universal nonexistence. The unrestricted root still admits spectra with a growing exceptional sector. Graph-to-spectral centering, clipping, and matrix norm arguments are mathematical proofs; the finite scalar and entry identities are supported by ClippedEnergy.lean, ClippedThreshold.lean and ClippedCrossEnergy.lean. Exact small graph controls and separate rational spectral controls do not certify existence of large Ramsey witnesses. No canonical filing is justified.
