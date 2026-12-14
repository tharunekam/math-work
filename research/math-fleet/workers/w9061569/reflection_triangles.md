# Triangle-sensitive stability of simultaneous reflection matching

G26 W9061569, based on worker HEAD 16a4c18ca83f705667220baf6b031fcb82bfb326. This extends reflection_central.md, not the historical leave classification or prior separate signed moment result. It is a necessary-condition theorem, not the Ramsey root.

## Finite signed defect

Use the two exact maximum matchings R0(x)=-x, R1(x)=-1-x on a multiset of n real roots with |x|>1. Let S0,S1 be the unmatched counts; let h>0, delta=|x|-h, E=4 sum delta^2, Z=sum sign(x) delta, and D=E-4n+4S0+6S1. The alternating paths and energy formulas are those of reflection_paths.md and reflection_central.md at m=2.

We prove the strengthened inequality |Z+S0| <= D and the bad-component vertex bound n_bad <= (9/2)D, where bad means a path with length other than four (all odd paths included).

For a path with 2l vertices starting and ending with colour 0, the signed deviations cancel in every R0 pair, and S0=0. The path defect is at least 4|l-2| by the central support. For a path with 2l vertices starting and ending with colour 1, each R1 pair sums to -1 and signs balance, so Z=-l, S0=2. The defect is at least 4|l-2|+2(l-2) >= 2|l-2|, dominating |Z+S0|. Both even cases give defect/size >= 1/3 when l != 2. On either length-four even type, defect equals 4 times its size times the square of the mean magnitude offset c.

For an odd path of size k=2l+1, reverse it to start with colour 0 when l>=1. Let epsilon in {-1,1} be its majority sign, and c its mean magnitude offset. The signed sum cancels on the l R0 pairs. If a is the initial magnitude offset, successive offsets are a-epsilon*i, each repeated twice except the singleton at i=l. Thus c=a-epsilon*l^2/k and Z=epsilon*c-l(l+1)/k. S0=S1=1. Write v=l(l+1)/k. Its defect is (F(l)+F(l+1))/2+v-4k+10+4k*c^2. The central supports and |l-2|+|l-1|>=1 show this is at least v+4k*c^2. For l>=1, v>=2/3 and v/k>=2/9. The inequality |1-v+epsilon*c| <= v+4k*c^2 follows from ±c<=1/4+c^2, k>=1, v>=2/3. For l=0 the exact defect is 6+4c^2 >= |1+epsilon*c|. Sum the signed inequalities by the triangle inequality. Sum the bad-component ratios to get n_bad <= (9/2)D. No approximation or algebraic factor restriction is needed.

## Graph transfer

For actual C4-free graphs with minimum degree >=d at N=(d+j)^2+floor((d+j)/2)+eta, fixed j and eta in {0,1}, let alpha be mean degree surplus, rho=tr(A^3)/(Nd) the triangle-edge fraction, sigma=2j+3/2. Use the raw spectral budget and outlier deletion from reflection_paths.md. Write h=sqrt(d), remove the principal root. The remaining eigenvalues satisfy |mu|=O_j(h) by the row bound on the leave matrix and min-max on 1-perp, and sum (|mu|-h)^2=O_j(N). The signed deviation Z/N changes by o(1) when deleting the O_j(N/h) roots with ||mu|-h|>sqrt(h), by Cauchy-Schwarz. The unmatched fractions change by at most o(1) on each reflection (restriction of maximum matchings and conversely extending matches by leaving deleted vertices unmatched). On retained roots the scaled squared-deviation energy is at most the raw spectral energy plus o(N).

For the full nonprincipal spectrum, exactly sum mu(mu^2-d)=tr(A^3)-(lambda^3-d*lambda) since tr A=0. For delta=|mu|-h, mu(mu^2-d)/d = sign(mu)*delta*(2+3delta/h+delta^2/h^2). The uniform |mu|=O_j(h) bound and sum delta^2=O_j(N) give difference from 2Z of O_j(N/h). The principal term divided by Nd tends to one since lambda=d+O_j(1). Hence Z/N=(rho-1)/2+o(1).

Along a sequence with convergent alpha,rho,s0=S0/N,s1=S1/N, put Delta=sigma-2alpha-4+4s0+6s1. The finite signed defect yields

    |s0-(1-rho)/2| <= Delta.

At j=0, q=max(s0,s1) satisfies

    q >= max((3+2alpha-rho/2)/11, (2+2alpha+rho/2)/9).

Indeed remove the absolute value in each direction and use s0,s1<=q. At rho=0 this gives 3/11+2alpha/11, at rho=1 it gives 5/18+2alpha/9 (the previous separate signed bound may be stronger there). At q<=1/4+epsilon, the central bound implies alpha<=5epsilon and Delta<=10epsilon-2alpha; in particular the limiting fraction of retained roots in paths of size other than four is at most (9/2)Delta.

## Equality rigidity and energy

At nearest bands, if q=1/4, alpha=0, Delta=0, s0=s1=1/4 and rho=1/2. The bad-root fraction tends to zero. The retained even length-four paths of each type each occupy asymptotically half the full spectrum, since each contributes two unmatched copies of its endpoint's missing colour. Their mean-offset squared sum weighted by size is o(N). The retained raw energy tends to 3/2 by the exact central lower bound and the graph upper bound, and discarded raw energy is o(N). Bad-path retained deviation energy is also o(N), since its defect is o(N) and its total number of roots and endpoint slots are o(N).

Consequently the limiting distribution of f=(d-mu^2)^2/d is supported at 0,1,4 with masses 1/4,1/2,1/4 respectively; the excess energy mean (f-1)_+ tends to 3/4. In detail the good paths have magnitude offsets (-1/2,-1/2,+1/2,+1/2) or (-1,0,0,+1), plus a common shift with mean square o(1). The raw energy can replace 4 delta^2 on retained roots with mean error o(1); for good roots the difference in 4 delta^2 from the displayed centered offsets has mean absolute error o(1) by Cauchy-Schwarz. The bad and removed raw energy is negligible, so this also proves convergence of the excess mean, not merely weak convergence.

Thus the sharp algebraic boundary from reflection_central.md is now tied to a specific triangle density and excess energy for actual graphs. This is not a universal contradiction: we have not excluded graphs with both of those limiting values. No new external novelty claim or canonical prize submission is made. The scalar Lean file is separate from this mathematical graph transfer.
