# Triangular likelihood debt for adaptive coordinate transcripts

Status: written mathematics; exact rational regression on actual finite cube graphs and separate synthetic scalar controls. The canonical scalar Lean candidate and the repaired geometric bridge require a pinned checker return. No unrestricted density bound is claimed.

## 1. Exact price-debt inequality

Use the notation and admissible adaptive trees of adaptive_transcript_debt.md. The input has positive surplus delta and positive vacancy v, lambda=delta/v, and B is the unrestricted cap on surplus minus lambda times vacancy, including each repeated-leaf embedding. Write theta=4B/delta-1. At a leaf, let U,V be the free-axis ambient-scaled surplus and vacancy; U_all,V_all include all original axes. Put

    u=U/delta, w=V/v, L=V_all/v,
    alpha=1+theta-2u+w = 4(B-U/2+lambda*V/4)/delta.

Then w>=0, L>=w, alpha>=0. Independently retaining every free row with the SAME probability t gives the valid cap

    u*t-w*t^2 <= (1+theta)/4      (0<=t<=1).

Choose t=1/(1+w), which is allowed even when w=0. Substitute 2u=1+theta+w-alpha and multiply by 4(1+w)^2. The exact rearrangement, after division by 1+w, is

    f(w) := (w-1)^2/(w+1) <= theta*(w-1)+2*alpha.       (1)

This choice is not the half-retention perturbation and retains the full one-sided price information in each leaf.

Let a=(delta-E U)/delta be the signed queried-edge surplus in relative units and r=(v-E V)/v the fraction of geometric vacancy flags removed by the queries. Then E w=1-r, E L=1, E alpha=theta+2a-r. In particular epsilon0=theta+2a>=r>=0. Since

    f(x)=x-3+4/(1+x),

we have f(w+s)<=f(w)+s for every s>=0. Averaging (1) and applying this with s=L-w gives the sharper joint inequality

    E f(L) + (1+theta)*r <= 2*epsilon0
                           <= 2*(theta+k/(n*delta)).    (2)

Here k is the expected coordinate-query count, and the last step uses |delta-E U|<=k/(2n). The proof retains the sign of the removed vacancy term; simply bounding the leaf likelihood and then ignoring removal would give a weaker bound. The same scalar argument applies to the uniformly sampled m-face family of face_ratio_stationarity.md with its own m-normalized statistics and common cap B, a=r=0. In that application L=w=v_F/v.

## 2. Rare transcript events, support and stopping

Let P be the ordinary transcript distribution at a uniform vertex (including any independent random seed) and Q its vacancy-biased distribution. The likelihood ratio is exactly L, as the hidden ordered geometric pair is sampled uniformly and then conditioned on vacancy. Hence E_P f(L) is the triangular discrimination

    D(P,Q)=sum_T (P(T)-Q(T))^2/(P(T)+Q(T)).

All zero terms are assigned zero. Put epsilon=theta+k/(n*delta). Equation (2) gives D<=2epsilon, so Cauchy gives TV(P,Q)<=sqrt(epsilon). The squared Hellinger distance in the convention E_P (sqrt(L)-1)^2 is at most D. This is a relative squared-distance bound, not just the previous L1 concentration.

For any transcript event A with probabilities p=P(A), q=Q(A), Cauchy on A and its complement yields

    (p-q)^2/(p+q) + (p-q)^2/(2-p-q) <= D.              (3)

For q>=p, dropping the second term gives q-p<=epsilon+sqrt(epsilon^2+4epsilon*p). Thus rare ordinary events cannot carry a fixed positive vacancy-biased mass when epsilon vanishes. This does not require bounded likelihood ratios.

For A={L=0}, q=0; (3) reduces to 2p/(2-p)<=2epsilon, so

    P(L=0) <= 2epsilon/(1+epsilon).                    (4)

For uniformly sampled m-faces the same argument has epsilon=theta, and since a nonzero vacancy count is at least 1/S_m, S_m=binom(m,2)*2^(m-2), it strengthens the previous integer support window to

    S_m*v >= (1-theta)/(1+theta)    (theta<=1).          (5)

This improves the relative error near theta=0 from order sqrt(theta) to order theta. It complements, but does not supersede, the stronger support-size lower bound in vacancy_support_window.md; it is a statement about the probability of a face with zero vacancy.

The estimates apply to every stopped subtree, since it is still admissible and its mean number of queries does not increase. For 0<b<=1 stop a given admissible tree at the first prefix for which its full likelihood L is outside [1-b,1+b]. On an exit f(L)>=b^2/(2+b). Consequently the ordinary probability of any such exit is at most 2epsilon*(2+b)/b^2. Under the vacancy-biased law the probability is at most 2epsilon*(1+b)*(2+b)/b^2: on the same exit set L/f(L)<= (1+b)*(2+b)/b^2 (differentiate on either side of 1, or compare numerator and denominator by elementary rational algebra). These are bounds on the entire stopped trajectory, not only a fixed terminal depth.

## 3. Exact sequential information budget

Take an independent fair label J in {-1,+1} specifying whether the root is sampled under P or Q, and use the mixture M=(P+Q)/2. At every prefix let

    Z=(L-1)/(L+1)=E_M[J | prefix].

Then Z starts at zero, is a martingale under M, and E_M Z_final^2=D/2. Padding a finite stopped tree with deterministic no-op observations, orthogonality of the martingale increments gives the exact identity

    sum_t E_M (Z_t-Z_(t-1))^2 = D/2
      <= epsilon0-(1+theta)*r/2.                        (6)

Independent seeds have zero initial label information. For the binary-label mutual information, in bits,

    I(J; transcript)=E_M [((1+Z)/2)log2(1+Z)
                             +((1-Z)/2)log2(1-Z)]
                    <= E_M Z^2 <= epsilon.

Indeed the bracket in natural logarithms has the even-power expansion sum_{j>=1} Z^(2j)/[(2j)(2j-1)], whose nonnegative coefficients sum to ln(2). Continuity gives the bound at the endpoints. The chain rule therefore bounds the sum of conditional information about the fair hidden label contributed by all adaptive reveals, even when the tree is long. Neither this binary-label information nor the triangular distance bounds KL(Q||P) uniformly without tail control.

For clarity, the scalar cap itself admits a diverging-KL countermodel. Give a rare transcript ordinary mass p and vacancy-biased mass q, with free/full likelihood w=L=q/p there and (1-q)/(1-p) on the complement. Take u=0 on the rare transcript and u=1/(1-p) otherwise. Then E u=E w=1. For q<1/2 the exact common cap on u*t-w*t^2 is 1/[4(1-p)(1-q)], so theta=1/[(1-p)(1-q)]-1 tends to zero when p,q tend to zero. But q ln(q/p)+(1-q)ln((1-q)/(1-p)) diverges with p=exp(-1/q^2). This is only an abstract two-leaf scalar model, not a cube construction. It shows why the previous likelihood-ratio-tail obstruction is not removed by scalar stationarity.

## 4. Replay and scope

The replay extends the previously pinned adaptive-transcript geometry regression, keeping its literal graph/leaf embedding and square-count checks. It adds exact rational checks of (1), the addition inequality, the joint budget (2), all leaf-subset event contractions (3), zero-support bounds, and the exact posterior martingale increment identity (6). Separate synthetic scalar families include the equality control and rare-event countermodels. Actual and synthetic counts are kept distinct. The actual tested trees do not enter the small-gap regime; the asymptotic conclusions rely on the written proof, not those finite samples. The mutual-information logarithm argument is analytic, not a floating-point test. The remaining challenge is still a geometric low-query mark or an unrestricted route. The root CofinalSparseWitnesses, a 683-edge Q8 witness, and any publication remain unproved/unclaimed.
