# C33: mean-square shifted product directions and an effective gap theorem

The original JSP-000550 / Erdős 677 remains open. This checkpoint gives a distinct reduction for the primitive length-seven cases, and an infinite family of lengths (including even lengths), not a complete classification. It uses the already proved transport and large-height lemmas at C32; it does not repeat the finite direction searches or the local Jacobian computations.

## 1. A new degree-seven equation for a prospective seven-term collision

Use ordinary centers x=n+4 and y=m+4, F(z)=z(z²−1)(z²−4)(z²−9). Write r=b/a=F(y)/F(x)>1, alpha=r^(1/7), beta=alpha². The necessary defect ratios give r≤60, alpha<2, beta<4. Define

    U=x²−4=(x−2)(x+2), V=y²−4=(y−2)(y+2),
    Q(u)=(u+4)(u+3)²u²(u−5)²
        =u^7−42u^5−44u^4+465u^3+900u².

Then F(x)²=Q(U), F(y)²=Q(V), so a²Q(V)=b²Q(U). In particular the coefficient of u^6 vanishes, because the seven translated roots have sum zero. Let rho=V/U>1, G=gcd(U,V), and P/Q0=V/G over U/G in lowest terms (Q0 is a denominator, not the polynomial Q).

For any u>5 the logarithmic derivative E(u)=uQ'(u)/Q(u) is

    E(u)=2+u/(u+4)+2u/(u+3)+2u/(u−5).
    E'(u)=4/(u+4)²+6/(u+3)²−10/(u−5)²<0.

It tends to 7, hence E(u)>7. Thus Q(rho*u)/Q(u) is strictly decreasing as a function of u at fixed rho>1, with limit rho^7, and is strictly increasing in rho at fixed u. Consequently 1<rho<beta. For a fixed coefficient and a reduced direction P/Q0, at most one positive integral scale G can solve the equation with U>5. For distinct solutions at a fixed coefficient, x increasing implies rho strictly increasing.

A quantitative inequality follows without numerical logarithms. For the multiset c=(4,3,3,0,0,−5,−5), sum c=0 and sum c²=84. For f(w)=sum log(1+cw),

    f'(w)=−w sum c²/(1+cw).

Integrate from 1/(rho*U) to 1/U to obtain

    42(1−rho^(-2))/(U²(1+4/U))
       ≤ 7 log(beta/rho)
       ≤ 42(1−rho^(-2))/(U²(1−5/U)).

Since beta−rho≤beta log(beta/rho), beta<4 and U≥12 (x≥4), this proves

    0 < beta−P/Q0 < 42/U² < 75/x^4.             (A)

There is no search cutoff in (A). The two-sided integral inequality also proves beta−rho ~ 6(beta−beta^(-1))/U² along increasing solutions of this coefficient.

## 2. Two necessarily enormous continued-fraction jumps at every height

Use the previous fully occupied 49-cell theorem (seven-term/FULL_SUPPORT.md): every hypothetical disjoint seven-term collision has each packet W_ij>10^11, and different packets are coprime. The four packets belonging to rows x−2,x+2 and columns y−2,y+2 have product dividing G. Therefore G>10^44. Equation (A) now implies

    Q0² |beta−P/Q0| < 42/G² < 42*10^(-88).

By Legendre's criterion P/Q0 is a continued-fraction convergent of the irrational beta. The next partial quotient A2 satisfies 1/(A2+2)<Q0²|beta−P/Q0|<1/A2; consequently A2>10^86.

In the same collision let d=gcd(x,y) and p/q=y/d over x/d. The central packet implies d>10^11. The earlier scale window (T=2, h=3) yields 0<alpha−p/q<3/(x²−9)<7/x² for x≥4, and thus q²|alpha−p/q|<7*10^(-22). This is another convergent, whose next partial quotient A1>10^21. The two jumps are compulsory in the same exact solution, not independent candidate searches.

The two reduced directions also satisfy exact identities:

    G P=d²p²−4,  G Q0=d²q²−4,
    G(P q²−Q0 p²)=4(p²−q²),  gcd(G,d²) divides 4.

The last assertion follows since d² divides x² and y². These identities may couple the two continued-fraction searches, but they do not alone contradict any of the 22 coefficients.

## 3. Explicit stronger exponent and separation of distinct solutions

The prior large-height proof (descent/sources/search2/original-large-height/LARGE_HEIGHT.md) contains the stronger intermediate inequality

    s log g_ij ≤ h log m+9k^10,
    h=k², s=kh−(k−1)(k−2)/2

when alpha has degree k and log m>100 k^12. Here g_ij is the full gcd of terms in the two blocks. At k=7 all ratios are primitive; h=49, s=328. The exact comparison 49+9/(100*49)<(3/20)*328 gives g_ij<m^(3/20).

Let A1=x−2,A2=x+2 and B1=y−2,B2=y+2. Equality of LCMs implies that each A_i divides the product of its seven cross-gcds. The five columns outside {B1,B2} have gcd at most m^(3/20) each. Hence the product of the four selected cross-gcds is at least U/m^(3/2).

For any two pairs of positive integers with both within-pair differences equal to t, their four cross-gcds have product dividing t² gcd(A1 A2,B1 B2). To see this prime by prime, sort the valuations in the first pair as a≥a' and in the second as b≥b'. The smaller valuations a',b' are at most v_p(t). The four-minimum sum equals min(a,b)+min(a',b')+min(a,b')+min(a',b), of which the first two terms sum to at most min(a+a',b+b') and the last two to at most 2v_p(t). In this application t=4, so the product divides 16G.

Since m<y<2x and U≥3x²/4, we conclude

    G ≥ U/(16 m^(3/2)) > x^(1/2)/64,
    Q0=U/G < 64 x^(3/2).

With (A) this yields the explicit improved approximation exponent

    0 < beta−P/Q0 < 5,000,000 Q0^(-8/3)

for all hypothetical disjoint seven-term collisions satisfying log m>100*7^12. It improves the previous ordinary-center exponent, whose limiting value is 7/3. The height condition is on the application of the prior large-height lemma, not an unproved numerical assumption in the polynomial identity.

Further, for two such distinct collisions at the same coefficient with x1<x2, the shifted directions are strictly increasing, so

    1/(Q01 Q02) ≤ rho2−rho1 < 75/x1^4,
    Q01 Q02 < 4096 (x1*x2)^(3/2).

Combining gives x2 > x1^(5/3)/307200^(2/3) > x1^(5/3)/5000. This is an effective gap theorem for the original collision candidates of one fixed coefficient, not a count of all solutions and not a bound on the first or last solution.

## 4. An infinite Pell family, including even lengths

Use doubled centers X=2n+k+1, Y=2m+k+1, offsets j=1−k,3−k,...,k−1 and F_k(z)=product(z+j). Suppose k²−3t²=1 with k≥3, t>0. The Pell recurrence (k,t)->(2k+3t,k+2t), starting at (2,1), gives lengths 2,7,26,97,362,1351,...; all the displayed pairs satisfy the identity, opposite parity and t≤k−1, so ±t are offsets. The sum of squared offsets is k(k²−1)/3=k t².

Now U=X²−t² and V=Y²−t² are four times actual two-term products in the two intervals (whose selected terms differ by t). Put c_j=t²−j², S=sum c_j²>0, C=max(−c_j)≥0 and Q_k(u)=product(u+c_j). Then

    F_k(X)²=Q_k(U),  sum c_j=0,  Q_k(V)/Q_k(U)=r².

In any positive integral solution U>C. The logarithmic derivative uQ_k'(u)/Q_k(u)=k+sum c_j²/[u(u+c_j)] strictly decreases to k, since every nonzero summand is strictly decreasing. Therefore the transformed ratio rho=V/U is increasing with U at fixed coefficient, is below beta=r^(2/k), and determines at most one positive scale. Integrating the same derivative identity gives

    S(1−rho^(-2))/(2 U²(1+max(c_j)/U))
        ≤ k log(beta/rho)
        ≤ S(1−rho^(-2))/(2 U(U−C)).

In particular the error is of order X^(-4) at fixed k,r. If r is primitive (alpha has degree k), beta is irrational: adjoining alpha to Q(beta) has degree at most two, so [Q(beta):Q]≥k/2>1.

The previously proved fixed-k primitive transport theorem (theory/TRANSPORT_SUPPORT.md) gives W_ij=X^(1/k+o(1)) along any sequence of hypothetical collisions of unbounded X at that coefficient. The product W_S of the four selected packets divides gcd(U,V). Conversely gcd(U,V) ≤ 4 lambda_k² W_S, where lambda_k=lcm(1,...,k): for a prime with its maximal power >k in both selected pairs, its two-term valuations exceed that maximal exponent by at most floor(log_p k); if an owner is absent in one pair or the maximal power ≤k, its selected-product valuation there is at most 2 floor(log_p k). This accounts for every prime, including the common factor 4. Therefore G=gcd(U,V)=X^(4/k+o(1)), and Q0=U/G=X^(2−4/k+o(1)).

For every fixed Pell length k≥7 and primitive coefficient, every tau<2k/(k−2) has an effective constant and threshold for the necessary inequality |beta−P/Q0|<const*Q0^(-tau). In particular the limiting exponent at k=7 is 14/5, greater than 7/3 for the ordinary centers. The next continued-fraction partial quotient is X^(8/k+o(1)); the distinct-solution gap has limiting exponent (k+2)/(k−2), since distinct rho are increasing and their distance is at least the reciprocal product of their reduced denominators. For k=7, the ordinary-center denominator and jump respectively have sizes X^(6/7+o(1)), X^(2/7+o(1)). Thus the logarithms of the shifted-square denominator and jump are asymptotically 5/3 and 4 times their ordinary-center counterparts, respectively. The statements with o(1) express effective inequalities with arbitrary fixed slack, from the previous interpolation bounds; they do not assume an unbounded sequence exists.

An explicit weaker exponent at every Pell length comes from the earlier large-height intermediate inequality. Set

    c_k=(k²+9/(100k²))/(k³−(k−1)(k−2)/2),
    D_k=2(k−2)c_k<2.

The four-gcd inequality above and the other k−2 columns of each selected row give Q0≤t² m^D_k (the common factor 4 cancels). Under log m>100 k^12, the earlier proof gives n>m/4 and alpha<3; hence X>m/2, X>2k, U>X²/2, U−C=X²−(k−1)²>3X²/4, and S≤k^5. It follows that

    beta−rho < 192 k^4/m^4
             ≤ 192 k^4 (t²)^(4/D_k) Q0^(-4/D_k).

Here 4/D_k>2; this is a fully specified exponent and constant derived from the previous theorem. It applies to infinitely many even lengths, for which the ordinary center need not be a block term. Roth gives finiteness for each fixed primitive coefficient in this family, but no effective terminal height via Roth.

## 5. What is still missing

An independently established effective lower irrationality estimate for beta with exponent strictly below 14/5 (at k=7), together with the effective packet estimates, would provide a global finite cutoff for the corresponding original LCM problem. None of the currently read sources supplies that bound for the 22 values. Bennett's 1997 paper (DOI 10.1112/S0024611597000269) gives much weaker displayed degree-seven exponents for several integer radicands; those are not applicable certificates for these beta. A separate rank/index proof could still close a fixed coefficient using the earlier abelian-logarithm strategy. The shifted-product equation has repeated roots and is a change of variables, not an asserted new low-genus quotient.

The two-convergent constraints and gap estimates do not solve a single primitive length-seven coefficient at all heights. No new Lean build, Magma rank, organizer submission or acceptance was obtained. The original unrestricted problem and claim #59 remain open. The next task is to seek an effective lower bound or a global compatibility obstruction for the simultaneous approximants, or a genuine specialized MW index/rank certificate. Do not repeat the already completed height scans simply because there is a new parametrization.
