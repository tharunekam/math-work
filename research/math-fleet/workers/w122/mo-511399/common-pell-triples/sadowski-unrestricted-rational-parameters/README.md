# Rational Sadowski parameters and unrestricted positive origins

The Sadowski conic is \(u^2=33t^2+46t+17\), with \(b=12t+7,\ c=12t^2+19t+8\). Write \(D=8+10v-v^2,\ N=v^2-6v-8,\ t=N/D,\ u=2(v^2+8)/D\). Its split elliptic curve is \(Y^2=X(X-P)(X-Q)\) with \(F_0=v^4+76v^2+64,\ G=5v^2-2v-40,\ P=6D(v-4)(v+2)F_0,\ Q=4DvG^2\). The original coordinate is \(X=DF_0G(1+x)\). Use the saturated basis \(G_1,G_2,G_3\) from the [generic-group certificate](../sadowski-generic-mordell-weil/README.md), corresponding to the original inputs \(0,(21t+13-3u)/2,4t+1\). A chart origin and destination in this article are fixed points of E(Q(v)). Distinct rational v specialize their chart to positive integral coefficients and positive integral input and ordinate. The parameter is unrestricted, in particular t and the Pell ordinate can be nonintegral.

**Theorem.** Only the original origin supports two or more recurring positive rational destinations. Its five positive destinations are the five inputs published by Sadowski. Every other origin supports at most one. The enumerations below are over all words, both for the origin and for the destination. A quadratic section over a different function field is outside the stated group.

The three chart ratios are rational functions of v. Infinitely many simultaneous integral values force their pole union to have at most two geometric points by Siegel's theorem on integral points, applied to their graph over the parameter line with these points removed. One may choose the parameter as a primitive integral homogeneous pair: if the integer ratios alone generate a proper subfield, the points on the curve finite over their graph still satisfy integrality on its normalization over a fixed localization of Z. At least one ratio is nonconstant since the cross-ratio of the three roots with infinity is nonconstant. If the geometric union is only a pair of nonreal conjugates, all three ratios are bounded on the real projective line and the finite set of integral triples would contradict that nonconstancy. Thus all eligible poles are real.

## A rational additive differential

Put ξ=X/Q and η=Y/Q^(3/2) and λ=P/Q. Derivatives in the next formula are with respect to λ. The Legendre differential ω=dξ/η has Picard–Fuchs operator L=4λ(1−λ)∂²+4(1−2λ)∂−1; direct differentiation gives Lω=dξ(2η/(ξ−λ)²), with dξ denoting differentiation in the endpoint. Applying L to the incomplete integral from infinity to the section and dividing by √Q gives a rational function μ:
\[
\mu=\frac{2Y}{Q^2(\xi-\lambda)^2}
 +\frac{Q}{Y}\left(4\lambda(1-\lambda)
  \left[\frac{\xi'}{2(\xi-\lambda)}+\xi''-\xi'\left(\frac{Y'}Y-\frac{3Q'}{2Q}\right)\right]
       +4(1-2\lambda)\xi'\right).
\]
Locally analytic logarithms add modulo periods, and L kills every period, so μ is additive and torsion has μ=0. For the explicit three generators the numerator/denominator degrees are (15,20),(21,26),(15,20). The Wronskian for v-derivatives has degrees (35,56) and is nonzero, giving independence of these three functions and nonvanishing of μ on every nontorsion word.

At a place with uniformizer τ put m=min(0,ord P,ord Q). Whenever ord X<m, the Abel integral at infinity begins with a nonzero constant times sqrt(Q/X). Its order is k+(ord Q−m)/2 where k=(m−ord X)/2. In the τ coordinate write L=A∂τ²+B∂τ−1. Derivatives lower normalized order by at most one, including Puiseux powers, hence
\[
 k\le \operatorname{ord}\mu+m/2+\max(0,2-\operatorname{ord}A,1-\operatorname{ord}B).
\]
If N denotes the minimum order of the three μ-functions at this place and Wτ their τ-Wronskian, Gaussian elimination on the Taylor coefficients gives
\[
 \operatorname{ord}\mu\le \operatorname{ord}W_\tau-2N+2 .
\]
Indeed the normalized three-dimensional space has three distinct filtration jumps 0<a1<a2 after its first jump at zero; its Wronskian order equals a1+a2−3 after the common τ^N is removed. The displayed estimate follows since a1≥1. The proof also applies at infinity, using τ=1/v.

The verifier splits the complete zero/pole support of \(P,Q,Q-P,A,B,W\) and the three characters by squarefree gcd decomposition over the rationals, retaining their multiplicities. At infinity it changes coordinates by \(A_\tau=A/v^4,\ B_\tau=2A/v^3-B/v^2,\ W_\tau=-v^6W\). At a possible pole, every abscissa has order at least \(m-2K\) for the certified upper bound \(K\) on \(k\). With \(T_i=(e_i,0)\), the identity \((X(S+T_i)-e_i)(X(S)-e_i)=(e_i-e_j)(e_i-e_k)\) bounds each contact from above. Thus the defect in the inequality \(\operatorname{ord}(X(H)-X(O))\ge\max_i\operatorname{ord}(X(O)-e_i)\) is at most
\[
\max_i \operatorname{ord}((e_i-e_j)(e_i-e_k))-2m+4K.
\]
The [previous height argument](../sadowski-all-recurring-origins/README.md) gives \(\sum\max_i\operatorname{ord}(X(O)-e_i)\ge2H_O-8\), while outside the at most two poles the defect vanishes. The exact rational-polynomial valuation table gives k≤5 at every real place and defect at most 20 per real place. The only bound as large as 32 occurs at v²+8=0 and hence is irrelevant to a real pole. Outside the finite exceptional divisor the loss is at most 16, and infinity contributes at most 13. The divisor sum gives \(2H_O-8\le40\), so \(H_O\le24\); off the two poles the destination has no larger local contribution than the origin, while the two poles add at most \(2\cdot2K\le20\). Thus \(H_H\le44\). Ordinary abscissa heights are larger by at most eight, hence bounded by 32 and 52. The finite-height enumerator from the integral Pell packet now covers 1,684 words up to sign and torsion before enforcing the separate bounds. The old least eigenvalue bound 280/3072 and height upper 52/2+5 give every free coefficient magnitude at most 18. The verifier loops through 20 in every direction. At each prime, it retains 417 origins and 962 destinations, giving 400,737 ordered pairs after removal of the 417 diagonal pairs.

At the primes 101 and 103 the specialized sections are taken on the same smooth good model as in the earlier modular enumeration. A pole-count reduction gives a necessary condition by homogeneous numerator/denominator cross multiplication and gcd cancellation; degree cannot increase under reduction on a degree-bounded integral model. The earlier primitivity check prevents an entire displayed denominator from vanishing silently mod p. Ten pairs survive. Seven are the earlier seven from the prescribed-pole ensemble. The extra three all start at G1 and end at G3+Tq,G2+Tq,G1+G2+G3, with specialized inputs respectively
\[
 -D^2/(v^2+6v-8)^2,\quad -D^2/(4(v^2-v+4)^2),\quad -D^2/(v^2+2v+16)^2 .
\]
They have no positive value. The old seven include the original five at one origin, and one destination each for two other origins. Their six integral-Pell positive families are described in the preceding certificate.

The fixed group hypothesis matters here. On parameters with the original integral Pell conditions the earlier recurring-input theorem also treated rational abscissa with a quadratic ordinate. The present arbitrary-parameter assertion concerns E(Q(v)) and its rational origins.

At each checking prime the first algorithm factors every relevant root difference and denominator. It compares three valuation vectors, including infinity, at every irreducible divisor that can be a pole of a quotient. Distinct irreducibles have degree equal to the number of geometric roots. Counting those roots limits the total to two. It accounts for 2,220 irreducibles at 101 and 2,212 at 103. The separate 103 algorithm computes the lowest terms of the three rational functions individually and takes the lcm of their squarefree denominators, including infinity. Both algorithms check the same ten pairs. The three extra input formulas are checked over Q(v), using the exact elliptic group law.

## Exactly one nonintegral Pell orbit has two marks

Write \(t=r/d\) in lowest terms with \(d>1\). A primitive integral chart representing the original ratios, where positive, has coefficients \(L,Lb,Lc\), for the least positive integer \(L\) clearing the denominators, and divides its inputs by \(L\). Thus any surviving mark must already be an integer divisible by \(L\).

**Theorem.** For \(t>0\), a nonintegral rational point of the parameter conic has two of Sadowski's five sections as positive integral inputs precisely on the single orbit
\[
 (33r+92)+s\sqrt{33}=(59+11\sqrt{33})(1057+184\sqrt{33})^k,\qquad k\ge1,\quad t=r/4 .
\]
Here \(s>0\) and either sign of the Pell ordinate is allowed. The chart has integral coefficients \(1,3r+7,(3r^2+19r)/4+8\). Its two inputs from the five fixed sections are \(r+1\) and \((21r+52+3s)/8\). No other nonintegral positive parameter has more than one of these sections as a positive integral input.

To prove it, the five are \(t,4t+1,x_\pm=(21t+13\pm3u)/2,\ F=(16t^2+20t+5)(144t^3+276t^2+157t+24)\). The first is unavailable. In fact **\(F\) is nonintegral at every nonintegral rational parameter on the conic**. Its coefficients in increasing degree are \(120,1265,4904,8752,7296,2304\). A denominator prime for \(t\) at which \(F\) is integral must divide 2304. For \(e=v_2(d)=1\) the linear term has uniquely minimal valuation −1. For \(e=2\) the terms of degrees 1,3,5 all have valuation −2, and every other term has larger valuation. Three unit residues sum to a unit modulo 2. For \(e\ge3\) the degree-five term is uniquely minimal and has negative valuation. Thus \(d=3^e\) if \(F\) is integral. Put \(z=du\), an integer since \(z^2=33r^2+46rd+17d^2\). For \(e\ge2\) this square has 3-adic valuation one. For \(d=3\) the same equation yields \(3\mid z\) and \(r\equiv1\bmod3\). But \(27F(r/3)\equiv r^3(1+r)^2\not\equiv0\bmod3\).

Both \(x_\pm\) integral would give \(d\mid21\). The parameter equation rules out \(7\mid d\) since 33 is a nonsquare modulo 7. For \(d=3\), the congruence \(r\equiv1\bmod3\) forces \(3\mid L\) from \(c=(4r^2+19r)/3+8\). Their sum \(7r+13\equiv2\bmod3\) prevents both being divisible by \(L\). Thus two simultaneous marks must comprise \(4t+1\) and one signed input. This forces \(d=2\) or 4. If \(d=2\), \(c\) is a half-integer with odd numerator, whereas \(4t+1\) is odd. The last possibility is \(d=4\).

For \(d=4\) and \(s=4|u|\) the exact conic equation is \(R^2-33s^2=-512\), \(R=33r+92\equiv59\bmod66\). The inverse and forward powers of \(\epsilon^2=1057+184\sqrt{33}\), \(\epsilon=23+4\sqrt{33}\), preserve this congruence, oddness of \(s\), and positivity of \(R+s\sqrt{33}\). Each orbit has a representative with \(\sqrt{512}/\epsilon\le R+s\sqrt{33}<\sqrt{512}\epsilon\). Using the negative conjugate gives
\[
 |R|\le4\sqrt{512\cdot33}<521,\qquad 0<s\le23\sqrt{512/33}<91 .
\]
An exact finite enumeration in that box leaves \((59,11)\) alone. Its \(r=-1\). The real value \(R=(\alpha-512/\alpha)/2\) strictly increases with \(\alpha=R+s\sqrt{33}\), and the next representative has \(r=3911\), so exactly \(k\ge1\) give \(t>0\). The recurrence on \((r,s)\) is \(r'=1057r+2944+184s,\ s'=184(33r+92)+1057s\). It preserves \(r\equiv7,\ s\equiv3\bmod8\). In particular \(L=1\); of the two signed inputs only the displayed plus sign for \(s>0\) gives an integer. It is positive, and distinct from \(r+1\) since \(21r+52+3s>8r+8\).

The first three positive numerators \(r\) are 3,911, 8,273,743 and 17,490,694,679. At \(v=-108/145\), \(t=3911/4\), the positive primitive coefficients are \((1,11740,11490526)\) and \((x,y)=(3912,89878906117),(18704,939544499655)\). The direct integer square checks are included. The theorem counts the five specified sections at an individual fiber; an isolated input from another section is a separate question.

Run `node verify.mjs` to reproduce the rational differential, pole divisor table, all finite-field height and origin tests, and exact identities.
