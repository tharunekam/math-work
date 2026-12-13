# Weighted recursive distinct-fibre smoothing at all ranks

This resolves the arbitrary-weight restriction left in the previous recursive monochromatic gap-one milestone. It concerns a label-symmetric distinct-child expectation, not the unrestricted Turan density or an arbitrary deterministic template with nonuniform child marginals.

For r>=3, q>=r, let w be nonnegative weights summing to one. Write e_j for elementary symmetric polynomials and p_r=sum w_i^r. The function
    H(w)=e_r(w)/(1-p_r(w))
on the nonsingular simplex is maximized uniquely at uniform weights, whenever q>=r. Define H=0 at vertices; this extension is continuous because if one coordinate is 1-t, e_r=O(t^(r-1)) while 1-p_r>=1-(1-t)^r-t^r is of order t. (For q<r the numerator is zero.)

Proof. Hold all but two coordinates fixed; let their sum be s, the remaining total t=1-s, and z=xy. Set B=e_(r-2)(rest), A=e_r(rest)+s e_(r-1)(rest), D=1-s^r-sum_rest w_i^r. Then H=(A+Bz)/(D+h(z)), with h(z)=s^r-x^r-y^r and 0<=z<=s^2/4.

For 0<z<s^2/4, h'(z)=r (x^(r-1)-y^(r-1))/(x-y)=r(r-1) integral_0^1 (u x+(1-u)y)^(r-2) du. Substituting x,y=(s +/- sqrt(s^2-4z))/2 and expanding the integral leaves only even powers of sqrt(s^2-4z), all with nonnegative coefficients. Thus h' is nonnegative and nonincreasing, with h'(0)=r s^(r-2); these properties extend to the endpoints by the polynomial expression. Hence h(z)-z h'(z)>=0.

Counting extensions of (r-2)-subsets gives (r-1)e_(r-1)<=t B and r(r-1)e_r<=t^2 B. Consequently A<=B*t*(t+r*s)/(r*(r-1)). Also D>=1-s^r-t^r>=r*s^(r-1)*t+binom(r,2)*s^(r-2)*t^2, by the binomial theorem (the two terms are distinct for r>=3). If B,s,t>0, this implies strictly
    B D > B*s^(r-2)*t*(t+r*s)/(r-1) >= A*h'(z).
Indeed r>r/(r-1), and binom(r,2)>1/(r-1). Therefore the derivative numerator B(D+h)-(A+Bz)h' = BD-Ah'+B(h-z h') is positive. Smoothing an unequal pair increases H strictly whenever e_r(w)>0, because then B>0 and s,t>0 for every unequal pair. A positive maximum exists by continuity and compactness; at such a maximum no unequal pair can exist. Thus the unique maximum is uniform. Equivalently the strict finite secant identity follows by replacing h' with the secant slope m and using concavity h(z1)>=z1*m.

For any permutation-invariant random distinct-label template, each r-label subset has the same retention probability alpha. Its recursively completed expected density is alpha*r!*H(w). The preceding result makes uniform weights optimal at every fixed q, for all ranks and gaps, including the omitted-triple constructions and the shared-clock gap-one construction. For gap one, combine with the pinned exact equal-weight optimization: q=7 or 8 at rank 3, and q=r^2(r-1)/2-floor((r+1)/3) for r>=4. Thus these are exact joint optimizers of arbitrary weights and integer q within this label-symmetric recursive construction. No new unrestricted numerical density claim, no exact root.

Exact deterministic BigInt regression (see replay) checks pair smoothing, strictness at positive density, uniform domination, elementary-symmetric inequalities and discrete h-secant bounds. Scalar Lean helpers are candidates only until native verification.
