# A direct finite horizontal phase strip in the shifted square coordinate

Use the exact square Poisson product of SQUARE_FINITE_POISSON_TUBE.md and the hazard notation of SQUARE_SHIFTED_CONCAVITY_VARIANCE_TUBE.md. For every integer k>=2 put p=1/t-1/k and q=1/p. If q=x+i y is nonzero, x>=0 and |y|<=pi/2, then the actual finite pole-normalized square transform S_k(t) is nonzero. Here t=q/(1+q/k), so Re(1/t)>=1/k>0 and the physical transform exists. The result is uniform in k and includes the imaginary boundary of the shifted half-plane. For k=1 the profile is identically one.

This is a finite shifted-coordinate counterpart of the unshifted limiting horizontal strip in SQUARE_SPACINGS_POISSON_PROFILE.md. It is not a claim about every point of the physical disk.

## A decreasing density conditional on the finite spacings

Fix a realization of the positive holding lengths. The rates split as c_s=d_s p+r_s, where d_s=ks/(k-s) is increasing and r_s=(s-1)/(k-s) is nonnegative. In the jth Poisson factor change variable from chronological time to cumulative hazard A=integral d_s. Then

    I_j=integral_0^infinity exp(-p A) f_j(A) dA,

where f_j(A)=exp(-R(v(A)))/d_s until the jth endpoint and zero past it. R is the cumulative r-hazard. Both the increasing d_s and the nonnegative r_s show that f_j is nonnegative and nonincreasing, with initial value c=(k-1)/k. Its support is finite for each realized path. Endpoint values are immaterial.

Write p=a+i b, a>=0. For b>0 the sine integral against the decreasing density exp(-a A)f_j(A) is nonnegative: pair successive half-periods, extending the density by zero. The alternating half-period absolute masses decrease. Hence the sine integral is at most its first positive half-period, and by direct elementary integration,

    0 <= -Im I_j <= c |b|/(a^2+b^2) [1+exp(-pi a/|b|)] <= 2c |y|.

For b<0 conjugate the argument. Since y=-b/(a^2+b^2), the imaginary parts of all I_j have the same sign as y (zero allowed). If b=0 then q>0 and every Poisson factor is positive. These bounds include a=0; finite support avoids any convergence issue.

For the complementary real-part estimate represent the monotone density as a positive mixture of indicators of initial intervals [0,B], with total mixing mass c (its negative Stieltjes differential). Each primitive is q(1-exp(-pB)). Its real part is at least -|y|: in its real part the contribution x[1-exp(-aB)cos(bB)] is nonnegative, and the remaining term has magnitude at most |y|. Therefore Re I_j>=-c|y| for every path and every j.

## Common sector with width strictly below pi

For k>=2 and |y|<=pi/2, each factor 1+I_j/k has positive real part. Its argument has the sign of y and absolute value at most arctan(2c|y|/(k-c|y|)). The sum of the k-1 same-sign arguments has absolute value at most

    W=(k-1) arctan(2 c |y|/(k-c |y|)) < 2 |y| <= pi

when y is nonzero. Indeed (k-1)c/(k-c|y|)<=1 follows from |y|<=2 and c=(k-1)/k. The strict arctangent inequality gives the necessary strictness even at |y|=pi/2. All path products lie in the same interval of arguments of width W, independent of the spacings. Rotating by its midpoint puts each nonzero product in the open right half-plane.

The finite product is integrable: the established Poisson identity holds at Re(1/t)>0, or directly on this shifted domain |I_j|<=T_j because a>=0 and r_s>=0, so the product is bounded by a finite polynomial in exponential spacings. Its rotated expectation has strictly positive real part. This proves the assertion without any compact-limit transfer.
