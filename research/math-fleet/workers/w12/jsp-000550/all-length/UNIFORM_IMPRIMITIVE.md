# Uniform height bound for imprimitive ratios, and full transport at every sufficiently large length

Scope: JSP-000550 / Erdős 677 remains open. This establishes a uniform effective restriction across all lengths, including one-way LCM divisibility. It uses no new fixed-height scan and does not resolve a primitive length-seven coefficient.

## The uniform theorem

Let k>=2, n>=0, m>=n+k. Write P_k(z)=product_{i=1}^k(z+i). Suppose

    P_k(m)/P_k(n) = b/a = (u/v)^e,

where 1<=a<b<=k!, gcd(a,b)=1, u>v>=1 are coprime integers, e>=2 divides k, and d=k/e. Then

    m < (4k)^(6d+2) <= (4k)^(3k+2).                 (1)

This bounds every integral product equality in the indicated ratio class at arbitrary starts. The hypothesis b<=k! is weaker than the necessary condition for one-way LCM divisibility.

Put x=2n+k+1, y=2m+k+1 and F(X)=product_{i=1}^k(X+2i-k-1). Then F(y)/F(x)=(u/v)^e. Since the offsets occur in opposite pairs, F(X)/X^k is strictly increasing on X>k-1. Consequently

    1 < y/x < (b/a)^(1/k) < k

(the last inequality uses b<=k!<k^k for k>=2). Also u^e=b implies u<k^d.

Define the analytic function in |t|<1/(k-1)

    B(t)=product_{i=1}^k (1+(2i-k-1)t)^(d/k)
        = sum_{j>=0} c_j t^j,

using the branches analytic at 0 with value 1. For X>k-1 the positive real e-th root G(X)=F(X)^(1/e) equals X^d B(1/X). The polynomial part H(X)=sum_{j=0}^d c_j X^(d-j) has rational coefficients, and R(X)=G(X)-H(X) tends to zero. We give uniform bounds for both its size and the sign of its derivative; the previous C31 bound used per-case polynomial construction and sign testing.

### A denominator bound and a nonzero coefficient among the first 2d terms

Let S_l=sum_{i=1}^k(2i-k-1)^l. The logarithmic derivative gives

    j c_j = (d/k) sum_{l=1}^j (-1)^(l-1) S_l c_(j-l).

Inductively j! k^j c_j is an integer: after multiplying the displayed recurrence by (j-1)! k^j, the factor multiplying the earlier scaled coefficient is (-1)^(l-1)d S_l [(j-1)!/(j-l)!] k^(l-1), an integer. Thus D=(2d)! k^(2d) clears every denominator through j=2d.

There must be a nonzero coefficient c_j for some d<j<=2d. Otherwise t^d H(1/t) agrees with B(t) through degree 2d. Let r_i=-(2i-k-1) be the k distinct real roots of F, and let z_1,...,z_d be the complex roots of H, counted with multiplicity. The logarithms of the two power series then agree through degree 2d. Comparing their coefficients gives

    sum_{l=1}^d z_l^j = (d/k) sum_{i=1}^k r_i^j,   1<=j<=2d.

The equality also holds for j=0. Hence the two weighted evaluations agree on every polynomial of degree at most 2d. Apply this to H(T)^2. Its sum at the z_l is zero, but (d/k) sum_i H(r_i)^2 is strictly positive: H is real and monic of degree d<k, so it cannot vanish at all the distinct r_i. This contradiction proves the claim. Write j0 for the first such index. Then |c_j0|>=1/D.

### Explicit tail and derivative bounds

For |t|=1/(2k), every |1+(2i-k-1)t|<=3/2. Therefore |B(t)|<=(3/2)^d=C and Cauchy's coefficient bound gives |c_j|<=C(2k)^j for every j. For X>=4k, summing the geometric tail gives

    |R(X)| <= 2C (2k)^(d+1)/X.

The leading derivative term is (d-j0)c_j0 X^(d-j0-1). Divide the upper bound on all later terms by its absolute value and put w=2k/X<=1/2. The resulting ratio is at most

    D C (2k)^j0 sum_{l>=1}(1+l) w^l
      = D C (2k)^j0 w(2-w)/(1-w)^2
      <= 6 D C (2k)^(2d+1)/X.

(The factor (j0+l-d)/(j0-d) is at most 1+l.) In particular, the derivative is strictly of constant nonzero sign for X>6 D C (2k)^(2d+1). Because R tends to zero, R has constant nonzero sign there and |R| is strictly decreasing.

Set the explicit integer

    T=8 D 2^d (2k)^(2d+1).

It exceeds 4k and the derivative threshold. It also exceeds 2 D C (u+v) (2k)^(d+1): use u+v<2k^d, C<=2^d and k^d<(2k)^d. If x>T, then y>x and vG(y)=uG(x) imply

    |vH(y)-uH(x)| <= (u+v) 2 C (2k)^(d+1)/x < 1/D.

The expression is in (1/D) Z, so it vanishes. Subtracting from the exact equality gives vR(y)=uR(x), impossible since u>v and |R(y)|<|R(x)| with R(x) nonzero. Thus x<=T.

Since 2d<=k, D=(2d)! k^(2d)<=k^(4d). Therefore T<=2^(3d+4) k^(6d+1), and m<y/2<kx/2<=2^(3d+3) k^(6d+2)<(4k)^(6d+2). This proves (1).

## Consequence for the original one-way problem at all lengths

Let M(z,k) be the actual interval LCM, and assume M(m,k) divides M(n,k) with m>=n+k. For each p^l the valuation of P_k(z)/M(z,k) contains max(0,N_l(z)-1), where N_l counts the multiples of p^l in the interval. Two intervals of equal length have N_l differing by at most one, exactly equal when p^l divides k; for p^l>k their excesses vanish. The additional factor M(m,k)/M(n,k) has nonpositive valuation. Consequently the numerator b of the reduced product ratio divides lcm(1,...,k)/k, and in particular b<=k!.

Define g=gcd(k, {|v_p(b/a)| : p divides ab}). If g>1 then (1) applies with e=g, d=k/g. If g=1, alpha=(b/a)^(1/k) has degree k: for D0=[Q(alpha):Q], taking norms of alpha^k=b/a gives k | D0*v_p(b/a) for every p, so k|D0 and D0<=k. Thus every one-way divisibility at

    m >= (4k)^(3k+2)

has a primitive ratio and degree exactly k. This is a uniform explicit cutoff independent of coefficient choice.

In particular, log m>100 k^12 implies the above cutoff (for k>=2, (3k+2)log(4k)<=16k^2<100k^12). The previous all-length large-height interpolation theorem [LARGE_HEIGHT.md](../descent/sources/search2/original-large-height/LARGE_HEIGHT.md), stated for one-way LCM divisibility, can now always be applied with degree k. It follows for **every** k>=3, not merely prime lengths or separately assumed primitive coefficients, that any one-way disjoint divisibility at log m>100 k^12 satisfies

    m^(1/(4k-3)) < gcd(n+i,m+j) <= m^(1/(k-3/4))
      for every 1<=i,j<=k.

There are at least k^2 distinct prime bases, one in each cross-grid cell, with a common power greater than k dividing its two terms. Every term in both blocks contains at least k distinct prime bases. The two diagonal families likewise have at least k-|s| distinct prime divisors of (m-n)+s and (m+n+k+1)+s for |s|<k. These are inherited necessary conclusions of the cited interpolation theorem after eliminating its degree restriction, not an independent proof of that theorem.

The new argument gives no obstruction when the ratio is primitive, and the height cap for imprimitive ratios is not by itself an exhaustive enumeration for unbounded k. There is no full original proof, counterexample, new Lean result, or organizer acceptance.

## Reproduction

Run python uniform-power-check.py. The scaled-integer logarithmic derivative recurrence and a separate direct rational binomial convolution agree through order 2d on all 201 divisor pairs 2<=k<=60, d|k, d<=k/2. The script checks denominators, positivity of the root-grid square sum, nonzero omitted coefficients, and exact integer cap comparisons. The observed omitted indices are d+1 or d+2 for these controls; the proof only requires j0<=2d and makes no general claim about the stronger pattern. The finite checks are regression controls, not the proof of the universal assertion.

Source and output SHA-256: 3b0ebb62e7a3e264f8b87042c512cbdfa710ae97d2b1775ac244697f42758bc5 and d301729185d6c942c09bfa342d4c5b523ecbaca59c34eea6a74d0af3f5648226 respectively. No separate reviewer or Lean runtime was available; the two computations are independent implementations by this worker.
