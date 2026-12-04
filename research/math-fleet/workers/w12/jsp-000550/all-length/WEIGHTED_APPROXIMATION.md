# C36: sharp obstruction to weighted block-product approximation

Scope: a limitation theorem for a large class of approximation strategies, not a solution of JSP-000550. It applies to fixed integer weights, including negative weights and independently chosen weights in the two blocks. It neither bounds the height of primitive collisions nor excludes nonlinear sums of block products or weights that vary with the unknown height.

## General weighted approximation theorem

Suppose two disjoint blocks of length k>=3 have equal LCM and product ratio r=b/a>1. Fix k,r and assume alpha=r^(1/k) has degree k. Write x=2n+k+1, y=2m+k+1, u_i=2i-k-1 for 1<=i<=k. Put T=log m, lambda=lcm(1,...,k). By C34 and C35 (UNIFORM_IMPRIMITIVE.md and INTEGER_JETS.md) the primitive assumption is automatic beyond the stated uniform threshold, and at T>400 k^6 log(2k) the coprime maximal-prime-power packets W_ij satisfy

    log W_ij = T/k + O_k(sqrt(T log(2k))).

Indeed C35 gives both explicit bounds for log gcd(n+i,m+j), and W_ij <= gcd(n+i,m+j) <= lambda W_ij. Each maximal prime power greater than k has exactly one owner in each block. A prime power not exceeding k is accounted for by lambda. The packets are pairwise coprime.

Take fixed integer vectors w,v of length k with equal sum S. Set

    R = product_j (m+j)^v_j / product_i (n+i)^w_i = p/q (reduced, q>0)
    D(w,v) = (1/k) sum_ij max(w_i-v_j,0)
    C = sum_i |w_i| + sum_j |v_j|.

For a prime with maximal power p0^e>k in the common LCM, let (i,j) be its unique owners. All other entries in either interval have valuation at most floor(log_p0 k). The valuation of R is (v_j-w_i)e plus an error of absolute value at most C floor(log_p0 k). For the primes whose maximal power is <=k the entire valuation has this error bound. Taking negative parts, which is a 1-Lipschitz operation, proves the exact divisibilities

    Q0 = product_ij W_ij^max(w_i-v_j,0),
    q | Q0 lambda^C,       Q0 | q lambda^C.

Thus log q = D(w,v) T + O_{k,w,v}(sqrt(T log(2k))). The error is effective: its absolute value is at most C log lambda plus sum_ij max(w_i-v_j,0) times [41k(k-1)sqrt(T log(2k))+log lambda], using the explicit C35 bounds.

For a weight vector z with sum S define its centered moment

    M_l(z) = sum_i (z_i-S/k) u_i^l.

If z is nonconstant define j(z) as the first positive l with M_l(z) nonzero. Otherwise define j(z)=infinity. The Vandermonde matrix on the distinct offsets is nonsingular, so j(z)<=k-1 for a nonconstant vector (M_0=0). Suppose at least one vector is nonconstant and let j=min(j(w),j(v)). The product equality cancels the uniform weight exactly:

    log R - (S/k) log r
      = sum_i (v_i-S/k) log(1+u_i/y)
        - sum_i (w_i-S/k) log(1+u_i/x).

All terms before order j vanish. From the leading products y/x -> alpha and y/x=alpha+O_k(1/x) (also the elementary extreme-factor bounds in C35), Taylor expansion gives

    log R - log(alpha^S)
      = (-1)^(j+1) (alpha^(-j) M_j(v)-M_j(w)) / (j x^j)
        + O_{k,r,w,v}(x^(-j-1)).

The leading coefficient cannot vanish: alpha^j is irrational for 1<=j<k, since otherwise alpha would satisfy a rational polynomial of degree j. The moments are rational and at least one is nonzero. Since x and m are comparable for fixed k,r, this proves

    log |R-alpha^S| = -j T + O_{k,r,w,v}(1).

All expansions here are of positive real factors; their remainders follow from the convergent log series for x,y>2(k-1). The coefficient can be bounded away from zero by rational isolation of alpha. Thus these are effective asymptotic inequalities for each fixed pair of weights, not an assumption that an unbounded collision sequence exists.

D>0 except when both vectors are equal constant vectors (in which case R=r^constant exactly). Consequently the limiting approximation exponent along any hypothetical unbounded collision sequence is exactly

    E(w,v) = j/D(w,v).

## Cross-weight inequality

For equal sums, D(w,v)=(1/(2k)) sum_ij |w_i-v_j|. For integer threshold t, set A_t=#{i:w_i>t}, B_t=#{i:v_i>t}. The identity |a-b|=sum_t |1_{a>t}-1_{b>t}| gives

    2k D(w,v) = sum_t [k(A_t+B_t)-2 A_t B_t],
    k D(w,w) = sum_t A_t(k-A_t).

Only thresholds between the minimum and maximum entries contribute. Subtracting the two diagonal formulas shows

    2D(w,v)-D(w,w)-D(v,v) = (1/k) sum_t (A_t-B_t)^2 >= 0.

Hence if both weights are nonconstant the cross-weight exponent is no greater than the maximum of their individual exponents j(w)/D(w,w), j(v)/D(v,v).

## Rational targets cannot beat the integer separation exponent

For primitive alpha, alpha^S is rational iff k divides S. Indeed if alpha^S is rational, Bezout with alpha^k rational makes alpha^g rational for g=gcd(k,S); its degree k forces g=k. In this case subtract the common integer mean S/k from both weight vectors. Denote the centered integer vectors by w',v'. Put H(w')=sum max(w'_i,0)=(1/2)sum|w'_i|, and similarly H(v').

Jensen's inequality for absolute value, averaging each row over v' of mean zero, gives D(w,v)>=H(w'); the same holds for H(v'). For a nonconstant integer vector w', form the two multisets of offsets with multiplicities its positive and negative weights. Each has size H(w'). If j(w)>H(w'), their power sums through degree H(w') would agree, and Newton's identities force the same monic polynomial and multiset, impossible because their supports are disjoint. Thus j(w)<=H(w'), and likewise for v'. It follows that j<=D, including the case where just one vector is constant.

There is a further exact restriction on equality j=D when both weights are nonconstant. Equality forces H(w')=H(v')=j(w)=j(v)=D. Equality in Jensen for each coordinate implies neither vector has a zero coordinate (the other has both signs); each entry of v' lies between the largest negative and smallest positive entries of w', and conversely. Therefore both vectors take exactly the same two values P,-Q, positive integers P,Q. The zero-sum condition gives H=PQ k/(P+Q). If P,Q>=2, then H>=k, contradicting j<=k-1. Swap the signs if necessary so P=1, Q>=1. The minority set has h=k/(Q+1) members. Its normalized moments agree with the whole offset set up to order j-1. The square of the polynomial vanishing on those h offsets has degree 2h, vanishes on the minority and is strictly positive somewhere else, so j<=2h. Since j=Qh, necessarily Q<=2.

If P=Q=1, reduce the integer polynomial sum_i w'_i X^(i-1) modulo 2. It becomes 1+X+...+X^(k-1), which has multiplicity 2^v2(k)-1 at X=1 in characteristic 2. Over the integers its multiplicity is j=k/2 (ordinary powers of the offsets and falling-factorial derivatives give equivalent triangular moment conditions). Reduction cannot decrease that multiplicity, so k/2<=2^v2(k)-1. This requires k to be a power of 2. If {P,Q}={1,2}, reducing modulo 3 gives the same geometric polynomial up to a nonzero scalar, with multiplicity 3^v3(k)-1. Then j=2k/3<=3^v3(k)-1, requiring k to be a power of 3. These are necessary equality patterns, not sufficient for their existence.

Thus at every length, rational-target quotients cannot achieve an exponent strictly greater than one by this fixed monomial strategy. For both vectors nonconstant and k neither a power of 2 nor a power of 3, even the critical equality is excluded. This rules out a particular route to a contradiction by rational separation; it does not rule out collision candidates by a different method.

## Sharp length-seven maximum

For k=7, the offsets are twice (-3,-2,-1,0,1,2,3). Adding a common integer to all entries of a vector leaves its centered moments and diagonal D unchanged. Normalize the minimum to zero. If its range H=max w>=3, the unordered pairs involving one chosen minimum and one chosen maximum contribute exactly (k-1)H to the sum of absolute differences over unordered pairs, before adding the other nonnegative terms. Thus D(w,w)>=6H/7, j(w)<=6, and j(w)/D(w,w)<=7/H<=7/3<14/5.

It remains to examine exactly 3^7-2^7-1=2058 nonconstant normalized vectors in {0,1,2}^7. The supplied exact script checks these using two distinct enumerations: direct Cartesian tuples and nested threshold subsets B contained in A, with w=1_A+1_B. The latter computes the denominator numerator as |A|(7-|A|)+|B|(7-|B|), and computes j by repeated division of the centered integer coefficient polynomial by X-1, independently of the first implementation's moment tests. Both yield the exact maximum 14/5, attained only by

    (0,1,0,0,0,1,0),     (1,0,1,1,1,0,1).

Both have j=4 and D=10/7. These are the indicators of the two offsets +/-2 in ordinary centers and their complement. The first is precisely the C33 shifted-square approximation (y_ordinary^2-4)/(x_ordinary^2-4). The second is its reciprocal multiplied by r. When one vector is constant, S is a multiple of seven and the rational-target theorem bounds E by 1. Otherwise the cross-weight inequality proves E<=14/5. Equality requires both diagonal exponents to attain 14/5 and both moment orders to equal j. The two displayed vectors have sums 2 and 5 modulo seven, respectively, so equal total weights require the same normalized pattern on each side, and the same shift. This proves the exact maximum and its equality classification even for independently chosen earlier and later fixed integer weights.

## What this changes

The 22 primitive length-seven coefficient equations remain open. C33's limiting exponent 14/5 cannot be improved by multiplying, dividing, or taking fixed integer powers of the original seven linear factors in either interval and seeking a finite nonzero algebraic limit with equal total degrees. Rational constants multiplying the quotient do not change its exponent. The all-length rational-target obstruction explains why simply arranging equal low moments to obtain a rational limiting value cannot yield a strict separation contradiction. A new approach must go outside this class, e.g. nonmonomial rational functions, a genuine specialized global Jacobian rank/index calculation, or a stronger effective irrationality estimate for the existing shifted-square approximation. No historical novelty, full original proof or Lean verification is asserted.
