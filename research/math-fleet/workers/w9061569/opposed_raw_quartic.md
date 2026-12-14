# Exact finite raw-quartic opposed-reflection obstruction

Continuation of opposed_reflections.md. New partial result for actual regular or irregular C4-free minimum-degree graphs at the nearest two Ramsey bands. No truncation error is used in this finite theorem.

## Statements

For any finite real multiset X, let n=|X|, S_+,S_- unmatched multiplicities under maximum exact distinct-copy pairings for x->-1-x and x->1-x. For real d>=23, set F= sum_X (d-x^2)^2/d. Then

    d F >= (6d-9)n - (5d-17/2)(S_+ + S_-).          (1)

For any actual simple C4-free graph of minimum degree at least integer d>=23, at N=d^2+floor(d/2)+eta (eta=0 or 1), define kappa=N-d^2-d/2, alpha=mean(deg-d), q=max(S_+,S_-)/N for the nonprincipal adjacency spectrum. Set

    H=4d^2(d-1)-N(2d+1) >=0.

Then the exact finite necessary inequality is

    (10d-17)N(q-9/20) >=
       (9/10-kappa)d^2+(5kappa/2-267/40)d+9-27kappa/20+H alpha.   (2)

In particular q>9/20 for every such graph with kappa<=1/2. These include both lower-band orders (both parities) and the upper band when d is odd. The upper band when d is even has kappa=1; (2) remains valid but its correction may be negative. The following parity-sensitive asymptotic lower bounds follow unconditionally, with alpha>=0:

    even d, eta=0: liminf d(q-9/20)>=9/100;
    odd  d, eta=0: liminf d(q-9/20)>=7/50;
    odd  d, eta=1: liminf d(q-9/20)>=1/25;
    even d, eta=1: liminf d(q-9/20)>=-1/100.

These are strict order-1/d corrections on three of the four bands, not forbidden-order theorems.

## Exact raw energy on opposed-reflection paths

Retain |x|>2, so each alternating component is a path with k>=1 consecutive magnitudes a,a+1,...,a+k-1, as proved in opposed_reflections.md. Write t for the mean magnitude, and v,w for the mean centered second and fourth moments. The odd centered moments vanish. Elementary sums give

    v=(k^2-1)/12, w=(k^2-1)(3k^2-7)/240.

The exact centering identity is

    d * F_path / k = (t^2-d+3v)^2 + 4dv+w-9v^2.

Thus

    d F_path >= d*k(k^2-1)/3 - k(k^2-1)(3k^2-2)/60.

For 1<=k<=7 and d>=10 the right side is at least d(6k-10)-(9k-17). At k=2 and k=3 the difference is zero; at k=1 the desired lower bound is negative for d>=10. The remaining four cases follow by direct arithmetic (k=4,5,6,7 have central slacks 6,20,44,80 and additional correction differences 27,118,334,766). The Lean companion verifies all seven small cases by interval_cases.

For k>=8, use f_x=(d-x^2)^2/d=(|x|-sqrt(d))^2(|x|+sqrt(d))^2/d >= (|x|-sqrt(d))^2. Summing gives F_path>=k v >=6k-10 because

    k(k^2-1)-12(6k-10)=(k-8)(k^2+8k-9)+48 >=0.

This implies the same lower bound with the nonnegative (9k-17)/d correction. There are exactly two unmatched incidences per path, so summing yields (1) on the retained multiset.

To restore each deleted root |x|<=2, note that adding one copy changes either unmatched count by at most one (pairing size changes by at most one). The RHS of (1) increases by at most (6d-9)+2(5d-17/2)=16d-26. The raw contribution d f_x=(d-x^2)^2 is at least (d-4)^2 >=16d-26 for d>=23. This proves (1) without deleting any root in the final bound. The distinct-copy convention covers arbitrary real multisets; fixed points +/-1/2 are not eigenvalues of integral adjacency matrices.

## Exact finite graph energy budget

For actual minimum-degree graphs at the two nearest bands, uniqueness of length-two endpoints implies deg(v)(d-1)<=N-1. At d>=23, (N-1)/(d-1)<d+2, so all degrees are d or d+1. In particular mean(deg-d)^2=alpha exactly. The C4-free fourth moment identity and tr(A^2)=N(d+alpha) give

    F_all=N(d+2alpha-1+alpha/d).

The Perron root lambda>=d+alpha. Since alpha>=0,

    (lambda^2-d)^2 >= (d^2-d)^2 + 4d^2(d-1)alpha

by expansion into nonnegative terms. Removing exactly one principal root proves

    d F_nonprincipal <= d(d-1)(N-d(d-1))-H alpha.

H is nonnegative because N<=d^2+d/2+1 and
    4d^2(d-1)-(d^2+d/2+1)(2d+1)
      =(d-4)(2d^2+2d+11/2)+21 >=0.

Use n=N-1 and S_++S_-<=2qN in (1). Rearranging the exact finite inequalities with N=d^2+d/2+kappa yields (2). No limiting spectral distribution, regularity or eigenvalue-factor assumption enters this derivation. The denominator (10d-17)N is positive.

For kappa<=1/2 the polynomial correction is at least its value at kappa=1/2 (difference (1/2-kappa)(d^2-5d/2+27/20)>=0), which equals

    (2/5)d^2 - (217/40)d + 333/40 >0

at d>=23. Thus q>9/20 in the indicated three bands. Divide (2) by (10d-17)N/d and let d tend to infinity along each parity/band choice to obtain the displayed coefficients.

The new finite correction does not imply that such graphs cannot exist, only that they cannot attain the stated exact reflection-matching boundary. The complete graph extraction is mathematical; eight supporting scalar statements are checked separately in OpposedRawQuartic.lean.
