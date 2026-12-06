# Finite path prefixes and the raw scaling norm

For delta_d=f(d)-d, let P_d=sum_{k≤d}delta_k. The P_d are nonnegative, their sum is L/2, and max P_d≤.656 L^(2/3) as in the preceding displacement proofs. Set P_0=P_{n-1}=0. Fix a site i numbered from zero, and use H=diag(a/n), e=a_0=a_{n-1}. In the raw row-sum perturbation r_i-1, Abel summation on each side of i gives the exact identity

    n²(r_i-1)=a_i e(P_i+P_{n-1-i})+sum_d P_d v_d(i).

Here v_d(i)=a_i[(a_{i-d}-a_{i-d-1})1_{i>d}+(a_{i+d}-a_{i+d+1})1_{i+d+1<n}]. Only surviving sides enter. Using the actual, reflected scale profile before taking absolute values yields bounds

    sqrt(n) max_d ||v_d||₂/2 ≤ 5.350,
    -2.940 ≤ n v_d(i)/2 ≤ 10.000.

The finite validator checks each distance and row. Products of the calibrated natural trial are corrected in either direction by at most (1.000001²−1) times the squared maximum trial. There are at most four products in a smooth two-sided increment. Tables are rounded out to integer billionths before summing squares. The trial is used only through these verified enclosures.

Consequently all raw rows satisfy

    1−2.940 q/n ≤ r_i ≤ 1+10 q/n+2m e (.656)(q/n)^(2/3).

The Euclidean norm of the smooth sum divided by n² is at most 5.350 q/sqrt(n) by the triangle inequality and sum P_d=L/2. For the endpoint term use sum P_d²≤.328 L^(5/3), and the triangle inequality for a sequence and its reversal. Together,

    ||r−1||₂ ≤ 5.350 q/sqrt(n) + 2m e sqrt(.328 q (q/n)^(2/3)).

In both the static and continued reflection-even resolvent use the smaller of this and the earlier signed row-mass bound. The comparisons use the actual q upper endpoint and the smallest n. All uses of the older analytic raw overlap keep its existing adverse term mGq/n. The improved raw endpoint interval enters the scaling equations directly.
