# Fourteen rigorous enclosures at 8,500 decimal places

The seven vectors are the five doubled Abelian logarithms and two primitive real periods from [the real-period proof](REAL_PERIODS.md). The data in periods8500.json encloses each of their fourteen coordinates in a pair of integers divided by $10^{8500}$. The width is strictly below $2^{-28020}$ in every case. The five point logs are rows and the real periods are columns. For a seven-row lattice input append the transpose of the period matrix to the five log rows.

## Integration on rational panels

A rational or Gaussian-rational path panel is parameterized by $t=c+hu$, $-1\le u\le1$. Normalize its square-root polynomial to
$$g(u)=f(c+hu)/f(c)=1+\sum_{j=1}^6 (A_j/D)u^j,$$
using Gaussian integers $A_j$ and a positive integer $D$. Subdivision and a checked choice $R=2^k\ge4$ ensure
$$\sum_j (|\operatorname{Re}A_j|+|\operatorname{Im}A_j|)R^j\le D/2.$$
The analytic branch $g(u)^{-1/2}$ with value one at zero exists on the closed disk of radius $R$, with modulus at most $\sqrt2$. Its series coefficients satisfy $b_0=1$ and
$$b_n=-\frac1{2nD}\sum_{j=1}^{\min(n,6)}(2n-j)A_j b_{n-j}.$$
This follows by equating coefficients in $2g b'+g'b=0$. Cauchy's bound gives $|b_n|\le 2R^{-n}$.

The GMP recurrence truncates the real and imaginary components of $2^B b_n$ to integers at each update. The sum of the absolute real-and-imaginary coefficient bounds in a recurrence row is at most $1/2$, because $(2n-j)/(2n)\le1$. By induction the maximum component error is at most two fixed-point units. For the two integrals on a symmetric panel, accumulate $b_n/(n+1)$ for even $n$ and $b_n/(n+2)$ for odd $n$. The truncation of each additional integer division contributes less than one more unit. Taking $N=\lceil(B+10)/k\rceil$ makes the geometric series tail smaller than one fixed-point unit. Thus the scaled error bound $3N+2$ for each component of either sum is sufficient. Writing $E,O$ for these two sums, the exact integrals are enclosed by $2hE/\sqrt{f(c)}$ and $2h(cE+hO)/\sqrt{f(c)}$. Complex balls multiply the fixed-point intervals by these algebraic scale factors.

Each panel's local square root is $\sqrt{f(c)}\sqrt{g(u)}$. The principal branch of the second factor is analytic on the certified disk. At the shared endpoint of successive panels the verifier intersects the root enclosures and requires a unique matching sign. The real path starts on the positive sheet. Each rectangular loop starts at a real vertex and returns on the same sheet; the closing enclosures are checked. In the upper half-plane each loop encloses just its specified adjacent pair of roots. Its lift is homologous to the corresponding doubled arc up to orientation, as is seen by shrinking the loop onto the arc. The first real coordinate fixes the orientation against the 512-digit Gauss computation.

The four real integrals with rational endpoints use the same rational panels. Substitution $s=1/t$ gives the two tails using the reversed polynomial. For $a=2^{1/5}$, dyadic approximants with successively doubled bit precision divide the last real interval into rational panels. The final omitted interval has length at most $2^{-B-2}$. There $1<t<1.2$ and $f(t)>1$, since $f(a)>4$, $|f'|<1000$ on this compact interval and the endpoints are within $2^{-B-2}$. The error allowance $4\cdot2^{-B}$ covers each doubled integral over the omitted interval.

## Independent checks and replay

The independently sharpened contours use different rectangular vertices, real intermediate endpoints, tail cutoffs and starting dyadic precision. Both calculations use ground rational panel bounds. The earlier 512-digit verification instead uses endpoint-regularized open branch arcs and certified analytic Gauss integration. The widths and overlap with those 512-digit values are checked by integer arithmetic.

The C++ recurrence requires GMP and GMPXX development headers and libraries. The Python driver uses python-flint 0.9.0 with FLINT 3.6.0. The paths below assume the working directory contains these sources. The progress line on stderr reports panel counts and orders; assertion or process failures abort the calculation.

    sha256sum -c HIGH_SHA256SUMS
    g++ -O3 -std=c++17 taylor.cpp -lgmpxx -lgmp -o /tmp/c2-real-taylor
    python3 fast_integrate.py --binary /tmp/c2-real-taylor --digits 8500 --workers 3 > /tmp/c2-real-main.json
    cmp /tmp/c2-real-main.json periods8500.json
    python3 fast_integrate.py --binary /tmp/c2-real-taylor --digits 8500 --workers 3 --cross-check > /tmp/c2-real-cross.json
    cmp /tmp/c2-real-cross.json periods8500.json
    python3 verify_high.py | cmp - high-verification.json
