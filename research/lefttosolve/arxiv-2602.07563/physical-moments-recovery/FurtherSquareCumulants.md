# Exact all-order cumulant bounds on further perfect-matching squares

For each perfect-matching square listed in the [Python replay](evidence/square-all-orders.txt) or the [C++/GMP replay](evidence/square-all-orders-gmp.txt), every positive integer order satisfies
$$
 \frac{(p-1)!}{k^{p-1}}\ \le\ \kappa_p(C_{k,k,k})\ \le\
 \frac{2(p-1)!}{k^{p-1}}.
$$
This proves the two numerical bounds directly following Wästlund’s Conjecture 10 for these individual squares, simultaneously over infinitely many orders. The earlier [exact origin-disk results on squares of ranks 3 through 20](https://github.com/tharunekam/math-work/blob/a00fe06841c40cc826f974d8b40b4fc6578be442/research/lefttosolve/arxiv-2602.07563/FINITE_SQUARE_ORIGIN.md) already isolated each simple nearest positive numerator zero and enclosed it strictly outside the unit disk. The earlier [square Schur checks](../integer-schur-squares-lean-receipt.json) and [all-rank physical recurrence](../h1-preflight/REPRODUCE_H1.md) establish the method and transform identification. The present replay uses checked larger-than-unit disks to establish additional finite power-sum inequalities and a proved infinite-order tail. The two forward implementations use Python or GMP integers and rational numbers.

## Recurrence and power sums

In Wästlund’s recurrence (41) set $m=n=k$ and $t=ku$. Computing the entries as Taylor polynomials to the numerator degree $d=k(k-1)/2$ gives the first $d+1$ coefficients of the physical transform. Multiply the terminal entry by the known denominator factors, whose reciprocals in the $u$ coordinate are $\alpha_{ij}=k(i-j)/[(k-j)i]$ for $0\le j<i\le k$. Proposition 9 supplies the bound $d$ on the numerator degree. The checker also computes and tests the next two cancelled coefficients. This reconstructs the entire polynomial $P(u)$ with $P(0)=1$.

For a rational $R>1$, let $v_0,\ldots,v_d$ be integer coefficients proportional to $P(Ru)$. At each step the checker verifies $|v_d|<|v_0|$, replaces the current polynomial $V$ by $v_0V-v_d u^dV(1/u)$, and divides by the gcd of its coefficients. Each such reduction decreases the degree. To prove soundness, suppose the reduced polynomial is nonzero on the closed unit disk. A boundary zero of $V$ would also be a boundary zero of its reversal because the coefficients are real. Thus $V$ is nonzero on the unit circle. There the reversal and $V$ have equal modulus, so Rouché’s theorem gives the same interior zero count for $v_0V$ and the reduced polynomial. Induction from the nonzero constant proves that the original numerator is zero-free on $|u|\le R$.

Let $\beta_1,\ldots,\beta_d$ be its reciprocal zeros in the normalized coordinate and let $H_p=k^p\kappa_p/(p-1)!$. The logarithmic factorization gives $H_p=\sum\alpha_{ij}^p-\sum_{\ell}\beta_\ell^p$, with multiplicity throughout. There are $2k-1$ copies of $\alpha=1$, coming from $i=k$ and $j=0$. The other reciprocals lie in $(0,1)$ by $(k-j)i-k(i-j)=j(k-i)>0$. Write $q$ for their maximum or zero when the remaining list is empty. For all $p$,
$$
 |H_p-(2k-1)|\le \#\{\alpha<1\}\,q^p+d R^{-p}.
$$
Once this rational upper bound falls strictly below 1, all later orders lie strictly between $2k-2$ and $2k$. For the preceding orders the checker computes the numerator power sums by Newton’s identities. A single integer scale $B$ makes all $B\alpha$ and all scaled coefficients $B^i[u^i]P$ integral. It verifies $k B^p\le B^p H_p\le2k B^p$ entirely by exact integer comparisons. The printed tail cutoff and finite-order count separate these two parts of the argument.

The [Python checker](check_square_all_orders.py) and the [C++/GMP checker](check_square_all_orders.cpp) use different common-scale and search implementations. Compile the latter with `c++ -std=c++17 -O2 check_square_all_orders.cpp -lgmpxx -lgmp -o square-check` and pass the desired positive square ranks from 2 onward. The original bounds appear in [Wästlund, §4.2](https://arxiv.org/html/2602.07563v1#S4.SS2).
