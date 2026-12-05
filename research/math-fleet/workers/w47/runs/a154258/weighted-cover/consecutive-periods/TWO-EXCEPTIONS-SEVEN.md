# The seventh primary digit of two exceptional orders is either shared once or absent

In a finite full-progression cover with exactly two exceptional prime characteristics, the normalized Fibonacci period of either characteristic is divisible by 7 **if and only if** both normalized periods have 7-adic valuation exactly one. Hence both normalized periods divide \(2^{14}3^9 5^4 7\), and their 7-adic parts agree.

On every fixed admissible mod-six even-index phase, the complete regular seven-primary tower, containing the normalized periods \(7^j,2\cdot7^j\), leaves at least
\[
  1661272748429834579663/2^{72}>0.351788>16/49
\]
of its index-pair coordinate. If just one exception has a seven-primary digit, avoid the other first and then choose the seven-primary digits last; a forbidden class costs at most \(2/7\). If both have a seven-primary digit but at least one exponent is two or more, their combined hit probability is at most \(2/7+2/49=16/49\). Both conclusions contradict coverage.

The new integer lower bound has two independently reproducible changes to the earlier complete seven-primary receipt. In the third layer \(Q=343\), known characteristics and newly verified divisors of the primitive integers are charged from all 36 finite phase grids using exact modular Fibonacci values and the rigorous pair-of-integer-bins bound. Every additional factor has to divide the supplied primitive residual; any uncertified piece is charged conservatively according to the recorded lower bound on its prime factors. The new third-layer witnesses include 19 nontrivial Pocklington nodes.

For \(4\le j\le12\), \(Q=7^j\), test every possible prime up to \(B=2^{18}Q\). The four supported true orders are \(2Q,4Q,6Q,12Q\). For \(D=2Q,6Q\), only the split progression \(p=1\bmod D\) is possible. For the two other orders test that progression and \(p=D/2-1\bmod D\); the split case has \(p\bmod5\in\{1,4\}\). Sieve ordinary prime divisors through 400, then test the exact Fibonacci state return at \(D\) for each surviving integer. Extra composite candidates are harmless upper charges.

Above \(B\) the union of the four supports has at most
\[
 \left\lfloor\frac{20+21(Q-Q/7)}{5\lfloor\log_2 B\rfloor}\right\rfloor
\]
distinct exact characteristics. Indeed the four initial supports \(L_Q,F_Q,L_Q^2+3,L_Q^2+1\) also contain their corresponding supports at \(Q/7\) as divisors, and no exact-order characteristic of the current level can occur in those earlier supports. The two square-polynomial divisibilities follow by writing them in terms of \(\Phi_3(X),\Phi_6(X)\) at \(X=\phi^{2Q/7}\), since 7 is relatively prime to 6; integer Lucas and Fibonacci multiple-angle identities give the other two. The product of the resulting primitive ratios is less than \(16\phi^{6(Q-Q/7)}\) by Binet, whence the count using \(\phi^{10}<128\). These are the bounds in DOUBLED-PRIME-POWER-TOWERS.md with 7 in place of 5. The per-prime geometric bound and all unchanged infinite tail layers retain their earlier values.

Run `node two-exceptions-seven.mjs five-seven-mixed-primitive-parts.json doubled-prime-power-towers.json`; their immutable input blobs are respectively `4be5020c4dd8fabde4f7af2702ebcec6d7fd8097` and `9ee1be3627e68a60365c7a1517138b02acf87040`. All candidate enumerations, exact return tests, quotas and rounded survival totals are included in the JSON transcript. The low-factor hints were located in the World Integer Factorization Center's Fibonacci and Lucas tables and checked against the actual residuals.

- https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/f1000.txt
- https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/l1000.txt
- https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/fibonacci.txt
- https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/lucas.txt
