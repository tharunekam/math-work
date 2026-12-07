# The algebraic cells and the sharper rectangular count

The large cutoff in the companion receipt, with its order-product weight bound \(W/Q=23827571579/10^{11}\), implies **2,046,898** distinct large primes for any R2 witness using the elementary survival bound formalized in [Rectangles.lean](Rectangles.lean). An independent Euler-product argument below gives **2,084,088**. In both counts each prime exceeds 100,000 and its two orders have product greater than 4,000,000. Neither assertion bounds the number of primes required by an arbitrary oblique covering.

## Exact algebraic complement

On a square of side divisible by 4 and all odd prime divisors of \(D>0\), the fraction of exponent pairs outside every algebraic cell is exactly
\[
 \left(1-\frac{\boldsymbol{1}_{4\mid D}}{16}\right)
 \prod_{\substack{q\mid D\\q\ {\rm odd\ prime}}}\left(1-\frac1{q^2}\right).
\]
For each prime \(q\) the simultaneous conditions \(k=\ell=0\bmod q\) have fraction \(1/q^2\). Their union is exactly the union over odd common divisors of \(D,k,\ell\) greater than one. The Chinese remainder theorem makes the residue coordinates at different primes and modulo four independent. This applies to the square with \(1\le k\le T\) and \(0\le\ell<T\) used for R2.

The Lean module checks \(u_p\mid a\) for an arbitrary periodic power congruence and checks that \(15/16\) times the finite product exceeds \(3/4\). It evaluates the small prime factors up to 19 exactly, then bounds the tail by an elementary rational induction. Taking the finite product through \(2(10+n)+1\ge D\) suffices. Combining the verified product estimate with the exact counting argument in the preceding paragraph and the companion mass certificate gives the first count.

For another elementary bound, the reciprocal odd-prime product is at most the sum of the reciprocal squares of all positive odd integers, by expansion into nonnegative geometric series. The first two terms are \(1+1/9\). The rest sum to less than \(\sum_{j\ge2}1/(4j(j+1))=1/8\). Thus the surviving fraction exceeds \(135/178\), giving at least **2,080,606** such primes. The Basel sum evaluates the same odd-integer series exactly to \(\pi^2/8\). Using \(\pi<22/7\), the surviving fraction is greater than \(15/(2\pi^2)>735/968\). For each bound \(s\), compute the integer ceiling of \((4000000+1)(s-W/Q)\). This last rational gives the second count above.

The odd-prime product and its \(8/\pi^2\) bound already appear in the [August cover-theory report, Lemma P3](https://github.com/edisonymy/erdos-lean-research/blob/main/research/full_solution_scout/erdos203_cover_theory_max_2026-08-03/REPORT.md). Vahlen–Capelli gives a further interpretation. For \(D\ge2\), the polynomial \(2^k3^\ell X^D+1\) over the rationals is reducible exactly in the algebraic cells of R2. Divide by its leading coefficient and apply the criterion to \(a=-2^{-k}3^{-\ell}\). For an odd prime \(q\mid D\), this rational is a \(q\)-th power exactly when \(q\mid k,\ell\). Its negative sign excludes rational squares. Finally \(a=-4b^4\) for a rational \(b\) exactly when \(k=2\bmod4\) and \(\ell=0\bmod4\). This classification concerns symbolic factorizations. A particular integer value of an irreducible polynomial can still be composite. See [Abbott, Theorem 8.2](https://arxiv.org/pdf/0904.3057).
