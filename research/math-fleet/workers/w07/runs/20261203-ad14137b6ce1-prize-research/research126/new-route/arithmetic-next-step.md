# Arithmetic specialization for Erdős 126

The unrestricted little-o claim remains open. No family examined here satisfies the averaged specialization criterion. There is a sharper criterion at the single integer 1 and a finite compatibility question for Gaussian multinomial coefficients. The latter is an unproved sufficient lemma, with an explicit linear-size example and a strict obstruction to extrapolating it.

## A bound at the identity

Let distinct integer polynomials \(F_i\) have distinct positive values at 1. Factor all restricted sums primitively in \(\mathbb Z[T]\), and let \(c\) count the primes in their scalar contents. Among their distinct cyclotomic factors define
\[
E=\{p:\ p\text{ prime and some }\Phi_{p^a}\text{ occurs},\ a\ge1\}.
\]
Let \(Q\) be the product of the remaining distinct primitive noncyclotomic factors, taken once each. Put \(b=\log|Q(1)|\), with empty product 1. Then
\[
 |P(\{F_i(1)\})|\le c+|E|+O\!\left(\frac{b}{\log(2+b)}\right).
\]
Indeed no pair sum vanishes at 1, so \(\Phi_1\) cannot occur. The factorization of \((T^m-1)/(T-1)\) gives \(\Phi_m(1)=p\) for \(m=p^a\) and 1 for every other \(m>1\), by induction on \(m\). If \(Q(1)\) has \(k\) distinct prime divisors then \(|Q(1)|\ge(k+1)!\), which gives the last term. Thus \(c+|E|=o(n/\log n)\) and \(b=o(n)\) suffice. To see the last implication directly, split at \(b=\sqrt n\). The degree or coefficient height of \(Q\) can be enormous. Actual distinctness at 1 and the product over *all* remaining primitive factors are essential.

## A finite family with a measurable gap

Write \([j]_q=(q^j-1)/(q-1)\), \([d]_q!=\prod_{j=1}^d[j]_q\). For each partition \(\lambda\) of an integer \(d\le D\), let
\[
 M_\lambda(q)=[d]_q!\big/\prod_{a\in\lambda}[a]_q!,\qquad
 h_\lambda=\deg M_\lambda.
\]
These are the usual Gaussian multinomial polynomials, with nonnegative integer coefficients and both endpoint coefficients 1. This follows by factoring into Gaussian binomials and applying the Gaussian Pascal recurrence. They are reciprocal. Set \(K=\binom D2\) and center the polynomials as \(F_\lambda(T)=T^{K-h_\lambda}M_\lambda(T^2)\); every \(h_\lambda\le K\). At 1 the output is the positive integer \(d!/\prod_{a\in\lambda}a!\).

Fix an absolute \(C\ge2\). Form a finite graph on these partitions. Join two if their **ordinary multinomials are distinct** and their polynomial sum is a monomial times a product of \(\Phi_m(T)\) with \(2\le m\le CD\), with scalar exactly 1. This is an explicit factorization test over \(\mathbb Z[T]\) independent of arithmetic smoothness tests.

**Unproved sufficient lemma.** For every large dyadic \(D\), this graph has a clique of size \(N_D\), where \(N_D/D\to\infty\). This would settle the exact little-o root. At the identity every supporting prime is \(\le CD\), hence the count is at most \(\pi(CD)\). To cover *all* cardinalities, for each large \(n\) and any fixed \(L\), choose a dyadic \(D\in[n/(2L),n/L]\). Eventually \(N_D\ge2LD\ge n\). Taking an \(n\)-element subset and then letting \(L\to\infty\) gives \(f(n)=o(n/\log n)\). This argument needs no upper bound on successive clique sizes. One can allow bad factors under the preceding residual bound, provided the bounds hold at the selected cardinalities after pruning.

The polynomial condition is strictly stronger than numerical smoothness in this same catalogue, even after allowing all labels for repeated values. For \(D=4,C=2\), the values 1 and 6 sum to the permissible prime 7. Every label for 1 gives \(T^6\); the two labels for 6 are \((1,1,1)\) and \((2,2)\). After removing powers of \(T\), the corresponding sum polynomials are \(T^6+2T^4+T^3+2T^2+1\) and \(T^8+T^6+3T^4+T^2+1\). Both take value 7 at 1. Either allowable cyclotomic product would therefore contain \(\Phi_7\). The first degree-six polynomial differs from \(\Phi_7\). At a primitive seventh root the second equals the value of \(T^6+3T^4+T^2+T+1\), which also differs from \(\Phi_7\) in degree six. Neither pair passes the stronger test.

Three quantitative facts delimit this proposal.

1. There is an exact clique of size \(D\). Take the one-row Gaussian binomials \([i]_q\), \(1\le i\le D\), using the partition \((i-1,1)\) for \(i\ge2\) and \((1)\) for \(i=1\). For \(i>j\) the centered sum is
   \[
    T^{K-(i-1)}\frac{(T^{i+j}-1)(T^{i-j}+1)}{T^2-1}.
   \]
   The quotient is a polynomial with positive value at 1, and its cyclotomic indices are at most \(2D\). The resulting integers are precisely \(1,\ldots,D\), so this example reaches the interval scale only. The polynomials themselves are linearly independent by their different lowest exponents. In particular large polynomial affine dimension alone is insufficient.
2. There are far more than \(D\) distinct candidate values. Let \(p\) run over primes up to \(\lfloor\sqrt D\rfloor\). For each subset choose one part of each selected prime size and fill the rest of a partition of \(D\) with ones. The sum of all selected parts is at most \(D\). The resulting integers \(D!/\prod_{p\text{ selected}}p!\) are all different: at the largest prime where two subsets differ, the smaller factorials are units modulo this prime. In fact the \(p!\) are multiplicatively independent by the same descending valuation argument, so for this full Boolean subfamily the multiplicative doubling ratio is exactly \((3/2)^{\pi(\sqrt D)}\). There are \(2^{\pi(\sqrt D)}\) candidates. This count says nothing about the edges between them or the doubling of any chosen clique.
3. In a clique with scalar exactly 1, all \(h_\lambda\) must be distinct. Equal \(h\) gives a sum whose leading coefficient is 2; the proposed certificate has leading coefficient 1. Thus \(N_D\le K+1\). This rules out an argument that merely uses the full potential radical-degree bound and counts candidates. The cyclotomic pool has \(R\le1+\sum_{m\le CD}\varphi(m)=O_C(D^2)\) distinct-root degree and radical coefficient norm \(H\le2^R\), since every nonzero root has modulus 1. Those estimates alone do not give the requested averaged expression \(o(N_D/\log N_D)\), even at fixed \(X\); substantially smaller actual \(R\) would be needed. Evaluation at 1 saves an entire power of the conductor in the controlling count. The window between linear and quadratic clique size is genuine in these *bounds*, and its attainment is unproved.

## A quantitative filter and the finite screen

Set \(a_\lambda=F_\lambda(1)\) and
\[
 B_\lambda=4\left(\sum_{j=1}^d(j^2-1)-
              \sum_{u\in\lambda}\sum_{j=1}^u(j^2-1)\right).
\]
A cyclotomic pair necessarily satisfies \((a_\lambda+a_\mu)/\gcd(a_\lambda,a_\mu)\mid B_\lambda-B_\mu\). Indeed, the centered logarithmic first derivatives agree at \(T=e^t, t=0\), and twelve times the logarithmic second derivative there gives \(B_\lambda\) for each vertex and the integer Jordan totient \(J_2(m)\) for \(\Phi_m(e^t)\). The normalized second derivative of a pair sum therefore gives the integral mass-weighted average of its labels. If any two \(B\) differ, pairs with equal labels can use one common anchor with a different label, forcing **all** primitive pair sums to be \(O(D^6)\). The saved prime-height inequality then bounds \(n=O_C(D)\). A superlinear family must eventually lie wholly in one \(B\)-fiber.

More generally, the symbolic graph has clique size \(n\ll_C D^{4/3}\log(2D)\). Every fixed normalized Taylor coefficient must eventually agree across a hypothetical superlinear clique. Two different multinomial values induce different signed measures on the partition parts. Chebyshev separation of their largest active part, or exact annihilation of the other large parts followed by a power, bounds the first distinguishable order. The proof allows arbitrary edge scalars and cyclotomic indices whenever the numerical support still has size at most \(\pi(CD)\). [Self-contained proof and precise hypotheses](cyclotomic-moment-bound.md)

The experiments agent's weaker graph tests only \(2D\)-smoothness of pair sums of the distinct numerical values. Its exact maxima at \(D=12,16,20\) are 15, 19 and 21. At \(D=24\) it found 28 compatible numerical vertices before its search cap, without proving maximality. The three exact maxima give upper bounds for the symbolic graph; the D=24 witness gives no lower bound for the symbolic graph. The next relevant test is exact cyclotomic compatibility restricted to one \(B\)-fiber, preserving all partition labels for any repeated value. Neither numerical screening nor catalogue size has established any superlinear family. [Finite computation receipts](../experiments/multinomial-results.jsonl)

The frequently suggested coth specialization produces inverse exponent labels after clearing the pole at 1. With consecutive indices it reduces to reciprocals of an interval. The multinomial graph tests identities of a different family and retains ordinary multinomial values at specialization.

The exact target is the Erdős 126 little-o variant. The independent sponsor denominates its offer in α tokens; displayed dollars are a conversion estimate. The historical $250 attaches to the solved main question. No solution or award follows from this note. [Exact stated variant](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/126.lean) · [Sponsor process](https://conjectures.io/how-it-works)
