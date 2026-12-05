# A finite decision for every strip of binary cubic gaps

Fix $g\ge2$. For the two families
$$
 d=1+(2^g+1)2^x \quad(x\ge1),\qquad
 d=2^g+1+2^x \quad(x>g),
$$
there is an explicit finite procedure deciding whether all the exponents in that family have binary ground three-pair components. The first family fixes the gap between the two highest bits; the second fixes the gap between the two lowest bits. We give a full positive decision in both orientations at $g=3$. Together with the [gap-one](ADJACENT-FIXED-CUBICS.md) and [gap-two](GAP-TWO-FIXED-CUBICS.md) calculations, every fixed binary cubic with some gap at most three has a six-input derivative over every sufficiently large binary field except the Kasami exponent $13$. The familiar explicit sufficient field bound is $\sqrt{2^m}\ge 2(d-3)^2(d-5)+9$.

## Reducing the two infinite families to smooth neighbors

For each $g\ge2$, both seeds $2^g+3$ and $2^{g+1}+3$ have binary three-pair components by the adjacent-bit theorem. Choose $S$ to contain two, the prime factors of $g(g-1)(g+1)$ and all primes up through the quantified ground thresholds of both seeds. Individual small primes can be removed after finding six explicit ordinary inputs in both seed fibres. Only finitely many primes need testing. Simplicity on the target in every odd degree follows from the absence of nonidentity $(1+2^j)$th roots of unity there.

Let $p\notin S$ be a prime dividing $x-1$ or $x+1$. Thus $x=1$ or $-1$ modulo $p$. In the first family the ground exponent over the degree-$p$ test field is $2^{g+1}+3$ or its square-Frobenius counterpart $2^g+3$, in the latter case because $2d\equiv 2+(2^g+1)$. In the second family the two seeds are reversed. The ground splitting constant degree divides $2\operatorname{lcm}(x,g)$ in the first family and $2\operatorname{lcm}(g,x-g)$ in the second. Our exclusions from $S$ ensure $p$ does not divide this constant degree. Thus a binary selected triple descends. For each orientation the only possible indices $x\ge2$ remaining have both $x-1$ and $x+1$ supported on $S$. The upper-gap endpoint $x=1$ is itself a seed.

## Elementary exhaustive Pell bound

For $x>1$ the quantity $x^2-1$ lies strictly between successive squares. Write it as $D y^2$ with $D>1$ squarefree. If $x-1$ and $x+1$ are $S$-smooth, $D$ is the product of a nonempty subset of $S$ and $y$ is $S$-smooth. It remains to enumerate $S$-smooth $y$ on the ordinary Pell equation $x^2-Dy^2=1$ for finitely many $D$.

Let $X_1+Y_1\sqrt D$ be the smallest positive Pell solution, and write $X_n+Y_n\sqrt D=(X_1+Y_1\sqrt D)^n$. Every positive integral solution has this form. Indeed division by an appropriate power of the least positive unit reduces any solution to a positive unit of norm one in $[1,X_1+Y_1\sqrt D)$, which must equal one. The least solution is computable by the continued fraction of $\sqrt D$ or by an increasing search in $x$.

For a prime $p\in S$, let $h_p$ be the least positive $n$ with $p\mid Y_n$. Reduction to the finite norm-one units of $\mathbb F_p[\sqrt D]$ shows that $h_p$ exists and that $p\mid Y_n$ exactly when $h_p\mid n$: a zero $\sqrt D$ coefficient means membership in the scalar subgroup. This also works at primes dividing $2D$. When $p\mid Y_t$, the scalar $X_t$ is a $p$-adic unit. For a prime $b\ne p$, the binomial expansion of $(X_t+Y_t\sqrt D)^b$ gives $v_p(Y_{bt})=v_p(Y_t)$. For odd $p$ the same expansion at $b=p$ gives $v_p(Y_{pt})=v_p(Y_t)+1$, because every higher term has strictly larger valuation. For $p=2$ use $Y_{2t}=2X_tY_t$. Consequently
$$
  v_p(Y_n)=v_p(Y_{h_p})+v_p(n/h_p)\qquad (h_p\mid n).
$$
If $Y_n$ is $S$-smooth, this implies
$$
  Y_n\le C n,\qquad C=\prod_{p\in S}p^{v_p(Y_{h_p})}.
$$
The sequence $Y_n$ at least doubles at each step. Once $Y_n>Cn$, all later indices fail as well. This supplies a finite elementary cutoff for every $D$ using only the fundamental solution and computations modulo the primes in $S$.

For each resulting index $x$, the [one-field test](../ONE-FIELD-TEST.md) in a sufficiently large field degree coprime to the full constant-degree bound decides whether the particular exponent has a binary admissible triple. Its converse uses ordinary simple points on an admissible component; such points exist away from finitely many branch places. This provides an effective finite procedure for the entire fixed gap, with no general efficiency assertion.

## Complete calculation at gap three

For $g=3$ the seeds are 11 and 19. The table supplies six simple physical inputs for each in degrees $11,13,17,19,23$ and the explicit bound covers primes $p\ge29$. Hence $S=\{2,3,5,7\}$ suffices. There are 15 squarefree radicands $D$. The preceding cutoff is reached by $n=8$ in every row. The resulting 29 indices are
$$
 2,3,4,5,6,7,8,9,11,13,15,17,19,26,29,31,41,49,55,71,
 97,99,127,161,244,251,449,4801,8749 .
$$
The audit includes the first solution, ranks, valuation bounds and stopping index for every radicand. With $x=1$ added on the upper side and $x\le3$ removed on the lower side, all 57 required rows have explicit six-input witnesses in a prime test degree coprime to the corresponding constant-degree bound. The largest index 8749 illustrates why a scan to a chosen small bit-position cutoff would not suffice.

In the finite records the column called the reduced exponent is the positive representative modulo $2^p-1$ computed from the original exponent and the index modulo $p$. The verifier checks every original power equality through this congruence, the six distinct inputs, the nonzero formal derivative, the required prime-field degree and full coverage of the Pell candidates. The Hasse threshold concerns the original fixed exponent, which may be much larger than its representative in the finite witness field.
