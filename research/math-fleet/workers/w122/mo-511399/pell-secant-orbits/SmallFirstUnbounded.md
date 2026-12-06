# All partners for every first input through 10,000

For every \(1\le u\le10,000\) and every positive integer \(v\),
\[
 (1+u^2)(1+v^2)(1+uv)
\]
is not a square. By symmetry this rules out every pair whose smaller member is at most 10,000. There is no height or square-class bound on the larger member. The expression is the necessary seed condition in [the weighted two-constant construction](WeightedConstants.md).

## Every possible square class of the second input

Fix \(u\) and set \(e=\operatorname{sf}(1+u^2)\). Suppose a solution exists, with \(f=\operatorname{sf}(1+v^2)\), \(g=\gcd(e,f)\), and \(D=ef/g^2\). The condition becomes \(1+uv=Dz^2\). Every prime \(p\mid f\) divides \(1+u^2\). This is immediate if \(p\mid e\). Otherwise \(p\mid D\), giving \(uv\equiv-1\bmod p\). Since \(v^2\equiv-1\bmod p\), squaring gives \(u^2\equiv-1\bmod p\). Thus **only squarefree divisors of \(1+u^2\) can be \(f\)**.

For each \(f>1\), the solutions \(v^2-ft^2=-1\) are the positive odd powers of the least negative unit, when one exists, as in [the bounded-kernel argument](BoundedKernels.md). For \(f=1\) there is no positive solution. If the first trace and \(u\) have opposite parity then every trace gives valuation one at 2 in the target product.

For each remaining pair we either reject \(1+uv=Dz^2\) throughout one complete modular trace period, or intersect complete trace periods at several moduli using their common index modulus. A trace certificate refers to an entire infinite sequence of positive \(v\). The largest common index modulus required was 5,040.

## The exceptional local sequence at \(u=1\)

In this case an original solution gives \(w^2=2(v^2+1)(v+1)\). The substitution \(X=2(v+1),Y=2w\) places it on
\[
 E:\quad Y^2=X(X^2-4X+8).
\]
In fact \(E(\mathbb Q)=\{O,(0,0)\}\), which rules out even a positive rational \(v\).

For the ordinary 2-isogeny, the companion curve has parameters \(a'=8,b'=-16\). Write \(\alpha\) for the square class of \(X\), taking value \(b\) at \((0,0)\) and \(1\) at infinity. The standard two-isogeny descent formula gives \(2^{\operatorname{rank}E}=|\alpha(E)|\,|\alpha(E')|/4\). On \(E\) every nonzero abscissa is positive because \(X^2-4X+8=(X-2)^2+4\). Its square class divides 8, and \((0,0)\) supplies the class 2. The image is therefore \(\{1,2\}\). [Two-isogeny descent formula](https://www.imsc.res.in/~anupdixit/rankproblem.pdf#page=2)

On the companion curve the image contains \(-1\) and is contained in \(\{\pm1,\pm2\}\). Class 2 would require coprime integers \(M,H\) satisfying
\[
 N^2=2M^4+8M^2H^2-8H^4.
\]
For odd \(M\) the right side is 2 modulo 4. For even \(M\) and odd \(H\) it is 8 modulo 16. This excludes 2 and hence \(-2\). The rank is zero. At the good primes 3 and 5 direct enumeration gives group orders 2 and 4. Prime-to-residue-characteristic torsion injects at good reduction, so the rational torsion has order two. The only finite abscissa is zero, corresponding to \(v=-1\).

## Complete checks

| Case for a fixed first input and candidate second kernel | Count |
|---|---:|
| No positive solution to the negative Pell equation | 22,216 |
| Opposite trace parities | 20,470 |
| A single modular trace period excludes the pair | 41,834 |
| Simultaneous index congruences exclude the pair | 5,245 |
| The rank-zero case at \(u=1,f=2\) | 1 |
| Total candidate classes | 89,766 |

The [certificate](small-first-unbounded.json) gives the 47,079 congruence rows. The [independent checker](verify-small-first-unbounded.mjs) reconstructs the candidate list from all integer divisors, tests the continued-fraction period, multiplies units in each finite quadratic ring, and verifies the entire index range for each listed row. It also checks the local descent obstruction and both finite-field group orders at \(u=1\). The discovery calculation instead generated traces by their scalar recurrence, enumerated divisors from prime factors, and found a fundamental unit by testing convergent norms.

~~~sh
node verify-small-first-unbounded.mjs
~~~
