# A restriction at every exponent level

Let $b\equiv1\pmod4$, let $e>0$, and suppose the odd part of $b^e+1$ is squarefree. Then $\gcd(e,(b^e+1)/2)=1$. In particular, if $e=at$ with $t$ odd, then $\gcd(t,(b^a+1)/2)=1$.

Suppose an odd prime $p$ divides both $e$ and $b^e+1$. Write $e=pz$ and set $x=b^z$. Fermat's little theorem gives $p\mid x+1$. Since $p\nmid x$, lifting the exponent gives $v_p(x^p+1)=v_p(x+1)+1\ge2$. This contradicts squarefreeness. For the second conclusion, $b^a+1$ divides $b^{at}+1$ because $t$ is odd. Both plus-one powers have exactly one factor of two.

## Two applications to unitary-perfect numbers

If 53 is the unique repeated odd prime of a unitary-perfect number $n$, put $e=v_{53}(n)$. Every odd prime square dividing $53^e+1$ would divide $n$. The only candidate is 53, and $53\nmid53^e+1$. Thus at level 18 the odd multiplier of $e$ is coprime to the entire 1,501,539-bit odd part of $53^{262144}+1$.

In the two-prime case, put $q=970157363036161$ and $f=v_q(n)$. Suppose $q\mid n$ and any repeated odd prime belongs to $\{53,q\}$. If $4\mid f$, then $53\nmid q^f+1$. Indeed $q^{52}=1\bmod53$, and raising a hypothetical $q^{4z}=-1\bmod53$ to the thirteenth power contradicts this equality. Also $q\nmid q^f+1$. The odd part of $q^f+1$ is therefore squarefree. At the first unresolved secondary level, $f=128t$ with $t$ odd, this gives

$$
\gcd\left(t,\frac{970157363036161^{128}+1}{2}\right)=1.
$$

Every odd multiple of this 1,919-digit seed is excluded. The stronger coprimality statement applies to each individual factor even before the seed has been factored. The class $t=1$ remains open.

## A distinct prime for each divisor

Write $e=2^k t$ with $t$ odd. In the factorization $b^e+1=\prod_{d\mid t}\Phi_{2^{k+1}d}(b)$ each factor exceeds $b-1$, by the usual lower bound for a cyclotomic value at $b>1$. Exactly one factor is even, and it has a single factor of two. For $b\ge5$, every factor therefore contains an odd prime. No odd prime can divide two of the factors, since its square would then divide the total.

If $p$ divides one of these factors and is odd, the coprimality argument gives $p\nmid 2e$. The roots of $\Phi_{2^{k+1}d}$ in characteristic $p$ then have exact order $2^{k+1}d$. For every $d\mid t$ this supplies a different prime $p\equiv1\bmod 2^{k+1}d$. In the two unitary applications above each such prime divides $n$ and occurs there simply. In the unique-53 case all the suppliers also differ from 53. The canonical odd-prime count of @adammcarter is at most $v_2(n)+1$. Including 53 gives $\tau(t)\le v_2(n)$.

## Reproduction

Run the accompanying Python verifier with SymPy. It checks 20,033 common-prime instances and completely factors 102 small squarefree profiles to verify the exact orders and distinctness of the cyclotomic suppliers. It independently generates digests of both large odd seeds. The Lean source encodes the general lifting argument, both squarefreeness applications and the secondary level-seven restriction. Its compilation status is recorded by the pinned research checker.

The arithmetic ingredients are the standard lifting-the-exponent formula, cyclotomic product identity and primitive-root characterization away from the characteristic. The Lean sources use Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. The canonical unitary relations and odd-prime count are in the earlier Erdős 1052 reductions. The second-prime identification and prior level exclusions are recorded in the adjacent SECOND-EXPONENT.md and two-prime supplier ledger.
