# The parity of ordinary successors

Let the sum of the unitary divisors of a positive integer $n$ be $2n$. Assume 53 is the unique odd prime whose square divides $n$. Call an odd prime divisor $p\ne53$ of $n$ ordinary. Write $v_r$ for the exponent of $r$.

**Claim.** For every ordinary $p\equiv1\pmod3$,
$$v_2(p+1)+v_{53}(p+1)\equiv1\pmod2.$$
Every prime $q$ dividing $(1+53^{v_{53}(n)})/2$ satisfies $q\equiv1\pmod{12}$ and $v_{53}(q+1)\equiv0\pmod2$.

## The binary component

The unitary divisor sum is the product of $1+s^{v_s(n)}$ over primes $s\mid n$. Two distinct ordinary primes congruent to 2 modulo 3 cannot divide $n$, since each of their successors would contribute a factor 3 to this product, giving $9\mid n$. For the assertion about $p$, its component and the component for 53 are both even, hence $4\mid 2n$ and $a=v_2(n)>0$. Put $B=1+2^a$.

* For odd $a$, the component $B$ already supplies 3. An ordinary prime congruent to 2 modulo 3 in $n$ would supply a second 3.
* For $a\equiv2\pmod4$, the ordinary prime 5 divides $B$.
* For $4\mid a$, $B$ is odd and $B\equiv2\pmod3$, so some prime divisor of $B$ is 2 modulo 3. This prime is different from 53. Indeed a fourth root of $-1$ modulo 53 would have order 8 in a group of order 52. It is an ordinary prime divisor of $n$ because $B\mid2n$.

In either even case, denote the ordinary prime congruent to 2 modulo 3 in $B$ by $r$. Any ordinary prime of that class dividing $p+1$ also divides $n$, hence it would equal $r$. The components of 2 and $p$ would then both supply $r$, contradicting $r^2\nmid n$. Thus the prime divisors of $p+1$ other than 2 and 53 all avoid residue 2 modulo 3. Residue zero is excluded by $p+1\equiv2\pmod3$.

Write $p+1=2^u53^v M$ after removing both full prime powers. Every prime divisor of $M$ is 1 modulo 3, so $M\equiv1\pmod3$. Reduction of the identity gives $-1=(-1)^{u+v}$ modulo 3.

## Every prime of the 53-component

The exponent $e=v_{53}(n)$ is even. Otherwise $54\mid 53^e+1$ would force $9\mid n$. The number $D=(1+53^e)/2$ is odd, coprime to 53, divides $n$, and is 1 modulo 3. It is squarefree and has at most one prime divisor that is 2 modulo 3. If it had one, its product of prime divisors would have residue 2. Therefore every prime $q\mid D$ is 1 modulo 3.

Since $e$ is even, $(53^{e/2})^2\equiv-1\pmod q$. The odd prime $q$ is 1 modulo 4 and thus 1 modulo 12. In particular $v_2(q+1)=1$. The first assertion now implies that the exponent of 53 in $q+1$ is even.

## Verification

The elementary modulo-three and explicit-factor parity theorems have independent Lean kernel receipts. The unitary specialization carries the original unitary-perfect predicate in its Lean statement; its full Mathlib replay is tracked in the shared ledger. The five numerical exclusions have separate explicit successor-path proofs, and their seed congruences have passed a fresh Lean kernel replay. [Elementary kernel receipt](../mod-three/elementary-parity.json) · [Seed receipt](parity-seeds-kernel.json) · [Five paths](README.md) · [General Lean source](UnitarySuccessorParity.lean)
