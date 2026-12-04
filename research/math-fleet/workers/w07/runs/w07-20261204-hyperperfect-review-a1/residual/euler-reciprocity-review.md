# Independent review of the Euler reciprocity and exponent-nine argument

Reviewed the complete `general-proof/euler-reciprocity.md` at SHA-256 `e5babf33ec8df7d68a786667aabba0f4bb17b45b505f9962d4a090f991c6d512`, confirmed by its author as the current manuscript. The assumptions about the Euler prime and coprimality follow from the preliminaries in `general-proof/structural-results.md`.

**Verdict.** Both Jacobi-symbol formulas and both tables follow under the stated hypotheses. In particular, for $k=3$, every Euler exponent $f\equiv9$ or $13\pmod{16}$ is impossible for every support size. This excludes $f=9$ at $k=3$, including both residual orders $p^4q^9r^2$. The argument does not exclude those orders at $k=5,7,\ldots$, or $f=1,5$ at index three. I found no logical issue affecting the result.

## Moduli and signs

For a genuine solution each prime dividing $n$ exceeds $k$. Thus $\gcd(n,k-1)=\gcd(n,\sigma(n))=1$. Writing $S=\sigma(m^2)$, its odd factors are coprime to $k+1$ by $\sigma(n)\equiv 2\pmod{k+1}$, and to $k-1$ by $\sigma(n)\equiv 2n\pmod{k-1}$. Since $q\equiv1\pmod4$ and is a square modulo $k$, we have $(k/q)=(q/k)=1$. Reducing the equation modulo $q$ yields $kS\equiv k-1$, so $(S/q)=((k-1)/q)$. Reducing modulo $S$ and multiplying by $k+1$ gives $[(k+1)m]^2q^f\equiv1-k^2$. The exponent $f$ is odd and all terms are units. Reciprocity therefore gives $((1-k^2)/S)=(q/S)=(S/q)$.

For formula (2), $TS=\sigma(n)/2$ equals $n$ modulo the odd part $A$ of $k-1$ and $1$ modulo the odd part $B$ of $k+1$. Division by 2 is legitimate in these odd moduli. Swapping $(A/S)$ and $(B/S)$ introduces the exponent $\epsilon(A)+\epsilon(B)$ on $(-1/S)$, in addition to the single factor from $1-k^2<0$. The factor $(q/A)$ cancels by $q\equiv1\bmod4$. Finally, for $t=(n-1)/k\equiv0\bmod4$, $TS=1+(k+1)t/2$. For $v_2(k+1)\ge2$ this is 1 modulo eight; when $v_2(k+1)=1$ it is $1+kt=n\equiv q\bmod8$. An odd $T$ is its own inverse modulo eight. These checks yield exactly the printed formula.

## Prime-wise argument and the exclusion

For each odd prime $s\mid T$, $q^{f+1}=1\bmod s$, and multiplying the original equation by $q$ gives $(k+1)m^2\equiv-(k-1)q\bmod s$. For $h=(f+1)/2$ odd, $s\mid U_h$ forces the order of $q$ to divide $h$, hence $q$ is a square. For $s\mid V_h$ the same reasoning applies to $-q$. At $k=3$ this requires $(-2/s)=1$ in the first case and $(2/s)=1$ in the second. All the symbols are nonzero by the preceding coprimalities.

The residues $1,3\bmod8$ allowed for primes in $U_h$, and $1,7\bmod8$ allowed in $V_h$, each form a multiplicative subgroup. As $(q+1)/2=V_1\mid V_h$, it follows that $q\equiv1,13\bmod16$. Also $n\equiv1\bmod3$ implies $q\equiv1\bmod3$, since the other factor in $n=q^fm^2$ is a unit square and $f$ is odd. Together these yield $q\equiv1,13\bmod48$.

For each $d\mid h$, both geometric divisibilities $U_d\mid U_h$ and $V_d\mid V_h$ hold since $h/d$ is odd. For $q\equiv1\bmod8$ we have $U_d\equiv d$, so every such $d$ is $1$ or $3\bmod8$. For $q\equiv5\bmod8$, pairing terms gives $U_d\equiv 3d-2$, forcing $d\equiv1,7\bmod8$. Pairing the alternating terms independently gives $V_d/V_1\equiv3-2d\bmod8$; this is 1 or 5 for odd $d$, and only 1 is admissible. Thus $d\equiv1\bmod4$, and the two restrictions together give $d\equiv1\bmod8$. Taking $d=h$ already gives $f=2h-1\equiv1,5\bmod16$ for the first prime class and $f\equiv1\bmod16$ for the second.

I also evaluated the first table directly: its four rows $f=1,5,9,13\bmod16$ respectively retain $q=\{1,13\},\{1,13\},\{25,37\},\{25,37\}\bmod48$. For the illustrative surviving pair $q=577$, $f=5$, I checked both products and the primality of their listed factors by trial division. The factors of $333507$ have residues $3,3,3\bmod8$; those of $96050017$, with multiplicity, have residues $7,1,1,7,1\bmod8$. The example demonstrates the scope of that local test and supplies no solution of the original equation.
