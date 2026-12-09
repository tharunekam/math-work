# Compatibility of the two composite starting residues

For the six-term Fibonacci family, write

\[
A(j)=F_{6j+11}+F_{3j+4}^{\,2},\qquad
D(j)=F_{6j+12}.
\]

Let \(T(M)>0\) be the least positive integer such that \(M\mid F_{6T(M)}\). The existing source proves that this condition holds at an integer \(t\) exactly when \(T(M)\mid t\). It also proves

\[
A(j+2T(M))\equiv A(j)\pmod M,\qquad
A(2T(M)-2)\equiv2\pmod M.
\]

The two attainable starting residues are therefore \(2\) and

\[
b(M)=A(3T(M)-2)\pmod M.
\]

The Lean verification for these prerequisite results is pending in native run 48242280092, with source commit 98aa4134564dcde8ae49a9891d7394ae6f88ec56. The argument below develops a consequence of those stated results. The accompanying JavaScript replay checks the consequence independently for every positive modulus through 3000.

## A periodic phase formula

Suppose \(F\) is a function on the natural numbers with \(F(j+2T)=F(j)\), where \(T>0\). If \(j+2=Th\), then

\[
F(j)=
\begin{cases}
F(2T-2),&h\equiv0\pmod2,\\
F(3T-2),&h\equiv1\pmod2.
\end{cases}
\]

For even \(h=2n\), positivity of \(j+2\) gives \(n\ge1\). Thus

\[
j=(2T-2)+2T(n-1),
\]

and repeated periodicity gives the first case.

For odd \(h=2n+1\) with \(n\ge1\),

\[
j=(3T-2)+2T(n-1),
\]

which gives the second case. If \(n=0\), then \(j=T-2\), so \(j+2T=3T-2\). A single use of periodicity gives the same conclusion. This argument includes \(T=1\).

## Reduction from a modulus to a divisor

Suppose \(M\mid N\). Since \(N\mid F_{6T(N)}\), the rank characterization gives \(T(M)\mid T(N)\). Put

\[
k=T(N)/T(M).
\]

At \(j=3T(N)-2\), the phase multiplier for modulus \(M\) is \(3k\). Consequently

\[
b(N)\bmod M=
\begin{cases}
2\bmod M,& k\equiv0\pmod2,\\
b(M),& k\equiv1\pmod2.
\end{cases}
\]

This determines the effect of enlarging a modulus from the parity of the rank quotient.

## Prime-power components

Write \(N=\prod P\), where the factors \(P\) are its maximal prime powers. Divisibility by \(N\) is equivalent to divisibility by every \(P\). The exact zero-rank descriptions therefore give

\[
T(N)=\operatorname{lcm}_{P\mid N}T(P).
\]

For each component, the preceding phase formula specifies \(b(N)\bmod P\). The Chinese remainder theorem determines \(b(N)\bmod N\).

In particular, the two starting residues coincide modulo \(N\) exactly when every component with odd quotient \(T(N)/T(P)\) already has \(b(P)=2\bmod P\). Equivalently, only components whose step ranks have maximal 2-adic valuation can distinguish the two residues.

This criterion permits a modulus with a prime factor at least five to have a single starting residue. For example, \(T(80)=10\), \(T(16)=2\), and \(T(5)=5\). The secondary residue modulo 16 is 2. The quotient for the factor 5 is even, so the secondary residue modulo 5 is also 2. Hence \(b(80)=2\bmod80\).

## Independent finite replay

The replay finds each ordinary Fibonacci zero rank directly from the modular recurrence, forms \(T(M)=r(M)/\gcd(r(M),6)\), and evaluates \(A(3T(M)-2)\) directly modulo \(M\). It then independently factors each modulus, checks the least-common-multiple rank identity, and checks the phase prediction on every prime-power component.

All 3000 moduli and 6846 component comparisons pass. Exactly 519 of these moduli have coinciding starting residues. The replay also checks the following prime-power pattern within this finite range.

- For powers of two, the two residues coincide for every tested power except 8.
- For powers of three, they coincide precisely for 3.
- For powers of primes at least five, the two residues are distinct.

The prime-power pattern in this final list is a finite observation. A general proof of that additional pattern would require the corresponding prime-power rank argument. The divisor-compatibility and Chinese-remainder deductions above use only the stated rank and periodicity results.

Run the saved replay with `node composite-phase-check.cjs`. The separate JSON file contains the complete summary and representative moduli.
