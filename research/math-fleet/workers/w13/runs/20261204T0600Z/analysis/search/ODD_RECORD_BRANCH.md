# Odd indices attaining equality through \(10^{30}\)

Suppose \(n>97,368\) satisfies all Erdős 647 shift inequalities and an odd index \(1\le r<n\) satisfies \(r+\tau(r)=n+2\). Then **\(r>10^{30}\)**. In particular, every good endpoint \(97,368<n\le10^{30}\) has even index at every attainment of this equality. The calculation addresses odd equality indices. A good endpoint may have only even equality indices.

The previously established Lean theorem `necessary_wheel` implies \(360360\mid n\) under these hypotheses. Its exact statement and archived source identity are in [the wheel provenance review](../../runtime/NECESSARY_WHEEL_BRIDGE_REVIEW.md). Since \(n\) is even and \(r\) is odd, \(\tau(r)\) is odd and \(r\) is a square. For each \(q\in\{3,5,11,13\}\), the residue 2 is a quadratic nonresidue modulo \(q\), which the program checks by enumerating residues. If \(q\mid\tau(r)\), the equality \(r=n+2-\tau(r)\) would give \(r\equiv2\pmod q\). Consequently \(\gcd(\tau(r),2145)=1\).

Write \(r=\prod p^e\) with distinct odd primes. Every positive \(e\) is even and \(\gcd(e+1,2145)=1\). In particular \(e=2,4\) are excluded, so \(e\ge6\). For \(r\le10^{30}\), this implies \(p\le100,000\). The checker produces all odd primes up to this bound by Eratosthenes. Its recursion chooses strictly increasing primes and tries every even exponent \(e\ge6\) for which the accumulated product stays within the bound, descending exactly when \(\gcd(e+1,2145)=1\). The root of the recursion contributes \(r=1\). Unique prime factorization gives exact coverage without duplication. The accumulated product of the \(e+1\) is the exact divisor count.

| Distinct prime factors of \(r\) | 0 | 1 | 2 | 3 | 4 | 5 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| Enumerated odd indices | 1 | 9,650 | 20,768 | 12,949 | 2,372 | 84 | 45,824 |
| Derived \(n>97,368\) | 0 | 9,648 | 20,768 | 12,949 | 2,372 | 84 | 45,821 |

For each index the checker computes \(n=r+\tau(r)-2\). Among the 45,821 values above the threshold, the first failed wheel condition is \(8\mid n\) in 23,927 cases, \(9\mid n\) in 21,877 cases, \(5\mid n\) in seven cases and \(7\mid n\) in ten cases, testing in this order. All derived large endpoints are excluded at the wheel step. The three remaining pairs \((r,n)\) are \((1,0)\), \((729,734)\) and \((15625,15630)\). The large-witness claim uses the strict threshold \(n>97,368\).

Run `python verify_odd_record_branch.py` in this directory. The source SHA-256 is `60ab08485f050f9b83a3e8773b0476048aee21d1e5108c1d20be4473708f9dc1`. The complete output `odd_record_branch_receipt.json` has SHA-256 `2e24a4175d54c10c4de7b06029783d135942035003e12c01177768f75fb43908`. Ascending triples serialized as ASCII `r,tau,n` followed by LF have SHA-256 `01f31664ea3e91ec8c7122ff0d16aa62cb1c469ecf615f2d7808a78d902af66c`.

## A prime power dividing every possible index

Every nontrivial wheel-compatible odd equality index is divisible by a sixteenth power of a prime. Indeed, the only allowed positive exponent below 16 is 6. The additional exponents \(8,10,12,14\) would give factors \(9,11,13,15\) of \(\tau(r)\). If every positive exponent were 6, \(r\) would be a sixth power and \(7\mid\tau(r)\). The equality modulo 7 would require \(r\equiv2\bmod7\), whereas the sixth powers modulo 7 are \(0,1\).

More precisely, \(3\nmid\tau(r)\) excludes all exponents \(e\equiv2\bmod6\). Each remaining even exponent is a multiple of 6 or has the form \(16+6j\) with \(j\ge0\). Consequently \(r=A^6 B^{16}\) for an integer \(A\) and a squarefree integer \(B\), formed by taking each prime of exponent \(4\bmod6\) once. Whenever \(7\mid\tau(r)\), the same modulo-7 argument requires \(B>1\).

## Wheel-compatible equality pairs beyond the bound

For every integer \(j\ge1\), take \(E=720720j\), \(r=17^E\), \(\tau(r)=E+1\) and \(n=r+E-1\). Modular powering gives \(17^{60}\equiv1\bmod360360\) (the exact command `pow(17, 60, 360360)` returns 1). Both \(60\) and \(360360\) divide \(E\), so \(n\equiv0\bmod360360\). Here \(r\) is an odd square exceeding \(10^{30}\) and \(\gcd(E+1,2145)=1\). This infinite family satisfies the equality and modular conditions used by the enumeration. Whether any such index is a record, or its derived endpoint satisfies the other shifts, requires additional information.
