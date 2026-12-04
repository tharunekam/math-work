# Forced prime cofactors in the surviving nonzero classes modulo 17

Suppose \(n>75,168,930\) and
\(\tau(n-k)\le k+2\) for every \(0<k<n\). The prior merged upstream
[`necessary_wheel` theorem](search/NECESSARY_WHEEL_PROVENANCE.json)
implies \(360360\mid n\). It is an explicit input to this local
formalization. The thirteen fixed offsets used below are also prior
work, including Veljanoski's public search. No originality claim is made.

The possible residues modulo 17 are \(0,11,13,14,15,16\). In each
**nonzero** surviving residue class, the full endpoint inequalities
force the additional cofactor in the table to be a prime coprime to
its displayed denominator:

| n mod 17 | Shift k | Baseline divisor a | Forced prime (n−k)/a | τ(a) | Budget k+2 |
| ---: | ---: | ---: | --- | ---: | ---: |
| 11 | 28 | 476 = 2²·7·17 | (n−28)/476 | 12 | 30 |
| 13 | 30 | 510 = 2·3·5·17 | (n−30)/510 | 16 | 32 |
| 14 | 14 | 238 = 2·7·17 | (n−14)/238 | 8 | 16 |
| 15 | 15 | 255 = 3·5·17 | (n−15)/255 | 8 | 17 |
| 16 | 16 | 136 = 2³·17 | (n−16)/136 | 8 | 18 |

The residue-zero branch has **no additional prime conclusion** here.
These are necessary conditions only. They neither establish that any
such endpoint exists nor imply that every possible endpoint is a
multiple of 17.

## Why the conclusions are about actual primes

The thirteen fixed shifts occupy eleven nonzero classes modulo 17:
one representative shift for residues 1 through 10 is respectively
\(1,2,3,4,5,6,24,8,9,10\); residue 12 uses shift 12. In each case
\(k\mid 360360\). If \(n\equiv k\pmod {17}\), then \(17k\mid n-k\).
The divisors of \(17k\), together with their distinct complements in
\(n-k\), violate the corresponding budget. This leaves precisely the
six residues in the statement, as possibilities rather than existence
claims about those residues.

For each row above, let \(g=\gcd(k,360360)\) and \(a=17g\). Because
\(g\mid n,k\), \(17\mid n-k\), and \(\gcd(g,17)=1\), we have
\(a\mid m=n-k\). Write \(m=aq\). In every row,
\(3\tau(a)>k+2\). That inequality alone would **not** force
\(q\) to be prime: repeated factors of \(a\) can prevent
\(\tau(aq)=\tau(a)\tau(q)\). The second check addresses this issue.

For every prime \(p\mid a\), the concrete row satisfies
\(2\tau(ap)>k+2\). If \(p\) also divided \(q\), then \(ap\mid m\).
Throughout the asserted range, \((ap)^2<m\). Pairing all divisors of
\(ap\) with their complementary divisors of \(m\) would give at least
\(2\tau(ap)>k+2\) divisors, a contradiction. Hence \(a\) and \(q\)
are coprime. Multiplicativity now gives
\(\tau(a)\tau(q)=\tau(m)\le k+2<3\tau(a)\), so \(\tau(q)\le2\).
Also \(m>a\), whence \(q>1\). A nontrivial composite has at least
three distinct positive divisors, so \(q\) must be prime.

For audit, these are all the repeated-factor checks:

| Residue | p dividing a | Corresponding values 2τ(ap) | Largest (ap)²+k |
| ---: | --- | --- | ---: |
| 11 | 2, 7, 17 | 32, 36, 36 | 65,480,492 |
| 13 | 2, 3, 5, 17 | 48, 48, 48, 48 | 75,168,930 |
| 14 | 2, 7, 17 | 24, 24, 24 | 16,370,130 |
| 15 | 3, 5, 17 | 24, 24, 24 | 18,792,240 |
| 16 | 2, 17 | 20, 24 | 5,345,360 |

The shared threshold is the **maximum**, attained at \(k=30,a=510,p=17\):
\((510\cdot17)^2+30=75,168,930\). The hypothesis uses a strict
inequality so that the divisor and complement sets cannot meet at a
square root. No threshold optimality is asserted.

The residue-16 coprimality also excludes even wheel multipliers in
that branch. If \(n=360360t\) with \(t\) even, then \(16\mid n-16\);
the quotient \((n-16)/136\) would share the factor 2 with 136.
This is a further ordinary consequence, separate from the listed
formal statements. It does not eliminate the odd-multiplier branch.

## Formal verification

[Mod17BranchPrime.lean](Mod17BranchPrime.lean) compiled unchanged with
strict Lean 4.33.1 at the pinned Formal Conjectures and Mathlib revisions.
The [receipt](Mod17BranchPrime.receipt.json) records exit zero in
81.54098141699797 seconds, with no warnings. The three printed closure
reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
The finite computations use ordinary kernel `decide`, with prime support
reduced explicitly by the displayed factorizations. No native computation
axiom or external primality test is involved.

- Source SHA256: `f16dc96b0c66751fdacbf636590340b40afb389854ef97ed437a14e0b5cda3af`.
- Receipt SHA256: `1fb5c530706abe7fc07f50e10da03e3cbd55d945b6412cf4bd556bbea5448db9`.
- Printed statements: `prime_cofactor_of_margins`, `surviving_residues`, and `surviving_branch_prime` in namespace `W13Mod17`.
- One prior proof, upstream R3 `divisor_pair_lower`, is copied verbatim to avoid relying on a private local `.olean`. Its exact statement-and-proof block SHA256 is `54c5b23216a5d8e6767daad6c8c17dc36dad73bca058aca01ed854690f6e172a`.
- [Status](Mod17BranchPrime.status.json) records the exact conditional scope and `full_root_proved=false`.

The receipt’s `worker_parent` is the earlier research-checkpoint context passed to the harness; it is not the commit containing this subsequently written source. The source hash and pinned dependency commits identify the exact checked bytes and environment.
