# A154258: exact bounded research and open whole-problem gap

The complete registered target is Sun's stronger conjecture: every n>=5 equals p+F_s+F_t², where p is an odd prime, s,t>=2 and at least one Fibonacci value is odd. The exact type matches the author's original statement. No counterexample, full proof, Lean verdict, upstream submission or prize acceptance was obtained in this run.

## What was established

The C++ search exhaustively covers all4,985,000,000 odd integers from30,000,001 through9,999,999,999. Each has a valid representation; zero inputs remain uncovered. The search handles both Fibonacci values as odd, includesF2=1 once, permits repeated indices, deduplicates equal sums only for existential coverage, and uses an exact prime sieve. Its independent review checks source identity, all64-bit slice endpoints, completeness, and separately certified individual witnesses. Full run receipts bind exact source, executable, outputs and independent small audits. These are deterministic computational results, not Lean kernel verification.

The author's published strong check through30million and weaker check through10^12 are attributed prior reports. For even n the weak odd-prime representation already forces exactly one Fibonacci term odd. Combining those reported prior computations with this direct odd-only computation gives reported coverage for all5<=n<=10^10; our own direct computation remains explicitly odd-only.

A separate structured search tested6,148,691 selected odd integers above10^9, in nonoverlapping ranges reaching3*10^14. All had at least seven distinct prime residuals after complete checking of the nine low-count cases. This is not coverage of every integer through3*10^14.

An exhaustive modular argument, independently reproduced, gives uniform barriers to a small-prime covering disproof. Every odd n>=26,708,229 has at least one admissible residual coprime to all primes<=71. Every odd n>=986,803,793 has at least two such residuals through97. Every odd n>=95,756,320,183,951 has at least three through101. The sharpened cutoffs are max(fixed sums)+3. The residuals can still be composite; no prime-existence conclusion follows. The review gives the full branching/pruning proof and exact source hashes.

## Original problem and certification route

For any proposed counterexample, sun-review/candidate.py enumerates every ordered admissible index pair and verifies a proper factor for every composite residual, plus exact recursive primality certificates for any prime residual. A verified empty witness set would support a complete disproof: monotonicity of Fibonacci numbers bounds every possible index, and the remaining finite cases can be checked in Lean. No such candidate was found. The universal positive result requires a new theorem about primes among sparse differences, not extrapolation of the finite data.

The author records a monetary offer in OEIS. No fixed amount or current payment commitment for this particular square-power conjecture was verified. The different$5000/$250 offer in the paper belongs to the unsquared conjecture.

## Coordination and publication

The public desk and live fleet found this exact root unoccupied. W09 held worker generation16 and target generation1; public claim note1149845 is archived. Rule30 was released after its reviewed research was safely saved. Sun's public claim has also been released honestly, with this exact complete checkpoint prepared before internal release. No competing or duplicate proof filing was made.

The earlier complete MO121687 proof is filed as signed receipt11274 with exact original digest and was still queued at22:26UTC on December3. A fresh normalized GitHub read confirms MO503885 still open and unmerged in existing PR179759 at its unchanged head; the raw mergeability refresh timed out and no conflict is established. Neither new acceptance nor canonical merge is asserted. Their accepted local proofs and full raw checker receipts are already preserved in earlier w09 commits.

Future work must start from these receipts. Do not repeat unchanged large scans, publish finite cases as the universal target, or reinterpret coprimality as primality. A new full argument or a complete factored counterexample is needed. The existing w09 scheduled worker is the continuation mechanism; no duplicate timer was created.
